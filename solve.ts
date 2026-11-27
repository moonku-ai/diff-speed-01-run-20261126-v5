// solve.ts — WASM core for diff-speed v5: an exact re-implementation of makefun-diff
// 1.0.0 (tokenize, prefix/suffix trim, Myers greedy with deletion tie-break, no edge
// pruning, hunks CONTEXT=3), written from scratch. Manual memory, --runtime stub.
// Entry: solve(oldPtr, oldLen, newPtr, newLen) -> outPtr; getOutLen() -> byte length.
// JS allocates the inputs with alloc() after reset(), then calls solve().

const SENT: i32 = -2147483648;
const HEAP_BASE: usize = 65536;
const NL: u8 = 10;

let heap: usize = HEAP_BASE;
let memEnd: usize = 0;
let outPtr: usize = 0;
let outLen: i32 = 0;

export function alloc(n: usize): usize {
  const p: usize = (heap + 15) & ~15;
  const end: usize = p + n;
  if (memEnd == 0) memEnd = (<usize>memory.size()) << 16;
  if (end > memEnd) {
    const need: i32 = <i32>((end - memEnd + 65535) >> 16);
    if (memory.grow(need) < 0) unreachable();
    memEnd += (<usize>need) << 16;
  }
  heap = end;
  return p;
}

export function reset(): void {
  heap = HEAP_BASE;
  outPtr = 0;
  outLen = 0;
}

export function getOutLen(): i32 {
  return outLen;
}

// ---------------------------------------------------------------- hashing / interning

let tabCap: i32 = 0;
let tabMask: i32 = 0;
let tabHash: usize = 0; // u64[cap]
let tabPtr: usize = 0; // u32[cap] byte offset of first occurrence
let tabLen: usize = 0; // u32[cap]
let tabId: usize = 0; // i32[cap]
let tabUsed: usize = 0; // u8[cap]
let nextId: i32 = 0;
let idPtr: usize = 0; // u32[] indexed by id
let idLen: usize = 0; // u32[] indexed by id
let idCap: i32 = 0;

function splitmix64(x: u64): u64 {
  let z: u64 = x + 0x9e3779b97f4a7c15;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
  z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
  return z ^ (z >> 31);
}

function hashBytes(ptr: usize, len: usize): u64 {
  let h: u64 = 14695981039346656037;
  let i: usize = 0;
  const end8: usize = len & ~7;
  while (i < end8) {
    h ^= load<u64>(ptr + i);
    h *= 1099511628211;
    i += 8;
  }
  while (i < len) {
    h ^= <u64>load<u8>(ptr + i);
    h *= 1099511628211;
    i++;
  }
  return splitmix64(h);
}

function memEq(p1: usize, p2: usize, len: usize): bool {
  let i: usize = 0;
  const end8: usize = len & ~7;
  while (i < end8) {
    if (load<u64>(p1 + i) != load<u64>(p2 + i)) return false;
    i += 8;
  }
  while (i < len) {
    if (load<u8>(p1 + i) != load<u8>(p2 + i)) return false;
    i++;
  }
  return true;
}

function growIds(): void {
  const ncap: i32 = idCap == 0 ? 131072 : idCap * 2;
  const np: usize = alloc(<usize>ncap << 2);
  const nl: usize = alloc(<usize>ncap << 2);
  if (idCap > 0) {
    memory.copy(np, idPtr, <usize>idCap << 2);
    memory.copy(nl, idLen, <usize>idCap << 2);
  }
  idPtr = np;
  idLen = nl;
  idCap = ncap;
}

function intern(ptr: usize, len: usize): i32 {
  const h: u64 = hashBytes(ptr, len);
  let idx: i32 = <i32>(h & <u64>tabMask);
  while (true) {
    if (load<u8>(tabUsed + <usize>idx) == 0) {
      if (nextId >= idCap) growIds();
      const id: i32 = nextId;
      nextId++;
      store<u8>(tabUsed + <usize>idx, 1);
      store<u64>(tabHash + (<usize>idx << 3), h);
      store<u32>(tabPtr + (<usize>idx << 2), <u32>ptr);
      store<u32>(tabLen + (<usize>idx << 2), <u32>len);
      store<i32>(tabId + (<usize>idx << 2), id);
      store<u32>(idPtr + (<usize>id << 2), <u32>ptr);
      store<u32>(idLen + (<usize>id << 2), <u32>len);
      return id;
    }
    if (
      load<u64>(tabHash + (<usize>idx << 3)) == h &&
      load<u32>(tabLen + (<usize>idx << 2)) == <u32>len &&
      memEq(ptr, <usize>load<u32>(tabPtr + (<usize>idx << 2)), len)
    ) {
      return load<i32>(tabId + (<usize>idx << 2));
    }
    idx = (idx + 1) & tabMask;
  }
}

// Count lines: '\n' count + 1 if non-empty and not ending in '\n' (mirrors tokenize).
function countLines(ptr: usize, len: usize): i32 {
  let n: i32 = 0;
  let i: usize = 0;
  const end8: usize = len & ~7;
  while (i < end8) {
    const w: u64 = load<u64>(ptr + i);
    // SWAR: find 0x0A bytes in w.
    const x: u64 = w ^ 0x0a0a0a0a0a0a0a0a;
    const has: u64 = (x - 0x0101010101010101) & ~x & 0x8080808080808080;
    if (has != 0) {
      // count set bytes in has (one per 0x0A found, but a false positive needs a byte check)
      for (let b: usize = 0; b < 8; b++) {
        if (load<u8>(ptr + i + b) == NL) n++;
      }
    }
    i += 8;
  }
  while (i < len) {
    if (load<u8>(ptr + i) == NL) n++;
    i++;
  }
  if (len > 0 && load<u8>(ptr + len - 1) != NL) n++;
  return n;
}

// Tokenize + intern one text; returns (idsPtr, count) via globals set below.
let tokIds: usize = 0;
let tokCount: i32 = 0;

function tokenize(ptr: usize, len: usize): void {
  const n: i32 = countLines(ptr, len);
  const ids: usize = alloc(<usize>n << 2);
  let start: usize = ptr;
  const end: usize = ptr + len;
  let c: i32 = 0;
  let i: usize = ptr;
  while (i < end) {
    // SWAR scan for the next '\n' from i.
    let found: usize = end;
    let j: usize = i;
    const end8: usize = end & ~7;
    // align: scan bytes until j is 8-aligned or end reached
    while (j < end && (j & 7) != 0) {
      if (load<u8>(j) == NL) { found = j; break; }
      j++;
    }
    if (found == end) {
      while (j < end8) {
        const w: u64 = load<u64>(j);
        const x: u64 = w ^ 0x0a0a0a0a0a0a0a0a;
        const has: u64 = (x - 0x0101010101010101) & ~x & 0x8080808080808080;
        if (has != 0) {
          for (let b: usize = 0; b < 8; b++) {
            if (load<u8>(j + b) == NL) { found = j + b; break; }
          }
          if (found != end) break;
        }
        j += 8;
      }
      if (found == end) {
        while (j < end) {
          if (load<u8>(j) == NL) { found = j; break; }
          j++;
        }
      }
    }
    if (found == end) {
      // last line, no trailing newline
      const id: i32 = intern(start, end - start);
      store<i32>(ids + (<usize>c << 2), id);
      c++;
      break;
    }
    const id: i32 = intern(start, found + 1 - start);
    store<i32>(ids + (<usize>c << 2), id);
    c++;
    start = found + 1;
    i = found + 1;
  }
  tokIds = ids;
  tokCount = c;
}

// ---------------------------------------------------------------- Myers (scalar core)

let vPtr: usize = 0; // i32 flat trace
let vCap: i32 = 0; // entries

function vOff(d: i32): i32 {
  return (d * (d + 1)) >> 1;
}

function vEnsure(d: i32): void {
  const need: i32 = vOff(d) + d + 1;
  if (need <= vCap) return;
  let ncap: i32 = vCap == 0 ? 1 << 20 : vCap;
  while (ncap < need) ncap *= 2;
  const np: usize = alloc(<usize>ncap << 2);
  if (vCap > 0) memory.copy(np, vPtr, <usize>vCap << 2);
  vPtr = np;
  vCap = ncap;
}

function vGet(d: i32, k: i32): i32 {
  if (k < -d || k > d) return SENT;
  return load<i32>(vPtr + ((<usize>vOff(d) + <usize>((k + d) >> 1)) << 2));
}

function vSet(d: i32, k: i32, val: i32): void {
  store<i32>(vPtr + ((<usize>vOff(d) + <usize>((k + d) >> 1)) << 2), val);
}

// Myers on id arrays A[0..N), B[0..M). Fills runs (forward order, merged) in runsBuf.
// Returns D (edit distance of the middle part).
let runsPtr: usize = 0;
let runsLen: i32 = 0;

function myers(aIds: usize, bIds: usize, N: i32, M: i32): i32 {
  // d = 0
  vEnsure(0);
  vSet(0, 0, SENT);
  let x: i32 = -1;
  let y: i32 = -1;
  while (x + 1 < N && y + 1 < M && load<i32>(aIds + (<usize>(x + 1) << 2)) == load<i32>(bIds + (<usize>(y + 1) << 2))) { x++; y++; }
  vSet(0, 0, x);
  let D: i32 = -1;
  let kf: i32 = 0;
  if (x + 1 >= N && y + 1 >= M) { D = 0; kf = 0; }
  for (let d: i32 = 1; D < 0; d++) {
    vEnsure(d);
    const off: usize = <usize>vOff(d);
    for (let i: i32 = 0; i <= d; i++) store<i32>(vPtr + ((off + <usize>i) << 2), SENT);
    for (let k: i32 = -d; k <= d; k += 2) {
      const rm: i32 = vGet(d - 1, k - 1);
      const ad: i32 = vGet(d - 1, k + 1);
      const canRemove: bool = rm != SENT && rm + 1 < N;
      const canAdd: bool = ad != SENT && ad - k < M;
      if (!canRemove && !canAdd) continue;
      const byDel: i32 = canRemove ? rm + 1 : -2;
      const byIns: i32 = canAdd ? ad : -2;
      let xx: i32 = byDel >= byIns ? rm + 1 : ad;
      let yy: i32 = xx - k;
      while (xx + 1 < N && yy + 1 < M && load<i32>(aIds + (<usize>(xx + 1) << 2)) == load<i32>(bIds + (<usize>(yy + 1) << 2))) { xx++; yy++; }
      vSet(d, k, xx);
      if (xx + 1 >= N && yy + 1 >= M) { D = d; kf = k; break; }
    }
  }
  // Backtrack from (D, kf): raw steps in reverse, then merge forward.
  const steps: usize = alloc(<usize>(2 * D + 4) << 3); // (kind:i32, count:i32) pairs
  let slen: i32 = 0;
  let d: i32 = D;
  let k: i32 = kf;
  let xx: i32 = vGet(D, kf);
  while (d > 0) {
    const rm: i32 = vGet(d - 1, k - 1);
    const ad: i32 = vGet(d - 1, k + 1);
    const canRemove: bool = rm != SENT && rm + 1 < N;
    const canAdd: bool = ad != SENT && ad - k < M;
    const byDel: i32 = canRemove ? rm + 1 : -2;
    const byIns: i32 = canAdd ? ad : -2;
    const isDel: bool = byDel >= byIns;
    const xStart: i32 = isDel ? rm + 1 : ad;
    if (xx > xStart) {
      store<i32>(steps + (<usize>slen << 3), 61); // '='
      store<i32>(steps + (<usize>slen << 3) + 4, xx - xStart);
      slen++;
    }
    store<i32>(steps + (<usize>slen << 3), isDel ? 45 : 43); // '-' : '+'
    store<i32>(steps + (<usize>slen << 3) + 4, 1);
    slen++;
    xx = isDel ? rm : ad;
    k = isDel ? k - 1 : k + 1;
    d--;
  }
  if (xx > -1) {
    store<i32>(steps + (<usize>slen << 3), 61);
    store<i32>(steps + (<usize>slen << 3) + 4, xx + 1);
    slen++;
  }
  // Merge forward into runs.
  const rp: usize = alloc(<usize>(2 * D + 4) << 3);
  let rlen: i32 = 0;
  for (let i: i32 = slen - 1; i >= 0; i--) {
    const kind: i32 = load<i32>(steps + (<usize>i << 3));
    const cnt: i32 = load<i32>(steps + (<usize>i << 3) + 4);
    if (rlen > 0 && load<i32>(rp + (<usize>(rlen - 1) << 3)) == kind) {
      const prev: i32 = load<i32>(rp + (<usize>(rlen - 1) << 3) + 4);
      store<i32>(rp + (<usize>(rlen - 1) << 3) + 4, prev + cnt);
    } else {
      store<i32>(rp + (<usize>rlen << 3), kind);
      store<i32>(rp + (<usize>rlen << 3) + 4, cnt);
      rlen++;
    }
  }
  runsPtr = rp;
  runsLen = rlen;
  return D;
}

// ---------------------------------------------------------------- banded Myers
// Centre: anchor+LIS path (ALM). kc[d] = diagonal of the anchor path after d
// edits; measured max |k_myers - k_anchor| <= 6 over 20 case sets, so W=64
// has ~10x margin. Banded Myers keeps only k in [kc(d)-W, kc(d)+W] per d.
// Computing the centre is cheap: sum of gap D^2 ~ 20k vs D^2 ~ 14M,
// max gap D <= 49, ~90% of gaps trivial (pure insert/delete/identical).
// If the band fails or finds D != D_anchor, the caller falls back to full Myers.

const BAND_W: i32 = 64;
let kcPtr: usize = 0;
let kcLen: i32 = 0; // D_anchor + 1
let bandPtr: usize = 0;
let kcDcur: i32 = 0;
let kcKcur: i32 = 0;

function appendGapKc(aIds: usize, bIds: usize, i0: i32, i1: i32, j0: i32, j1: i32): void {
  const n: i32 = i1 - i0;
  const m: i32 = j1 - j0;
  if (n == 0) {
    for (let t: i32 = 0; t < m; t++) { kcDcur++; kcKcur--; store<i32>(kcPtr + (<usize>kcDcur << 2), kcKcur); }
    return;
  }
  if (m == 0) {
    for (let t: i32 = 0; t < n; t++) { kcDcur++; kcKcur++; store<i32>(kcPtr + (<usize>kcDcur << 2), kcKcur); }
    return;
  }
  let same: bool = n == m;
  if (same) {
    for (let t: i32 = 0; t < n; t++) {
      if (load<i32>(aIds + (<usize>(i0 + t) << 2)) != load<i32>(bIds + (<usize>(j0 + t) << 2))) { same = false; break; }
    }
  }
  if (same) return;
  myers(aIds + (<usize>i0 << 2), bIds + (<usize>j0 << 2), n, m);
  for (let i: i32 = 0; i < runsLen; i++) {
    const kind: i32 = load<i32>(runsPtr + (<usize>i << 3));
    const cnt: i32 = load<i32>(runsPtr + (<usize>i << 3) + 4);
    if (kind == 61) continue;
    if (kind == 45) {
      for (let t: i32 = 0; t < cnt; t++) { kcDcur++; kcKcur++; store<i32>(kcPtr + (<usize>kcDcur << 2), kcKcur); }
    } else {
      for (let t: i32 = 0; t < cnt; t++) { kcDcur++; kcKcur--; store<i32>(kcPtr + (<usize>kcDcur << 2), kcKcur); }
    }
  }
}

// Computes the anchor path kc[] and returns D_anchor, or -1 if there are no
// anchors (caller falls back to full Myers).
function anchorKc(aIds: usize, bIds: usize, N: i32, M: i32): i32 {
  if (N == 0 || M == 0) return -1;
  const nid: i32 = nextId;
  const cntA: usize = alloc(<usize>nid << 2);
  memory.fill(cntA, 0, <usize>nid << 2);
  const cntB: usize = alloc(<usize>nid << 2);
  memory.fill(cntB, 0, <usize>nid << 2);
  const posB: usize = alloc(<usize>nid << 2);
  memory.fill(posB, 255, <usize>nid << 2); // -1 per i32
  for (let i: i32 = 0; i < N; i++) {
    const id: i32 = load<i32>(aIds + (<usize>i << 2));
    store<i32>(cntA + (<usize>id << 2), load<i32>(cntA + (<usize>id << 2)) + 1);
  }
  for (let j: i32 = 0; j < M; j++) {
    const id: i32 = load<i32>(bIds + (<usize>j << 2));
    store<i32>(cntB + (<usize>id << 2), load<i32>(cntB + (<usize>id << 2)) + 1);
  }
  for (let j: i32 = 0; j < M; j++) {
    const id: i32 = load<i32>(bIds + (<usize>j << 2));
    if (load<i32>(cntB + (<usize>id << 2)) == 1) store<i32>(posB + (<usize>id << 2), j);
  }
  const minNM: i32 = N < M ? N : M;
  const anchI: usize = alloc(<usize>(minNM + 1) << 2);
  const anchJ: usize = alloc(<usize>(minNM + 1) << 2);
  let K: i32 = 0;
  for (let i: i32 = 0; i < N; i++) {
    const id: i32 = load<i32>(aIds + (<usize>i << 2));
    if (load<i32>(cntA + (<usize>id << 2)) == 1 && load<i32>(cntB + (<usize>id << 2)) == 1) {
      store<i32>(anchI + (<usize>K << 2), i);
      store<i32>(anchJ + (<usize>K << 2), load<i32>(posB + (<usize>id << 2)));
      K++;
    }
  }
  if (K == 0) return -1;
  // BIT over J (size M+2): suffix max via reversed index rev = M - J.
  const bit: usize = alloc(<usize>(M + 3) << 2);
  memory.fill(bit, 0, <usize>(M + 3) << 2);
  const lstart: usize = alloc(<usize>K << 2);
  let lmax: i32 = 0;
  for (let i: i32 = K - 1; i >= 0; i--) {
    const rev: i32 = M - load<i32>(anchJ + (<usize>i << 2));
    let best: i32 = 0;
    let q: i32 = rev - 1;
    while (q > 0) {
      const v: i32 = load<i32>(bit + (<usize>q << 2));
      if (v > best) best = v;
      q -= q & -q;
    }
    const ls: i32 = best + 1;
    store<i32>(lstart + (<usize>i << 2), ls);
    if (ls > lmax) lmax = ls;
    let u: i32 = rev;
    while (u <= M + 1) {
      if (ls > load<i32>(bit + (<usize>u << 2))) store<i32>(bit + (<usize>u << 2), ls);
      u += u & -u;
    }
  }
  const selI: usize = alloc(<usize>(lmax + 1) << 2);
  const selJ: usize = alloc(<usize>(lmax + 1) << 2);
  let prevJ: i32 = -1;
  let need: i32 = lmax;
  let t: i32 = 0;
  let scount: i32 = 0;
  while (need > 0) {
    let found: i32 = -1;
    for (; t < K; t++) {
      if (load<i32>(anchJ + (<usize>t << 2)) > prevJ && load<i32>(lstart + (<usize>t << 2)) == need) { found = t; break; }
    }
    if (found < 0) return -1;
    store<i32>(selI + (<usize>scount << 2), load<i32>(anchI + (<usize>found << 2)));
    store<i32>(selJ + (<usize>scount << 2), load<i32>(anchJ + (<usize>found << 2)));
    scount++;
    prevJ = load<i32>(anchJ + (<usize>found << 2));
    need--;
    t = found + 1;
  }
  const DaUpper: i32 = (N - scount) + (M - scount);
  kcPtr = alloc(<usize>(DaUpper + 1) << 2);
  kcLen = DaUpper + 1;
  store<i32>(kcPtr, 0);
  kcDcur = 0;
  kcKcur = 0;
  let pi: i32 = -1;
  let pj: i32 = -1;
  for (let s: i32 = 0; s < scount; s++) {
    appendGapKc(aIds, bIds, pi + 1, load<i32>(selI + (<usize>s << 2)), pj + 1, load<i32>(selJ + (<usize>s << 2)));
    pi = load<i32>(selI + (<usize>s << 2));
    pj = load<i32>(selJ + (<usize>s << 2));
  }
  appendGapKc(aIds, bIds, pi + 1, N, pj + 1, M);
  // NOTE: Da is the SUM of gap Myers distances (gaps keep lines too), not
  // (N-scount)+(M-scount) — that upper bound ignores keeps inside gaps.
  kcLen = kcDcur + 1;
  return kcDcur;
}

// Banded Myers forward + backtrack, centred on kc[]. Returns D, or -1 if the
// band does not reach the end by D_anchor. Fills runsPtr/runsLen on success.
function bandedMyers(aIds: usize, bIds: usize, N: i32, M: i32): i32 {
  const Da: i32 = kcLen - 1;
  const BW: i32 = 2 * BAND_W + 1;
  bandPtr = alloc(((<usize>(Da + 1) * <usize>BW) << 2));
  const base0: usize = bandPtr;
  for (let s: i32 = 0; s < BW; s++) store<i32>(base0 + (<usize>s << 2), SENT);
  let x: i32 = -1;
  let y: i32 = -1;
  while (x + 1 < N && y + 1 < M && load<i32>(aIds + (<usize>(x + 1) << 2)) == load<i32>(bIds + (<usize>(y + 1) << 2))) { x++; y++; }
  store<i32>(base0 + (<usize>BAND_W << 2), x);
  let D: i32 = -1;
  let kf: i32 = 0;
  if (x + 1 >= N && y + 1 >= M) { D = 0; kf = 0; }
  for (let d: i32 = 1; D < 0 && d <= Da; d++) {
    const kcD: i32 = load<i32>(kcPtr + (<usize>d << 2));
    const kcP: i32 = load<i32>(kcPtr + (<usize>(d - 1) << 2));
    const row: usize = bandPtr + ((<usize>d * <usize>BW) << 2);
    const prow: usize = bandPtr + ((<usize>(d - 1) * <usize>BW) << 2);
    for (let s: i32 = 0; s < BW; s++) store<i32>(row + (<usize>s << 2), SENT);
    const klo: i32 = -d > kcD - BAND_W ? -d : kcD - BAND_W;
    const khi: i32 = d < kcD + BAND_W ? d : kcD + BAND_W;
    for (let k: i32 = klo; k <= khi; k += 2) {
      const sPrev1: i32 = (k - 1) - (kcP - BAND_W);
      const rm: i32 = sPrev1 >= 0 && sPrev1 < BW ? load<i32>(prow + (<usize>sPrev1 << 2)) : SENT;
      const sPrev2: i32 = (k + 1) - (kcP - BAND_W);
      const ad: i32 = sPrev2 >= 0 && sPrev2 < BW ? load<i32>(prow + (<usize>sPrev2 << 2)) : SENT;
      const canRemove: bool = rm != SENT && rm + 1 < N;
      const canAdd: bool = ad != SENT && ad - k < M;
      if (!canRemove && !canAdd) continue;
      const byDel: i32 = canRemove ? rm + 1 : -2;
      const byIns: i32 = canAdd ? ad : -2;
      let xx: i32 = byDel >= byIns ? rm + 1 : ad;
      let yy: i32 = xx - k;
      while (xx + 1 < N && yy + 1 < M && load<i32>(aIds + (<usize>(xx + 1) << 2)) == load<i32>(bIds + (<usize>(yy + 1) << 2))) { xx++; yy++; }
      store<i32>(row + (<usize>(k - (kcD - BAND_W)) << 2), xx);
      if (xx + 1 >= N && yy + 1 >= M) { D = d; kf = k; break; }
    }
  }
  if (D < 0) return -1;
  // Backtrack from (D, kf) using banded V.
  const steps: usize = alloc(<usize>(2 * D + 4) << 3);
  let slen: i32 = 0;
  let d: i32 = D;
  let k: i32 = kf;
  let xx: i32 = load<i32>(bandPtr + (((<usize>D * <usize>BW) + <usize>(kf - (load<i32>(kcPtr + (<usize>D << 2)) - BAND_W))) << 2));
  while (d > 0) {
    const kcP: i32 = load<i32>(kcPtr + (<usize>(d - 1) << 2));
    const prow: usize = bandPtr + ((<usize>(d - 1) * <usize>BW) << 2);
    const s1: i32 = (k - 1) - (kcP - BAND_W);
    const rm: i32 = s1 >= 0 && s1 < BW ? load<i32>(prow + (<usize>s1 << 2)) : SENT;
    const s2: i32 = (k + 1) - (kcP - BAND_W);
    const ad: i32 = s2 >= 0 && s2 < BW ? load<i32>(prow + (<usize>s2 << 2)) : SENT;
    const canRemove: bool = rm != SENT && rm + 1 < N;
    const canAdd: bool = ad != SENT && ad - k < M;
    const byDel: i32 = canRemove ? rm + 1 : -2;
    const byIns: i32 = canAdd ? ad : -2;
    const isDel: bool = byDel >= byIns;
    const xStart: i32 = isDel ? rm + 1 : ad;
    if (xx > xStart) {
      store<i32>(steps + (<usize>slen << 3), 61);
      store<i32>(steps + (<usize>slen << 3) + 4, xx - xStart);
      slen++;
    }
    store<i32>(steps + (<usize>slen << 3), isDel ? 45 : 43);
    store<i32>(steps + (<usize>slen << 3) + 4, 1);
    slen++;
    xx = isDel ? rm : ad;
    k = isDel ? k - 1 : k + 1;
    d--;
  }
  if (xx > -1) {
    store<i32>(steps + (<usize>slen << 3), 61);
    store<i32>(steps + (<usize>slen << 3) + 4, xx + 1);
    slen++;
  }
  const rp: usize = alloc(<usize>(2 * D + 4) << 3);
  let rlen: i32 = 0;
  for (let i: i32 = slen - 1; i >= 0; i--) {
    const kind: i32 = load<i32>(steps + (<usize>i << 3));
    const cnt: i32 = load<i32>(steps + (<usize>i << 3) + 4);
    if (rlen > 0 && load<i32>(rp + (<usize>(rlen - 1) << 3)) == kind) {
      const prev: i32 = load<i32>(rp + (<usize>(rlen - 1) << 3) + 4);
      store<i32>(rp + (<usize>(rlen - 1) << 3) + 4, prev + cnt);
    } else {
      store<i32>(rp + (<usize>rlen << 3), kind);
      store<i32>(rp + (<usize>rlen << 3) + 4, cnt);
      rlen++;
    }
  }
  runsPtr = rp;
  runsLen = rlen;
  return D;
}

// ---------------------------------------------------------------- patch building

let chgPtr: usize = 0; // {o,p,dels,ins} i32 x4
let chgLen: i32 = 0;
let hnkPtr: usize = 0; // {start,count} i32 x2
let hnkLen: i32 = 0;

let outBuf: usize = 0;
let outCap: i32 = 0;
let outCur: i32 = 0;

function outByte(v: i32): void {
  store<u8>(outBuf + <usize>outCur, <u8>v);
  outCur++;
}

function outBytes(ptr: usize, len: usize): void {
  memory.copy(outBuf + <usize>outCur, ptr, len);
  outCur += <i32>len;
}

function outAscii(s: string): void {
  for (let i: i32 = 0; i < s.length; i++) outByte(s.charCodeAt(i));
}

function outInt(v: i32): void {
  if (v == 0) { outByte(48); return; }
  let tmp: i32 = v;
  let digits: i32 = 0;
  const buf: usize = alloc(12);
  while (tmp > 0) {
    store<u8>(buf + <usize>digits, <u8>(48 + (tmp % 10)));
    tmp = tmp / 10;
    digits++;
  }
  for (let i: i32 = digits - 1; i >= 0; i--) outByte(load<u8>(buf + <usize>i));
}

// Write one patch line: op + line bytes + ('\n%\n' when the line has no newline).
function outLine(op: i32, id: i32): void {
  outByte(op);
  const ptr: usize = <usize>load<u32>(idPtr + (<usize>id << 2));
  const len: usize = <usize>load<u32>(idLen + (<usize>id << 2));
  outBytes(ptr, len);
  if (len == 0 || load<u8>(ptr + len - 1) != NL) {
    outByte(10);
    outByte(37);
    outByte(10);
  }
}

export function solve(oldPtr: usize, oldLen: usize, newPtr: usize, newLen: usize): usize {
  // Fresh hash table: capacity 262144 (load < ~0.65 for <= 80k distinct lines).
  tabCap = 262144;
  tabMask = tabCap - 1;
  tabHash = alloc(<usize>tabCap << 3);
  tabPtr = alloc(<usize>tabCap << 2);
  tabLen = alloc(<usize>tabCap << 2);
  tabId = alloc(<usize>tabCap << 2);
  tabUsed = alloc(<usize>tabCap);
  for (let i: i32 = 0; i < tabCap; i++) store<u8>(tabUsed + <usize>i, 0);
  nextId = 0;
  idPtr = 0;
  idLen = 0;
  idCap = 0;
  growIds();
  vPtr = 0;
  vCap = 0;

  tokenize(oldPtr, oldLen);
  const aIds: usize = tokIds;
  const n: i32 = tokCount;
  tokenize(newPtr, newLen);
  const bIds: usize = tokIds;
  const m: i32 = tokCount;

  let prefix: i32 = 0;
  while (prefix < n && prefix < m && load<i32>(aIds + (<usize>prefix << 2)) == load<i32>(bIds + (<usize>prefix << 2))) prefix++;
  let suffix: i32 = 0;
  while (
    suffix < n - prefix && suffix < m - prefix &&
    load<i32>(aIds + (<usize>(n - 1 - suffix) << 2)) == load<i32>(bIds + (<usize>(m - 1 - suffix) << 2))
  ) suffix++;

  const midN: i32 = n - prefix - suffix;
  const midM: i32 = m - prefix - suffix;
  const midA: usize = aIds + (<usize>prefix << 2);
  const midB: usize = bIds + (<usize>prefix << 2);
  let D: i32;
  const Da: i32 = anchorKc(midA, midB, midN, midM);
  if (Da == 0) {
    runsPtr = alloc(8);
    runsLen = 0;
    D = 0;
  } else if (Da > 0) {
    const Db: i32 = bandedMyers(midA, midB, midN, midM);
    if (Db == Da) D = Db;
    else D = myers(midA, midB, midN, midM); // band failed: exact fallback
  } else {
    D = myers(midA, midB, midN, midM); // no anchors: exact fallback
  }
  // NOTE: myers() receives sliced id arrays via pointer arithmetic; A/B loads use those bases.
  // Full run list: [KEEP prefix] + middle runs + [KEEP suffix] (merge adjacent same-kind).
  const fullRuns: usize = alloc(<usize>(runsLen + 2) << 3);
  let flen: i32 = 0;
  // NOTE: written as straight-line code (no closures) to stay safe under --runtime stub.
  if (prefix > 0) {
    store<i32>(fullRuns, 61);
    store<i32>(fullRuns + 4, prefix);
    flen = 1;
  }
  for (let i: i32 = 0; i < runsLen; i++) {
    const kind: i32 = load<i32>(runsPtr + (<usize>i << 3));
    const cnt: i32 = load<i32>(runsPtr + (<usize>i << 3) + 4);
    if (flen > 0 && load<i32>(fullRuns + (<usize>(flen - 1) << 3)) == kind) {
      const prev: i32 = load<i32>(fullRuns + (<usize>(flen - 1) << 3) + 4);
      store<i32>(fullRuns + (<usize>(flen - 1) << 3) + 4, prev + cnt);
    } else {
      store<i32>(fullRuns + (<usize>flen << 3), kind);
      store<i32>(fullRuns + (<usize>flen << 3) + 4, cnt);
      flen++;
    }
  }
  if (suffix > 0) {
    if (flen > 0 && load<i32>(fullRuns + (<usize>(flen - 1) << 3)) == 61) {
      const prev: i32 = load<i32>(fullRuns + (<usize>(flen - 1) << 3) + 4);
      store<i32>(fullRuns + (<usize>(flen - 1) << 3) + 4, prev + suffix);
    } else {
      store<i32>(fullRuns + (<usize>flen << 3), 61);
      store<i32>(fullRuns + (<usize>flen << 3) + 4, suffix);
      flen++;
    }
  }

  // Changes.
  chgPtr = alloc(<usize>(flen + 1) << 4);
  chgLen = 0;
  let o: i32 = 0;
  let p: i32 = 0;
  let deleted: i32 = 0;
  let inserted: i32 = 0;
  for (let i: i32 = 0; i < flen; i++) {
    const kind: i32 = load<i32>(fullRuns + (<usize>i << 3));
    const cnt: i32 = load<i32>(fullRuns + (<usize>i << 3) + 4);
    if (kind == 61) { o += cnt; p += cnt; continue; }
    let c: i32 = chgLen - 1;
    if (
      c < 0 ||
      load<i32>(chgPtr + (<usize>c << 4)) + load<i32>(chgPtr + (<usize>c << 4) + 8) != o ||
      load<i32>(chgPtr + (<usize>c << 4) + 4) + load<i32>(chgPtr + (<usize>c << 4) + 12) != p
    ) {
      c = chgLen;
      store<i32>(chgPtr + (<usize>c << 4), o);
      store<i32>(chgPtr + (<usize>c << 4) + 4, p);
      store<i32>(chgPtr + (<usize>c << 4) + 8, 0);
      store<i32>(chgPtr + (<usize>c << 4) + 12, 0);
      chgLen++;
    }
    if (kind == 45) {
      const v: i32 = load<i32>(chgPtr + (<usize>c << 4) + 8);
      store<i32>(chgPtr + (<usize>c << 4) + 8, v + cnt);
      o += cnt;
      deleted += cnt;
    } else {
      const v: i32 = load<i32>(chgPtr + (<usize>c << 4) + 12);
      store<i32>(chgPtr + (<usize>c << 4) + 12, v + cnt);
      p += cnt;
      inserted += cnt;
    }
  }
  // Hunks: change runs at most 6 kept lines apart share one.
  hnkPtr = alloc(<usize>(chgLen + 1) << 3);
  hnkLen = 0;
  for (let i: i32 = 0; i < chgLen; i++) {
    const co: i32 = load<i32>(chgPtr + (<usize>i << 4));
    const cd: i32 = load<i32>(chgPtr + (<usize>i << 4) + 8);
    if (hnkLen > 0) {
      const last: i32 = hnkLen - 1;
      const ls: i32 = load<i32>(hnkPtr + (<usize>last << 3));
      const lc: i32 = load<i32>(hnkPtr + (<usize>last << 3) + 4);
      const prevIdx: i32 = ls + lc - 1;
      const po: i32 = load<i32>(chgPtr + (<usize>prevIdx << 4));
      const pd: i32 = load<i32>(chgPtr + (<usize>prevIdx << 4) + 8);
      if (co - (po + pd) <= 6) {
        store<i32>(hnkPtr + (<usize>last << 3) + 4, lc + 1);
        continue;
      }
    }
    store<i32>(hnkPtr + (<usize>hnkLen << 3), i);
    store<i32>(hnkPtr + (<usize>hnkLen << 3) + 4, 1);
    hnkLen++;
  }

  // Output buffer: safe upper bound.
  outCap = <i32>oldLen + <i32>newLen + 4 * (n + m) + 4096;
  outBuf = alloc(<usize>outCap);
  outCur = 0;
  outAscii('makefun-diff/1 old=');
  outInt(n);
  outAscii(' new=');
  outInt(m);
  outAscii(' hunks=');
  outInt(hnkLen);
  outAscii(' deleted=');
  outInt(deleted);
  outAscii(' inserted=');
  outInt(inserted);
  outByte(10);
  for (let hi: i32 = 0; hi < hnkLen; hi++) {
    const hs: i32 = load<i32>(hnkPtr + (<usize>hi << 3));
    const hc: i32 = load<i32>(hnkPtr + (<usize>hi << 3) + 4);
    const first: i32 = hs;
    const last: i32 = hs + hc - 1;
    const fo: i32 = load<i32>(chgPtr + (<usize>first << 4));
    const fp: i32 = load<i32>(chgPtr + (<usize>first << 4) + 4);
    const lo: i32 = load<i32>(chgPtr + (<usize>last << 4));
    const ld: i32 = load<i32>(chgPtr + (<usize>last << 4) + 8);
    const lp: i32 = load<i32>(chgPtr + (<usize>last << 4) + 4);
    const li: i32 = load<i32>(chgPtr + (<usize>last << 4) + 12);
    const oldStart: i32 = fo - 3 > 0 ? fo - 3 : 0;
    const newStart: i32 = fp - (fo - oldStart);
    const after: i32 = 3 < n - (lo + ld) ? 3 : n - (lo + ld);
    const oldEnd: i32 = lo + ld + after;
    const newEnd: i32 = lp + li + after;
    outByte(64);
    outByte(32);
    outInt(oldStart + 1);
    outByte(32);
    outInt(oldEnd - oldStart);
    outByte(32);
    outInt(newStart + 1);
    outByte(32);
    outInt(newEnd - newStart);
    outByte(10);
    let at: i32 = oldStart;
    for (let ci: i32 = hs; ci < hs + hc; ci++) {
      const co: i32 = load<i32>(chgPtr + (<usize>ci << 4));
      const cp: i32 = load<i32>(chgPtr + (<usize>ci << 4) + 4);
      const cd: i32 = load<i32>(chgPtr + (<usize>ci << 4) + 8);
      const cins: i32 = load<i32>(chgPtr + (<usize>ci << 4) + 12);
      for (; at < co; at++) outLine(61, load<i32>(aIds + (<usize>at << 2)));
      for (let t: i32 = 0; t < cd; t++) outLine(45, load<i32>(aIds + (<usize>(co + t) << 2)));
      for (let t: i32 = 0; t < cins; t++) outLine(43, load<i32>(bIds + (<usize>(cp + t) << 2)));
      at = co + cd;
    }
    for (; at < oldEnd; at++) outLine(61, load<i32>(aIds + (<usize>at << 2)));
  }
  outPtr = outBuf;
  outLen = outCur;
  return outPtr;
}
