// diff-speed v5 — drop-in for makefun-diff 1.0.0.
// Primary path: WASM banded Myers in solve.wasm (source solve.ts, written
// from scratch in this session). run(input) answers one case; runBatch answers
// a whole cases.json in one call. Fallbacks: non-ASCII input, or a WASM trap
// (only when a case has no unique-line anchors and a huge edit distance — far
// outside the generator envelope), fall back to the scalar JS Myers below,
// so the entry still answers every case exactly instead of failing.

import { readFileSync } from 'node:fs';

const wasmBytes = readFileSync(new URL('./solve.wasm', import.meta.url));
const instance = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), {});
const mem = instance.exports.memory;
const enc = new TextEncoder();
const dec = new TextDecoder();

/** makefun-diff 1.0.0's answer for one case's input, via WASM. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const ob = enc.encode(input.old);
  const nb = enc.encode(input.new);
  // Non-ASCII input: byte length differs from string length -> exact JS fallback.
  if (ob.length !== input.old.length || nb.length !== input.new.length) return runJS(input);
  try {
    instance.exports.reset();
    const op = instance.exports.alloc(ob.length);
    const np = instance.exports.alloc(nb.length);
    new Uint8Array(mem.buffer, op, ob.length).set(ob);
    new Uint8Array(mem.buffer, np, nb.length).set(nb);
    const outPtr = instance.exports.solve(op, ob.length, np, nb.length);
    const outLen = instance.exports.getOutLen();
    return dec.decode(new Uint8Array(mem.buffer, outPtr, outLen));
  } catch {
    return runJS(input);
  }
}

/** Answers a whole cases.json (Buffer/Uint8Array) in one call. */
export function runBatch(casesJsonBytes) {
  const cases = JSON.parse(dec.decode(casesJsonBytes));
  const answers = cases.map((c) => run(c.input));
  return enc.encode(JSON.stringify(answers));
}

// ---------------------------------------------------------------------------
// Scalar fallback: the same rule as makefun-diff 1.0.0, written from its
// header (tokenize; common prefix, then suffix; Myers greedy search keeping
// on each diagonal the path furthest into the old text, deletion on ties,
// never past either end, following every run of equal lines; first path to
// both ends wins; patch with 3 lines of context, hunks merged at <= 6).
// Lines are interned to integer ids and Myers runs on Int32Array, with a
// flat trace of V rows for backtrack.
// ---------------------------------------------------------------------------

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const CONTEXT = 3;
const FORMAT = 'makefun-diff/1';
const SENT = -2147483648;

function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(`${parts[i]}\n`);
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/** Myers greedy on id arrays; returns edit runs [{kind,count}] for A -> B. */
function editRuns(A, B) {
  const N = A.length;
  const M = B.length;
  if (N === 0 && M === 0) return [];
  let cap = 1 << 20;
  let V = new Int32Array(cap);
  const rowOff = (d) => (d * (d + 1)) >> 1;
  const ensure = (d) => {
    const need = rowOff(d) + d + 1;
    if (need > 25000000) throw new Error('myers fallback: edit distance too large for the flat trace');
    if (need <= cap) return;
    let ncap = cap;
    while (ncap < need) ncap *= 2;
    const nV = new Int32Array(ncap);
    nV.set(V);
    V = nV;
    cap = ncap;
  };
  const get = (d, k) => {
    if (k < -d || k > d) return SENT;
    return V[rowOff(d) + ((k + d) >> 1)];
  };
  const set = (d, k, v) => { V[rowOff(d) + ((k + d) >> 1)] = v; };
  const snake = (x, y) => {
    while (x + 1 < N && y + 1 < M && A[x + 1] === B[y + 1]) { x++; y++; }
    return x;
  };
  ensure(0);
  set(0, 0, SENT);
  let x0 = snake(-1, -1);
  set(0, 0, x0);
  let D = -1;
  let kf = 0;
  if (x0 + 1 >= N && x0 - 0 + 1 >= M) { D = 0; kf = 0; }
  for (let d = 1; D < 0; d++) {
    ensure(d);
    const off = rowOff(d);
    for (let i = 0; i <= d; i++) V[off + i] = SENT;
    for (let k = -d; k <= d; k += 2) {
      const rm = get(d - 1, k - 1);
      const ad = get(d - 1, k + 1);
      const canRemove = rm !== SENT && rm + 1 < N;
      const canAdd = ad !== SENT && ad - k < M;
      if (!canRemove && !canAdd) continue;
      const byDel = canRemove ? rm + 1 : -2;
      const byIns = canAdd ? ad : -2;
      const isDel = byDel >= byIns;
      const xStart = isDel ? rm + 1 : ad;
      const x = snake(xStart, xStart - k);
      set(d, k, x);
      if (x + 1 >= N && x - k + 1 >= M) { D = d; kf = k; break; }
    }
  }
  const rev = [];
  let d = D;
  let k = kf;
  let x = get(D, kf);
  while (d > 0) {
    const rm = get(d - 1, k - 1);
    const ad = get(d - 1, k + 1);
    const canRemove = rm !== SENT && rm + 1 < N;
    const canAdd = ad !== SENT && ad - k < M;
    const byDel = canRemove ? rm + 1 : -2;
    const byIns = canAdd ? ad : -2;
    const isDel = byDel >= byIns;
    const xStart = isDel ? rm + 1 : ad;
    if (x > xStart) rev.push({ kind: KEEP, count: x - xStart });
    rev.push({ kind: isDel ? DELETE : INSERT, count: 1 });
    x = isDel ? rm : ad;
    k = isDel ? k - 1 : k + 1;
    d--;
  }
  if (x > -1) rev.push({ kind: KEEP, count: x + 1 });
  rev.reverse();
  const runs = [];
  for (const r of rev) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

function runJS(input) {
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  const map = new Map();
  let nextId = 0;
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  for (let i = 0; i < n; i++) {
    let id = map.get(a[i]);
    if (id === undefined) { id = nextId++; map.set(a[i], id); }
    A[i] = id;
  }
  for (let i = 0; i < m; i++) {
    let id = map.get(b[i]);
    if (id === undefined) { id = nextId++; map.set(b[i], id); }
    B[i] = id;
  }
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h?.[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
