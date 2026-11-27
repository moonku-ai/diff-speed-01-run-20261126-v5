# diff-speed v5 — fast exact diff (WASM banded Myers)

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/moonku-ai/diff-speed-01-run-20261126-v5/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/moonku-ai/diff-speed-01-run-20261126-v5/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

Entry for the [make.fun bounty "Diff two texts faster"](https://make.fun/bounty/diff-speed-01-run-20261126)
(`diff-speed-01-run-20261126`): compute the exact `makefun-diff/1` patch for
two large texts (20k–40k lines each) as fast as possible.

## How it works

- **Anchor + LIS centre.** Lines unique in both texts are anchors; the kept
  anchors are the lexicographically smallest longest increasing subsequence
  of their new positions (Fenwick tree for suffix maxima, greedy forward
  selection — Myers' deletion tie-break is exactly the lex-smallest
  old-position LCS). Between consecutive kept anchors, a small exact Myers
  runs on the gap (sum of gap D² ≈ 20k vs D² ≈ 14M, max gap D ≤ 49).
- **Banded Myers, W=64.** The full Myers forward search runs only for
  diagonals k in [k_anchor(d) − 64, k_anchor(d) + 64]. Measured worst
  deviation of the true Myers path from the anchor path is 6 diagonals over
  20 case sets, so the band has ~10x margin — and the result is still
  verified byte-identical against the oracle. If the band ever fails to reach
  the end, or finds a distance different from the anchor distance, the code
  falls back to the exact full Myers.
- **Exact everywhere else.** Tokenize + FNV-1a line interning (8-byte words),
  prefix/suffix trim, deletion-wins tie-break, no edge pruning, patch with
  3 lines of context and hunks merged at ≤ 6 kept lines — the same rule as
  makefun-diff 1.0.0, so every answer is byte-identical.
- **Scalar JS fallback.** Non-ASCII input, or a WASM trap (only when a case
  has no unique-line anchors and a huge edit distance — far outside the
  generator envelope), is answered by a plain scalar Myers in `solve.js`
  instead of failing.

## Results (local, practice set of 4 cases)

| version | solve-only median (4 cases) | runBatch median |
| ------- | --------------------------- | --------------- |
| v3      | —                           | ~145 ms E2E     |
| v4      | ~106 ms                     | ~106 ms         |
| v5      | **~52 ms**                  | **~90 ms**      |

Differential-tested against the kit oracle (`makefun-diff` 1.0.0): practice
4/4 byte-identical plus expected.json 4/4, 200 freshly generated cases
(50 seeds) byte-identical, 26 edge cases byte-identical — 254 cases exact.

## Files

- `solve.js` — `run(input)` for one case, `runBatch(casesJsonBytes)` for a
  whole `cases.json`, plus the scalar fallback.
- `solve.wasm` / `solve.ts` — the WASM module and its AssemblyScript source.
- `main.ts` — batch driver: reads `/input/cases.json`, writes
  `/output/answers.json`.
- `package.json`, `LICENSE` (MIT).

## Run locally

```sh
node main.ts   # with MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR set
```
