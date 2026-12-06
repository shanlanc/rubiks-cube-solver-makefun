// rubiks-cube-solver-01 entry: a two-phase (Kociemba) solver that, unlike a first-solution
// solver, keeps hunting for shorter solutions within a fixed, deterministic work budget
// (node counters only, never the clock), so two runs on the same set answer byte for byte
// the same.
//
// Layout of the search:
//   pass 1: a first solution per cube — minimal phase 1 into the subgroup
//           G1 = <U, D, R2, L2, F2, B2> (all orientations zero, slice edges in the slice),
//           then minimal phase 2 inside G1 — written out before any optimisation;
//   pass 2: enumerate phase-1 endpoints of growing length; at each endpoint run phase 2
//           with a depth cap that only accepts a strictly shorter total, each attempt
//           under its own node sub-budget. The enumeration is pruned by the phase-1 pair
//           distances (slice/flip, slice/twist, twist/flip) and by solved-directed total
//           bounds (corner-permutation, slice-sorted and twist/flip distances of the
//           current state lower-bound the moves any completion still needs). The inverse
//           cube is improved the same way and the better of the two (inverted back) wins.
//   All tables are built at startup by breadth-first search from the solved cube;
//   nothing is read but the input directory.
//
// The cube model is the standard cubie model (Kociemba): corners URF UFL ULB UBR DFR DLF
// DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR; the facelet string is Kociemba's
// order (faces U, R, F, D, L, B, nine facelets each). A move is face * 3 + power with
// power 0 = clockwise quarter, 1 = half, 2 = counter-clockwise quarter (half-turn metric).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model

const FACE_NAME = 'URFDLB';

// The six clockwise quarter turns as cubie permutations / orientation deltas, in the
// convention: applying move m to cube c gives c' with c'.cp[i] = c.cp[m.cp[i]] and
// c'.co[i] = c.co[m.cp[i]] + m.co[i] (likewise for edges).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

function identityCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// c := c * m, in place (scratch arrays keep this allocation-free).
const _tcp = new Array(8), _tco = new Array(8), _tep = new Array(12), _teo = new Array(12);
function multiplyInto(c, m) {
  for (let i = 0; i < 8; i++) { const f = m.cp[i]; _tcp[i] = c.cp[f]; _tco[i] = c.co[f] + m.co[i]; }
  for (let i = 0; i < 12; i++) { const f = m.ep[i]; _tep[i] = c.ep[f]; _teo[i] = c.eo[f] + m.eo[i]; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _tcp[i]; c.co[i] = _tco[i] % 3; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _tep[i]; c.eo[i] = _teo[i] % 2; }
}

// The 18 moves: MOVES[face * 3 + power], power 0/1/2 = 1/2/3 clockwise quarters.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const once = identityCube(); multiplyInto(once, BASIC[f]);
  const twice = identityCube(); multiplyInto(twice, BASIC[f]); multiplyInto(twice, BASIC[f]);
  const thrice = identityCube(); multiplyInto(thrice, BASIC[f]); multiplyInto(thrice, BASIC[f]); multiplyInto(thrice, BASIC[f]);
  MOVES.push(once, twice, thrice);
}

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function cubeFromFacelets(s) {
  const c = identityCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) {
      const col = s[CORNER_FACELET[i][ori]];
      if (col === 'U' || col === 'D') break;
    }
    const primary = s[CORNER_FACELET[i][ori]];
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    c.co[i] = ori;
    for (let j = 0; j < 8; j++) {
      if (CORNER_COLOR[j][0] === primary && CORNER_COLOR[j][1] === c1 && CORNER_COLOR[j][2] === c2) { c.cp[i] = j; break; }
    }
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    for (let j = 0; j < 12; j++) {
      if (EDGE_COLOR[j][0] === a && EDGE_COLOR[j][1] === b) { c.ep[i] = j; c.eo[i] = 0; break; }
      if (EDGE_COLOR[j][0] === b && EDGE_COLOR[j][1] === a) { c.ep[i] = j; c.eo[i] = 1; break; }
    }
  }
  return c;
}

function inverseCube(c) {
  const inv = identityCube();
  for (let i = 0; i < 8; i++) inv.cp[c.cp[i]] = i;
  for (let i = 0; i < 8; i++) inv.co[i] = (3 - c.co[inv.cp[i]]) % 3;
  for (let i = 0; i < 12; i++) inv.ep[c.ep[i]] = i;
  for (let i = 0; i < 12; i++) inv.eo[i] = (2 - c.eo[inv.ep[i]]) % 2;
  return inv;
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------- coordinates

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 4; k++) BINOM[n].push(k === 0 ? 1 : n < k ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }

function twistCoord(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function flipCoord(c) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + c.eo[i]; return f; }
function sliceCoord(c) {
  // Combinatorial rank of the slice edges' positions, numbered so the solved cube (slice
  // edges in the slice positions 8..11, whose raw rank is the maximum, 494) is 0.
  let s = 0, seen = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { seen++; s += BINOM[i][seen]; }
  return 494 - s;
}
function permRank(a, n) {
  let r = 0;
  for (let i = 0; i < n - 1; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) cnt++; r += cnt * FACT[n - 1 - i]; }
  return r;
}
function permUnrank(r, n, base) {
  const a = new Array(n), used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    let k = (r / FACT[n - 1 - i]) | 0; r -= k * FACT[n - 1 - i];
    for (let j = 0; ; j++) if (!used[j]) { if (k === 0) { a[i] = base + j; used[j] = true; break; } k--; }
  }
  return a;
}
function cornPermCoord(c) { return permRank(c.cp, 8); }
function edgePermCoord(c) { return permRank(c.ep, 8); } // first 8 entries; valid in G1
function slicePermCoord(c) { return permRank([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8], 4); }

// The "slice sorted" coordinate: which positions the four slice edges occupy (495 ways)
// together with their order there (24 ways) = 11880. Its distance to the solved value,
// over all 18 moves, lower-bounds the moves any completion still needs.
function ssCoord(c) {
  let raw = 0, seen = 0; const seq = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { seen++; raw += BINOM[i][seen]; seq.push(c.ep[i] - 8); }
  return raw * 24 + permRank(seq, 4);
}
function unrankComb(raw) {
  let rem = raw; const pos = [0, 0, 0, 0];
  for (let j = 3; j >= 0; j--) { let p = j; while (BINOM[p + 1][j + 1] <= rem) p++; pos[j] = p; rem -= BINOM[p][j + 1]; }
  return pos;
}

// ---------------------------------------------------------------- move tables

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM = 40320, N_SPERM = 24;
// The 10 moves of G1, as indices into MOVES: U U2 U' D D2 D' R2 F2 L2 B2.
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

let twistMove, flipMove, sliceMove, cornMove, edgeMove, spermMove;
let cornFull, ssMove;
let prunSF, prunST, prunCS, prunES;
let cornDist, ssDist, distTF;

function buildMoveTables() {
  const scratch = identityCube();
  twistMove = new Uint16Array(N_TWIST * 18);
  for (let t = 0; t < N_TWIST; t++) {
    const c = identityCube(); let x = t, sum = 0;
    for (let i = 6; i >= 0; i--) { c.co[i] = x % 3; sum += c.co[i]; x = (x / 3) | 0; }
    c.co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      scratch.cp = c.cp.slice(); scratch.co = c.co.slice(); scratch.ep = c.ep.slice(); scratch.eo = c.eo.slice();
      multiplyInto(scratch, MOVES[m]);
      twistMove[t * 18 + m] = twistCoord(scratch);
    }
  }
  flipMove = new Uint16Array(N_FLIP * 18);
  for (let f = 0; f < N_FLIP; f++) {
    const c = identityCube(); let sum = 0;
    for (let i = 10; i >= 0; i--) { c.eo[i] = (f >> (10 - i)) & 1; sum += c.eo[i]; }
    c.eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      scratch.cp = c.cp.slice(); scratch.co = c.co.slice(); scratch.ep = c.ep.slice(); scratch.eo = c.eo.slice();
      multiplyInto(scratch, MOVES[m]);
      flipMove[f * 18 + m] = flipCoord(scratch);
    }
  }
  sliceMove = new Uint16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    // unrank the combination: positions p0<p1<p2<p3 of the slice edges (raw rank 494 - s)
    let rem = 494 - s; const pos = [0, 0, 0, 0];
    for (let j = 3; j >= 0; j--) { let p = j; while (BINOM[p + 1][j + 1] <= rem) p++; pos[j] = p; rem -= BINOM[p][j + 1]; }
    const c = identityCube(); const inSlice = new Array(12).fill(false);
    pos.forEach((p, j) => { c.ep[p] = 8 + j; inSlice[p] = true; });
    let nxt = 0; for (let i = 0; i < 12; i++) if (!inSlice[i]) c.ep[i] = nxt++;
    for (let m = 0; m < 18; m++) {
      scratch.cp = c.cp.slice(); scratch.co = c.co.slice(); scratch.ep = c.ep.slice(); scratch.eo = c.eo.slice();
      multiplyInto(scratch, MOVES[m]);
      sliceMove[s * 18 + m] = sliceCoord(scratch);
    }
  }
  cornMove = new Uint16Array(N_PERM * 10);
  edgeMove = new Uint16Array(N_PERM * 10);
  for (let r = 0; r < N_PERM; r++) {
    const p = permUnrank(r, 8, 0);
    const cc = identityCube(); cc.cp = p.slice();
    const ec = identityCube(); for (let i = 0; i < 8; i++) ec.ep[i] = p[i];
    for (let j = 0; j < 10; j++) {
      const a = identityCube(); a.cp = cc.cp.slice(); a.co = cc.co.slice(); a.ep = cc.ep.slice(); a.eo = cc.eo.slice();
      multiplyInto(a, MOVES[P2[j]]); cornMove[r * 10 + j] = cornPermCoord(a);
      const b = identityCube(); b.cp = ec.cp.slice(); b.co = ec.co.slice(); b.ep = ec.ep.slice(); b.eo = ec.eo.slice();
      multiplyInto(b, MOVES[P2[j]]); edgeMove[r * 10 + j] = edgePermCoord(b);
    }
  }
  cornFull = new Uint16Array(N_PERM * 18);
  for (let r = 0; r < N_PERM; r++) {
    const p = permUnrank(r, 8, 0);
    const c = identityCube(); c.cp = p.slice();
    for (let m = 0; m < 18; m++) {
      const a = identityCube(); a.cp = c.cp.slice(); a.co = c.co.slice(); a.ep = c.ep.slice(); a.eo = c.eo.slice();
      multiplyInto(a, MOVES[m]); cornFull[r * 18 + m] = cornPermCoord(a);
    }
  }
  ssMove = new Uint16Array(11880 * 18);
  for (let x = 0; x < 11880; x++) {
    const pos = unrankComb((x / 24) | 0);
    const perm = permUnrank(x % 24, 4, 0);
    const c = identityCube(); const inSlice = new Array(12).fill(false);
    pos.forEach((p, j) => { c.ep[p] = 8 + perm[j]; inSlice[p] = true; });
    let nxt = 0; for (let i = 0; i < 12; i++) if (!inSlice[i]) c.ep[i] = nxt++;
    for (let m = 0; m < 18; m++) {
      const a = identityCube(); a.cp = c.cp.slice(); a.co = c.co.slice(); a.ep = c.ep.slice(); a.eo = c.eo.slice();
      multiplyInto(a, MOVES[m]); ssMove[x * 18 + m] = ssCoord(a);
    }
  }
  spermMove = new Uint8Array(N_SPERM * 10);
  for (let r = 0; r < N_SPERM; r++) {
    const p = permUnrank(r, 4, 8);
    const c = identityCube(); for (let i = 0; i < 4; i++) c.ep[8 + i] = p[i];
    for (let j = 0; j < 10; j++) {
      const a = identityCube(); a.cp = c.cp.slice(); a.co = c.co.slice(); a.ep = c.ep.slice(); a.eo = c.eo.slice();
      multiplyInto(a, MOVES[P2[j]]); spermMove[r * 10 + j] = slicePermCoord(a);
    }
  }
}

// Breadth-first distances from the goal over a pair of coordinates.
// nextA/nextB are the move tables; index = a * sizeB + b.
function bfsPair(sizeA, sizeB, moveA, moveB, movesPerState, strideA, strideB) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  dist[0] = 0; queue[qt++] = 0;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const d = dist[cur] + 1;
    const baseA = a * strideA, baseB = b * strideB;
    for (let m = 0; m < movesPerState; m++) {
      const na = moveA[baseA + m], nb = moveB[baseB + m];
      const nidx = na * sizeB + nb;
      if (dist[nidx] === 255) { dist[nidx] = d; queue[qt++] = nidx; }
    }
  }
  return dist;
}

// Breadth-first distances over a single coordinate's move table.
function bfsSingle(size, table, stride, start) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[start] = 0; queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const d = dist[cur] + 1;
    const base = cur * stride;
    for (let m = 0; m < stride; m++) {
      const n = table[base + m];
      if (dist[n] === 255) { dist[n] = d; queue[qt++] = n; }
    }
  }
  return dist;
}

function buildPruning() {
  prunSF = bfsPair(N_SLICE, N_FLIP, sliceMove, flipMove, 18, 18, 18);
  prunST = bfsPair(N_SLICE, N_TWIST, sliceMove, twistMove, 18, 18, 18);
  prunCS = bfsPair(N_PERM, N_SPERM, cornMove, spermMove, 10, 10, 10);
  prunES = bfsPair(N_PERM, N_SPERM, edgeMove, spermMove, 10, 10, 10);
  cornDist = bfsSingle(N_PERM, cornFull, 18, 0);
  ssDist = bfsSingle(11880, ssMove, 18, ssCoord(identityCube()));
  distTF = bfsPair(N_TWIST, N_FLIP, twistMove, flipMove, 18, 18, 18);
}

// ---------------------------------------------------------------- search

const ABORT = { abort: true };
const ABORT2 = { abort2: true };
let nodes = 0;       // deterministic work counter: every DFS node visit
let nodeBudget = 0;  // per-solve-call cap on nodes

const oppFace = (f) => (f < 3 ? f + 3 : f - 3);

// Face-sequence pruning shared by both phases: never turn the same face twice in a row,
// never turn a face, its opposite, then the first face again (A B A with B opposite A is
// never in a shortest sequence: A and B commute, so it shortens to B A2), and opposite
// faces are taken in one fixed order (they commute, so no length is lost).
function faceAllowed(f, lastF, prevF) {
  if (f === lastF) return false;
  if (lastF >= 0 && f === oppFace(lastF) && f < lastF) return false;
  if (prevF >= 0 && f === prevF && lastF === oppFace(f)) return false;
  return true;
}

// Phase 2 DFS over (cornPerm, edgePerm, slicePerm); returns the move list or null.
const sol2 = [];
function dfs2(cp, ep, sp, depth, lastF, prevF) {
  if (++nodes > nodeBudget) throw ABORT;
  if (nodes > subBudget) throw ABORT2;
  if (depth === 0) return cp === 0 && ep === 0 && sp === 0;
  const h = Math.max(prunCS[cp * 24 + sp], prunES[ep * 24 + sp]);
  if (h > depth) return false;
  for (let j = 0; j < 10; j++) {
    const m = P2[j], f = (m / 3) | 0;
    if (!faceAllowed(f, lastF, prevF)) continue;
    sol2.push(m);
    if (dfs2(cornMove[cp * 10 + j], edgeMove[ep * 10 + j], spermMove[sp * 10 + j], depth - 1, f, lastF)) return true;
    sol2.pop();
  }
  return false;
}

// Phase-2 coordinates of a cubie cube that is in G1.
function phase2Coords(c) {
  return [cornPermCoord(c), edgePermCoord(c), slicePermCoord(c)];
}

// Merge a phase-1 prefix and a phase-2 suffix at their boundary (same face twice merges
// into one move, or cancels); returns the combined move list.
function mergeBoundary(a, b) {
  if (a.length === 0) return b.slice();
  if (b.length === 0) return a.slice();
  const la = a[a.length - 1], fb = b[0];
  if (((la / 3) | 0) !== ((fb / 3) | 0)) return a.concat(b);
  const total = ((la % 3) + 1) + ((fb % 3) + 1); // quarter turns, 2..6 -> mod 4
  const q = total % 4;
  const out = a.slice(0, -1);
  if (q !== 0) out.push(((la / 3) | 0) * 3 + (q - 1));
  return out.concat(b.slice(1));
}

// The solver state for one cube.
let S = null;

// Try to improve S.best from the phase-1 endpoint currently in S.sol1 (length d1):
// run phase 2 with a depth cap that only accepts strictly shorter totals, each depth
// attempt under its own node sub-budget so one stubborn endpoint cannot eat the budget.
const SUB2_BUDGET = 400_000;
let subBudget = Number.MAX_SAFE_INTEGER;

function tryEndpoint(d1) {
  const c = { cp: S.cube.cp.slice(), co: S.cube.co.slice(), ep: S.cube.ep.slice(), eo: S.cube.eo.slice() };
  for (const m of S.sol1) multiplyInto(c, MOVES[m]);
  const [cp, ep, sp] = phase2Coords(c);
  const h2 = Math.max(prunCS[cp * 24 + sp], prunES[ep * 24 + sp]);
  const cap = S.best.length - d1 - 1;
  if (h2 > cap) return;
  const lastF = d1 ? ((S.sol1[d1 - 1] / 3) | 0) : -1;
  for (let d2 = h2; d2 <= cap; d2++) {
    sol2.length = 0;
    subBudget = nodes + SUB2_BUDGET;
    try {
      if (dfs2(cp, ep, sp, d2, lastF, -1)) {
        const cand = mergeBoundary(S.sol1, sol2);
        if (cand.length < S.best.length) S.best = cand;
        return;
      }
    } catch (e) { if (e === ABORT2) return; throw e; }
  }
}

// Enumerate every phase-1 prefix of length exactly d1 that reaches G1, trying phase 2
// at each endpoint. Prunes: the phase-1 distance bound (the prefix must still be able
// to reach G1 by d1) and a total-length bound — the corner-permutation, slice-sorted
// and (twist, flip) distances of the current state lower-bound the moves ANY completion
// from here needs, so a subtree that cannot beat the incumbent is cut at once.
function enumDfs(tw, fl, sl, cp, ss, d, d1, lastF, prevF) {
  if (++nodes > nodeBudget) throw ABORT;
  const tf = distTF[tw * N_FLIP + fl];
  if (d + Math.max(prunSF[sl * N_FLIP + fl], prunST[sl * N_TWIST + tw], tf) > d1) return;
  const tb = Math.max(cornDist[cp], ssDist[ss], tf);
  if (d + tb >= S.best.length) return;
  if (d === d1) { if (tw === 0 && fl === 0 && sl === 0) tryEndpoint(d1); return; }
  const twB = tw * 18, flB = fl * 18, slB = sl * 18, cpB = cp * 18, ssB = ss * 18;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (!faceAllowed(f, lastF, prevF)) continue;
    S.sol1.push(m);
    enumDfs(twistMove[twB + m], flipMove[flB + m], sliceMove[slB + m], cornFull[cpB + m], ssMove[ssB + m], d + 1, d1, f, lastF);
    S.sol1.pop();
  }
}

// Phase-1 DFS that stops at the first G1 endpoint of length <= limit (for the first
// solution); returns true when found, with the prefix in S.sol1.
function dfs1First(tw, fl, sl, d, limit, lastF, prevF) {
  if (++nodes > nodeBudget) throw ABORT;
  const h = Math.max(prunSF[sl * N_FLIP + fl], prunST[sl * N_TWIST + tw]);
  if (d + h > limit) return false;
  if (h === 0) return true;
  if (d === limit) return false;
  const twB = tw * 18, flB = fl * 18, slB = sl * 18;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (!faceAllowed(f, lastF, prevF)) continue;
    S.sol1.push(m);
    if (dfs1First(twistMove[twB + m], flipMove[flB + m], sliceMove[slB + m], d + 1, limit, f, lastF)) return true;
    S.sol1.pop();
  }
  return false;
}


function firstSolution(cube) {
  subBudget = Number.MAX_SAFE_INTEGER;
  const tw = twistCoord(cube), fl = flipCoord(cube), sl = sliceCoord(cube);
  const h1 = Math.max(prunSF[sl * N_FLIP + fl], prunST[sl * N_TWIST + tw]);
  for (let d1 = h1; ; d1++) {
    S.sol1 = [];
    if (!dfs1First(tw, fl, sl, 0, d1, -1, -1)) continue;
    const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
    for (const m of S.sol1) multiplyInto(c, MOVES[m]);
    const [cp, ep, sp] = phase2Coords(c);
    const h2 = Math.max(prunCS[cp * 24 + sp], prunES[ep * 24 + sp]);
    for (let d2 = h2; ; d2++) {
      sol2.length = 0;
      const lastF = S.sol1.length ? ((S.sol1[S.sol1.length - 1] / 3) | 0) : -1;
      if (dfs2(cp, ep, sp, d2, lastF, -1)) return mergeBoundary(S.sol1, sol2);
    }
  }
}

function invertSolution(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i], p = m % 3;
    out.push(((m / 3) | 0) * 3 + (p === 1 ? 1 : 2 - p));
  }
  return out;
}

// ---------------------------------------------------------------- driver

const MOVE_TOKEN = (m) => FACE_NAME[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Work budgets, in DFS nodes (deterministic; sized so the whole set stays far inside
// the 60 s wall on one slow CPU — see README).
const FIRST_BUDGET = 2_000_000;    // per cube, for the first solution (never binding in practice)
const OPT_BUDGET = 10_000_000;     // per cube, for the length optimisation

function main() {
  buildMoveTables();
  buildPruning();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes = ids.map((id) => cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim()));
  // Pass 1: a valid solution for every cube, written out before any optimisation.
  const answers = cubes.map((cube, i) => {
    nodes = 0;
    const sol = isSolved(cube) ? [] : solveCubeFirstOnly(cube);
    writeAnswer(O, ids[i], sol);
    return sol;
  });
  // Pass 2: spend the remaining work budget shortening each answer.
  cubes.forEach((cube, i) => {
    if (isSolved(cube)) return;
    nodes = 0;
    const sol = solveCubeImprove(cube, answers[i]);
    if (sol.length < answers[i].length) { answers[i] = sol; writeAnswer(O, ids[i], sol); }
  });
}

function writeAnswer(O, id, sol) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map(MOVE_TOKEN).join(' ') + '\n');
}

function solveCubeFirstOnly(cube) {
  nodeBudget = nodes + FIRST_BUDGET;
  S = { cube, sol1: [], best: null };
  try { return firstSolution(cube); } catch (e) { if (e !== ABORT) throw e; return firstSolutionNoBudget(cube); }
}

// firstSolution with an effectively unbounded budget (the first solution always exists
// and is found quickly; this path is only a safety net).
function firstSolutionNoBudget(cube) {
  nodeBudget = Number.MAX_SAFE_INTEGER;
  S = { cube, sol1: [], best: null };
  return firstSolution(cube);
}

// Improve an incumbent solution for one cube by enumerating phase-1 endpoints of
// growing length and letting each try to finish shorter. Returns the best found.
function improveFrom(cube, incumbent) {
  S = { cube, sol1: [], best: incumbent };
  const tw = twistCoord(cube), fl = flipCoord(cube), sl = sliceCoord(cube);
  const cp0 = cornPermCoord(cube), ss0 = ssCoord(cube);
  const h1 = Math.max(prunSF[sl * N_FLIP + fl], prunST[sl * N_TWIST + tw]);
  try {
    for (let d1 = h1; d1 + 1 < S.best.length; d1++) {
      S.sol1 = [];
      enumDfs(tw, fl, sl, cp0, ss0, 0, d1, -1, -1);
    }
  } catch (e) { if (e !== ABORT) throw e; }
  return S.best;
}

function solveCubeImprove(cube, incumbent) {
  nodeBudget = nodes + OPT_BUDGET;
  let best = improveFrom(cube, incumbent);
  if (nodes < nodeBudget) {
    // The inverse cube has a different two-phase tree and often a shorter one.
    const inv = inverseCube(cube);
    const invBest = improveFrom(inv, invertSolution(best));
    const back = invertSolution(invBest);
    if (back.length < best.length) best = back;
  }
  return best;
}

main();
