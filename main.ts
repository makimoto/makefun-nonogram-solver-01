import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FILLED = 1;
const EMPTY = 2;

type Line = {
  start: number;
  step: number;
  length: number;
  runs: number[];
  earliest: Int32Array;
  latest: Int32Array;
};
type State = { grid: Int8Array; unknown: Int32Array; left: number };
type Status = 'stable' | 'contradiction' | 'budget';

function solve(width: number, height: number, clues: number[][], maxWork: number): { grid: Int8Array; work: number } {
  const size = width * height;
  const longest = Math.max(width, height);
  const lines: Line[] = clues.map((runs, id) => {
    const length = id < height ? width : height;
    const earliest = new Int32Array(runs.length + 1);
    const latest = new Int32Array(runs.length + 1);
    latest[runs.length] = length;
    for (let i = 0; i < runs.length; i++) {
      earliest[i + 1] = earliest[i] + runs[i] + Number(i + 1 < runs.length);
    }
    for (let i = runs.length - 1; i >= 0; i--) {
      latest[i] = latest[i + 1] - runs[i] - Number(i + 1 < runs.length);
    }
    return id < height
      ? { start: id * width, step: 1, length, runs, earliest, latest }
      : { start: id - height, step: width, length, runs, earliest, latest };
  });
  const row = Int32Array.from({ length: size }, (_, i) => Math.floor(i / width));
  const col = Int32Array.from({ length: size }, (_, i) => height + i % width);
  const queue = new Int32Array(lines.length + 1);
  const pending = new Uint8Array(lines.length);
  let tail = 0;
  const cells = new Int8Array(longest);
  const blocked = new Int32Array(longest + 1);
  const states = (longest + 1) * (1 + Math.max(0, ...clues.map(runs => runs.length)));
  const forward = new Uint8Array(states);
  const backward = new Uint8Array(states);
  const cover = new Int32Array(longest + 1);
  const empty = new Uint8Array(longest);
  let work = 0;
  let beta = 0.8;
  let attemptCap = maxWork;
  // All passes, including weighted passes used for ranking, charge this counter.
  const mainBudget = Math.min(88 * size, maxWork);
  const repairBudget = 10 * size;
  let limit = mainBudget;
  let best = new Int8Array(size);
  let bestLeft = size;

  function enqueue(line: number): void {
    if (pending[line]) return;
    pending[line] = 1;
    queue[tail] = line;
    tail = (tail + 1) % queue.length;
  }

  function resetQueue(): void {
    tail = 0;
    pending.fill(0);
  }

  function assign(state: State, cell: number, value: number): void {
    state.grid[cell] = value;
    state.left--;
    state.unknown[row[cell]]--;
    state.unknown[col[cell]]--;
  }

  function remember(state: State): void {
    if (state.left < bestLeft) {
      bestLeft = state.left;
      best = state.grid.slice();
    }
  }

  function solveLine(state: State, id: number): boolean {
    const { start, step, length, runs, earliest, latest } = lines[id];
    if (latest[0] < 0) return false;
    if (!state.unknown[id]) {
      let run = 0;
      let count = 0;
      for (let i = 0, cell = start; i <= length; i++, cell += step) {
        if (i < length && state.grid[cell] === FILLED) {
          count++;
        } else if (count) {
          if (runs[run++] !== count) return false;
          count = 0;
        }
      }
      return run === runs.length;
    }
    const stride = length + 1;
    const end = runs.length * stride + length;
    forward.fill(0, 0, end + 1);
    backward.fill(0, 0, end + 1);
    cover.fill(0, 0, stride);
    empty.fill(0, 0, length);
    for (let i = 0, cell = start; i < length; i++, cell += step) {
      cells[i] = state.grid[cell];
      blocked[i + 1] = blocked[i] + Number(cells[i] === EMPTY);
    }

    // A vertex records the runs and cells consumed. A run edge also
    // consumes a separator when another run follows.
    forward[0] = 1;
    for (let run = 0; run <= runs.length; run++) {
      const base = run * stride;
      const count = runs[run] ?? length + 1;
      const separator = Number(run + 1 < runs.length);
      const lastStart = length - count - separator;
      for (let i = earliest[run]; i <= latest[run] && i < length; i++) {
        if (!forward[base + i]) continue;
        if (cells[i] !== FILLED) forward[base + i + 1] = 1;
        if (i <= lastStart && blocked[i] === blocked[i + count]
            && (!separator || cells[i + count] !== FILLED)) {
          forward[base + stride + i + count + separator] = 1;
        }
      }
    }
    if (!forward[end]) return false;

    // Edges connecting a reachable prefix to a viable suffix support
    // their cell values. Range increments mark filled spans.
    backward[end] = 1;
    for (let run = runs.length; run >= 0; run--) {
      const base = run * stride;
      const count = runs[run] ?? length + 1;
      const separator = Number(run + 1 < runs.length);
      const lastStart = length - count - separator;
      for (let i = Math.min(length - 1, latest[run]); i >= earliest[run]; i--) {
        if (!forward[base + i]) continue;
        if (cells[i] !== FILLED && backward[base + i + 1]) {
          backward[base + i] = 1;
          empty[i] = 1;
        }
        if (i <= lastStart && backward[base + stride + i + count + separator]
            && blocked[i] === blocked[i + count] && (!separator || cells[i + count] !== FILLED)) {
          backward[base + i] = 1;
          cover[i]++;
          cover[i + count]--;
          if (separator) empty[i + count] = 1;
        }
      }
    }

    let coverage = 0;
    for (let i = 0, cell = start; i < length; i++, cell += step) {
      coverage += cover[i];
      if (cells[i] || (coverage && empty[i])) continue;
      assign(state, cell, coverage ? FILLED : EMPTY);
      enqueue(id < height ? col[cell] : row[cell]);
    }
    return true;
  }

  function propagate(state: State): Status {
    let head = 0;
    while (head !== tail) {
      if (work >= limit) return 'budget';
      const line = queue[head];
      head = (head + 1) % queue.length;
      pending[line] = 0;
      work++;
      if (!solveLine(state, line)) return 'contradiction';
    }
    return 'stable';
  }

  function trial(state: State, cell: number, value: number): { state: State; status: Status } {
    const next = { grid: state.grid.slice(), unknown: state.unknown.slice(), left: state.left };
    assign(next, cell, value);
    resetQueue();
    enqueue(row[cell]);
    enqueue(col[cell]);
    return { state: next, status: propagate(next) };
  }

  const waysIn = new Float64Array(states);
  const waysOut = new Float64Array(states);
  const mass = new Float64Array(longest + 1);
  const toRow = new Float64Array(size);
  const toCol = new Float64Array(size);
  const oddsPrefix = new Float64Array(longest + 1);
  const confidence = new Float64Array(size);

  // Count weighted paths through the same line DAG. The other axis supplies
  // the incoming odds. Removing those odds from the resulting marginal gives
  // the line's message back to the other axis.
  function updateBeliefs(state: State, id: number): void {
    const { start, step, length, runs, earliest, latest } = lines[id];
    const stride = length + 1;
    const end = runs.length * stride + length;
    waysIn.fill(0, 0, end + 1);
    waysOut.fill(0, 0, end + 1);
    mass.fill(0, 0, stride);
    for (let i = 0, cell = start; i < length; i++, cell += step) {
      cells[i] = state.grid[cell];
      blocked[i + 1] = blocked[i] + Number(cells[i] === EMPTY);
    }
    const incoming = id < height ? toRow : toCol;
    const outgoing = id < height ? toCol : toRow;
    oddsPrefix[0] = 1;
    for (let i = 0, cell = start; i < length; i++, cell += step) {
      oddsPrefix[i + 1] = oddsPrefix[i] * (cells[i] ? 1 : Math.exp(incoming[cell]));
    }
    waysIn[0] = 1;
    for (let run = 0; run <= runs.length; run++) {
      const base = run * stride;
      const count = runs[run] ?? length + 1;
      const separator = Number(run + 1 < runs.length);
      for (let i = earliest[run]; i <= latest[run] && i < length; i++) {
        const ways = waysIn[base + i];
        if (!ways) continue;
        if (cells[i] !== FILLED) waysIn[base + i + 1] += ways;
        if (i + count + separator <= length && blocked[i] === blocked[i + count]
            && (!separator || cells[i + count] !== FILLED)) {
          waysIn[base + stride + i + count + separator] += ways * (oddsPrefix[i + count] / oddsPrefix[i]);
        }
      }
    }
    waysOut[end] = 1;
    for (let run = runs.length; run >= 0; run--) {
      const base = run * stride;
      const count = runs[run] ?? length + 1;
      const separator = Number(run + 1 < runs.length);
      for (let i = Math.min(length - 1, latest[run]); i >= earliest[run]; i--) {
        if (!waysIn[base + i]) continue;
        if (cells[i] !== FILLED) waysOut[base + i] = waysOut[base + i + 1];
        if (i + count + separator <= length && blocked[i] === blocked[i + count]
            && (!separator || cells[i + count] !== FILLED)) {
          const suffixes = waysOut[base + stride + i + count + separator] * (oddsPrefix[i + count] / oddsPrefix[i]);
          waysOut[base + i] += suffixes;
          const weight = waysIn[base + i] * suffixes;
          mass[i] += weight;
          mass[i + count] -= weight;
        }
      }
    }
    let filled = 0;
    for (let i = 0, cell = start; i < length; i++, cell += step) {
      filled += mass[i];
      if (cells[i]) continue;
      const fraction = Math.max(1e-10, Math.min(1 - 1e-10, filled / waysIn[end]));
      const message = beta * (Math.log(fraction / (1 - fraction)) - incoming[cell]);
      outgoing[cell] = Math.max(-5, Math.min(5, 0.55 * outgoing[cell] + 0.45 * message));
    }
  }

  function candidates(state: State, count: number): number[] {
    const { grid, unknown } = state;
    const indices: number[] = [];
    for (let round = 0; round < 2; round++) {
      for (let id = 0; id < lines.length && work < limit; id++) {
        if (!unknown[id]) continue;
        work++;
        updateBeliefs(state, id);
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i]) continue;
      const c = col[i];
      const neighbors = Number(i < width || grid[i - width] !== 0)
        + Number(i + width >= grid.length || grid[i + width] !== 0)
        + Number(c === height || grid[i - 1] !== 0)
        + Number(c === height + width - 1 || grid[i + 1] !== 0);
      confidence[i] = toRow[i] + toCol[i] + 0.025 * neighbors;
      indices.push(i);
    }
    indices.sort((a, b) => confidence[b] - confidence[a] || a - b);
    return indices.slice(0, count);
  }

  function search(state: State, depth: number): Int8Array | undefined {
    while (state.left && work < limit) {
      remember(state);
      let branch: [State, State] | undefined;
      const before = state.left;
      for (const cell of candidates(state, depth === 0 && size < 2500 ? size : 3)) {
        if (state.grid[cell]) continue;
        const a = trial(state, cell, FILLED);
        if (a.status === 'budget') return;
        if (a.status === 'stable' && !a.state.left) return a.state.grid;
        const b = trial(state, cell, EMPTY);
        if (b.status === 'budget') return;
        if (a.status === 'contradiction' && b.status === 'contradiction') return;
        if (b.status === 'stable' && !b.state.left) return b.state.grid;
        if (a.status === 'contradiction' || b.status === 'contradiction') {
          state = a.status === 'stable' ? a.state : b.state;
          branch = undefined;
          if (depth !== 0) break;
          continue;
        }

        resetQueue();
        let common = false;
        for (let i = 0; i < state.grid.length; i++) {
          const value = a.state.grid[i];
          if (!state.grid[i] && value && value === b.state.grid[i]) {
            assign(state, i, value);
            enqueue(row[i]);
            enqueue(col[i]);
            common = true;
          }
        }
        if (common) {
          const status = propagate(state);
          if (status === 'budget') remember(state);
          if (status !== 'stable') return;
          branch = undefined;
          if (depth !== 0) break;
          continue;
        }

        // Branch toward the believed value first: EMPTY first when beliefs lean empty.
        branch ??= toRow[cell] + toCol[cell] < 0 ? [b.state, a.state] : [a.state, b.state];
      }
      if (state.left < before) continue;
      if (branch) return search(branch[0], depth + 1) ?? search(branch[1], depth + 1);
      return;
    }
    remember(state);
    if (!state.left) return state.grid;
  }

  function fresh(grid?: Int8Array): State {
    const state: State = {
      grid: new Int8Array(size),
      unknown: Int32Array.from(lines, line => line.length),
      left: size,
    };
    if (grid) {
      for (let i = 0; i < size; i++) if (grid[i]) assign(state, i, grid[i]);
    }
    resetQueue();
    for (let id = 0; id < lines.length; id++) enqueue(id);
    return state;
  }

  // A nearly complete dead end can have an earlier wrong guess near the
  // remaining unknowns. Reopen a neighborhood and validate every line again.
  function repair(partial: Int8Array, radius: number, cross: boolean): Int8Array | undefined {
    const freeRows = new Uint8Array(height);
    const freeCols = new Uint8Array(width);
    for (let i = 0; i < size; i++) {
      if (partial[i]) continue;
      const y = row[i];
      const x = col[i] - height;
      freeRows.fill(1, Math.max(0, y - radius), y + radius + 1);
      freeCols.fill(1, Math.max(0, x - radius), x + radius + 1);
    }
    const grid = partial.slice();
    for (let i = 0; i < size; i++) {
      const r = freeRows[row[i]];
      const c = freeCols[col[i] - height];
      if (cross ? r || c : r && c) grid[i] = 0;
    }
    toRow.fill(0);
    toCol.fill(0);
    const restart = fresh(grid);
    if (propagate(restart) === 'stable') return search(restart, 0);
  }

  function runAttempt(cap: number): Int8Array | undefined {
    attemptCap = cap;
    limit = Math.min(cap, work + mainBudget);
    toRow.fill(0);
    toCol.fill(0);
    const state = fresh();
    const status = propagate(state);
    if (status !== 'stable') {
      if (status === 'budget') remember(state);
      return undefined;
    }
    let answer = search(state, 0);
    if (!answer && size > 2500 && bestLeft <= 0.04 * size) {
      const partial = best;
      const neighborhoods = [
        [0, false], [1, false], [2, false],
        [0, true], [1, true], [2, true],
      ] as const;
      for (const [radius, cross] of neighborhoods) {
        limit = Math.min(attemptCap, limit + repairBudget);
        answer = repair(partial, radius, cross);
        if (answer) break;
      }
    }
    if (!answer && size > 2500 && bestLeft <= 0.25 * size) {
      const partial = best;
      // Half-grid domain-wall repair: clear one half, keep the other coherent domain.
      const halves: Array<(x: number, y: number) => boolean> = [
        (_x, y) => y < (height >> 1),
        (_x, y) => y >= (height >> 1),
        (x, _y) => x < (width >> 1),
        (x, _y) => x >= (width >> 1),
      ];
      for (const clear of halves) {
        if (work >= attemptCap) break;
        limit = Math.min(attemptCap, work + 20 * size);
        const grid = partial.slice();
        for (let i = 0; i < size; i++) if (clear(col[i] - height, row[i])) grid[i] = 0;
        toRow.fill(0);
        toCol.fill(0);
        const restart = fresh(grid);
        if (propagate(restart) === 'stable') {
          answer = search(restart, 0);
          if (answer) break;
        }
      }
    }
    return answer;
  }

  // Parameter-diverse attempts: attenuated BP (beta=0.8) first, then the
  // original unattenuated regime (beta=1.0) as an orthogonal restart.
  let answer = runAttempt(Math.min(maxWork, 90 * size));
  if (!answer && size > 2500 && work < maxWork) {
    beta = 1.0;
    answer = runAttempt(maxWork);
  }
  return { grid: answer ?? best, work };
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Deterministic global work pool across the whole set: puzzles run smallest
// first, unused work rolls over, and the total can never reach the wall.
const GLOBAL_WORK_BUDGET = 2_100_000;
let globalRemaining = GLOBAL_WORK_BUDGET;
const jobs: Array<{ id: string; width: number; height: number; lines: string[] }> = [];
for (const id of readdirSync(input).sort()) {
  const lines = readFileSync(join(input, id, 'puzzle.txt'), 'utf8').split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  jobs.push({ id, width, height, lines });
}
jobs.sort((a, b) => a.width * a.height - b.width * b.height || (a.id < b.id ? -1 : 1));
for (let jobIndex = 0; jobIndex < jobs.length; jobIndex++) {
  const { id, width, height, lines } = jobs[jobIndex];
  let grid: Int8Array;
  try {
    const clues = Array.from({ length: height + width }, (_, i) => {
      const tokens = lines[i + 1].trim().split(/\s+/).map(Number);
      if (tokens.length === 1 && tokens[0] === 0) return [];
      const length = i < height ? width : height;
      if (tokens.some(n => !Number.isSafeInteger(n) || n <= 0 || n > length)) {
        throw new Error('Invalid clue');
      }
      return tokens;
    });
    // Reserve a minimum slice (20/cell) for every later puzzle; spend the rest freely.
    let reserve = 0;
    for (let j = jobIndex + 1; j < jobs.length; j++) reserve += 20 * jobs[j].width * jobs[j].height;
    const maxWork = Math.min(200 * width * height, Math.max(20 * width * height, globalRemaining - reserve));
    const solved = solve(width, height, clues, maxWork);
    grid = solved.grid;
    globalRemaining -= solved.work;
  } catch {
    grid = new Int8Array(width * height);
  }
  const rows = Array.from({ length: height }, (_, y) => {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    return row;
  });
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'solution.txt'), rows.join('\n') + '\n');
}
