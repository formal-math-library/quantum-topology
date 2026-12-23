/-
Blocks of pieces: the universe of orbit counting.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Basic
import Canon.Lemmas.NormalSurfaces.OrbitCount.Cells
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# The pairings of a gluing with coordinates

The pieces of one type in one tetrahedron get consecutive numbers.  At each corner of a glued
face the numbers of the arcs are affine in the numbers of the pieces with slope `±1`, so the
pieces of two types share arcs along one pairing of intervals.

## Main definitions

* `OrbitCount.blockStart`, `OrbitCount.position`, `OrbitCount.total`: the numbering.
* `OrbitCount.ArcRun`, `OrbitCount.arcRun`: the arcs of one type at a corner.
* `OrbitCount.pairRuns`, `OrbitCount.systemPairings`: the pairings.
* `OrbitCount.blockWeights`: a weight that is constant on each block, given by its jumps.
-/

namespace NormalSurfaces.OrbitCount

variable {n : ℕ}

/-- The blocks in their order: by tetrahedra, then by types. -/
def blocks (n : ℕ) : List (Fin n × Fin 10) :=
  (List.finRange n).flatMap fun t => (List.finRange 10).map fun k => (t, k)

/-- The place of a block in that order. -/
def blockIndex (q : Fin n × Fin 10) : ℕ := 10 * q.1.val + q.2.val

/-- The first number of a block. -/
def blockStart (x : Fin n × Fin 10 → ℕ) (q : Fin n × Fin 10) : ℕ :=
  (((blocks n).take (blockIndex q)).map x).sum

/-- The number of all pieces. -/
def total (x : Fin n × Fin 10 → ℕ) : ℕ := ((blocks n).map x).sum

/-- The number of a piece. -/
def position (x : Fin n × Fin 10 → ℕ) (p : Piece n) : ℕ := blockStart x (p.1, p.2.1) + p.2.2

/-- The arcs numbered `base`, …, `base + size - 1` at a corner: those of the pieces numbered from
`start`, in this or, with `rev`, the opposite order. -/
structure ArcRun where
  /-- The number of the first piece. -/
  start : ℕ
  /-- The number of the first arc. -/
  base : ℕ
  /-- The number of pieces. -/
  size : ℕ
  /-- Whether the order is reversed. -/
  rev : Bool

/-- The piece with the arc numbered `i` in a run. -/
def ArcRun.point (r : ArcRun) (i : ℕ) : ℕ :=
  if r.rev then r.start + (r.base + r.size - 1 - i) else r.start + (i - r.base)

/-- The arc numbered `i` belongs to the run. -/
def ArcRun.Has (r : ArcRun) (i : ℕ) : Prop := r.base ≤ i ∧ i < r.base + r.size

/-- The run of the arcs at the corner `b` of the pieces of the type `k` in the tetrahedron `t`. -/
def arcRun (x : Fin n × Fin 10 → ℕ) (t : Fin n) (k : Fin 10) (b : Fin 4) : ArcRun where
  start := blockStart x (t, k)
  base := if k.val = b.val then 0 else x (t, b.castLE (by norm_num))
  size := x (t, k)
  rev := !decide (k.val = b.val) && decide (k.val < 7) &&
    !decide (b.val = 0 ∨ b.val = k.val - 3)

/-- The first common arc number of two runs. -/
def ArcRun.meetLow (r s : ArcRun) : ℕ := max r.base s.base

/-- The number after the last common arc number of two runs. -/
def ArcRun.meetHigh (r s : ArcRun) : ℕ := min (r.base + r.size) (s.base + s.size)

/-- The pairing of the pieces with equal arc numbers in two runs, with the parity `odd`. -/
def pairRuns (r s : ArcRun) (odd : Bool) : Pairing where
  low := if r.rev then r.start + (r.base + r.size - r.meetHigh s)
    else r.start + (r.meetLow s - r.base)
  high := if s.rev then s.start + (s.base + s.size - r.meetHigh s)
    else s.start + (r.meetLow s - s.base)
  width := r.meetHigh s - r.meetLow s
  rev := Bool.xor r.rev s.rev
  odd := odd

/-- The pairings at one corner of one glued face. -/
def cornerPairings (x : Fin n × Fin 10 → ℕ) (t : Fin n) (a : Fin 4) (u : Fin n) (a' : Fin 4)
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4) : List Pairing :=
  ((List.finRange 10).filter fun k => decide (NormalSurface.arcNumber k a b = 1)).flatMap fun k =>
    ((List.finRange 10).filter fun l =>
      decide (NormalSurface.arcNumber l a' (σ b) = 1)).map fun l =>
        pairRuns (arcRun x t k b) (arcRun x u l (σ b)) (flips σ k l b)

/-- The pairings of one face. -/
def facePairings (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ) (t : Fin n) (a : Fin 4) :
    List Pairing :=
  match G.pairing (t, a) with
  | none => []
  | some (f, σ) => (List.finRange 4).flatMap fun b => cornerPairings x t a f.1 f.2 σ b

/-- The pairings of a gluing with coordinates. -/
def systemPairings (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ) : List Pairing :=
  (List.finRange n).flatMap fun t => (List.finRange 4).flatMap fun a => facePairings G x t a

/-- The jumps of the weight with the value `w q` on the block `q`. -/
def blockWeights {M : Type*} [AddCommGroup M] (x : Fin n × Fin 10 → ℕ)
    (w : Fin n × Fin 10 → M) : List (ℕ × M) :=
  (blocks n).flatMap fun q => [(blockStart x q, w q), (blockStart x q + x q, -w q)]

/-- The place of a block determines it. -/
theorem getElem_blocks (q : Fin n × Fin 10) :
    (blocks n)[blockIndex q]? = some q := by
  have key : ∀ (L : List (Fin n)) (i : ℕ) (k : Fin 10), i < L.length →
      (L.flatMap fun t => (List.finRange 10).map fun k => (t, k))[10 * i + k.val]? =
        L[i]?.map fun t => (t, k) := by
    intro L
    induction L with
    | nil => intro i k h; simp at h
    | cons t L ih =>
      intro i k h
      rcases i with _ | i
      · simp [List.getElem?_append_left]
      · rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange]
        rw [show 10 * (i + 1) + k.val - 10 = 10 * i + k.val by omega,
          ih i k (by simpa using h)]
        simp
  simpa [blocks, blockIndex] using key (List.finRange n) q.1.val q.2 (by simp)

/-- The number of blocks. -/
theorem length_blocks (n : ℕ) : (blocks n).length = 10 * n := by
  simp [blocks, List.length_flatMap, mul_comm]

/-- The block after a block starts where it ends. -/
theorem sum_take_blockIndex_succ (x : Fin n × Fin 10 → ℕ) (q : Fin n × Fin 10) :
    (((blocks n).take (blockIndex q + 1)).map x).sum = blockStart x q + x q := by
  rw [List.take_add_one, getElem_blocks]
  simp [blockStart]

/-- Longer initial segments have larger sums. -/
theorem sum_take_mono (x : Fin n × Fin 10 → ℕ) {i j : ℕ} (h : i ≤ j) :
    (((blocks n).take i).map x).sum ≤ (((blocks n).take j).map x).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [List.take_add]

/-- A block ends within the universe. -/
theorem blockStart_add_le_total (x : Fin n × Fin 10 → ℕ) (q : Fin n × Fin 10) :
    blockStart x q + x q ≤ total x := by
  have h : blockIndex q < (blocks n).length := by
    rw [length_blocks, blockIndex]
    have := q.1.isLt
    have := q.2.isLt
    omega
  have := sum_take_mono x (i := blockIndex q + 1) (j := (blocks n).length) (by omega)
  rwa [sum_take_blockIndex_succ, List.take_length] at this

/-- Blocks do not overlap: two blocks with a common number are equal. -/
theorem block_eq_of_mem (x : Fin n × Fin 10 → ℕ) {q r : Fin n × Fin 10} {y : ℕ}
    (hq : blockStart x q ≤ y ∧ y < blockStart x q + x q)
    (hr : blockStart x r ≤ y ∧ y < blockStart x r + x r) : q = r := by
  rcases lt_trichotomy (blockIndex q) (blockIndex r) with h | h | h
  · have := sum_take_mono x (i := blockIndex q + 1) (j := blockIndex r) (by omega)
    rw [sum_take_blockIndex_succ] at this
    change blockStart x q + x q ≤ blockStart x r at this
    omega
  · exact Option.some.inj <| (getElem_blocks q).symm.trans (h ▸ getElem_blocks r)
  · have := sum_take_mono x (i := blockIndex r + 1) (j := blockIndex q) (by omega)
    rw [sum_take_blockIndex_succ] at this
    change blockStart x r + x r ≤ blockStart x q at this
    omega

/-- Every number of the universe lies in a block. -/
theorem exists_block (x : Fin n × Fin 10 → ℕ) {y : ℕ} (hy : y < total x) :
    ∃ q, blockStart x q ≤ y ∧ y < blockStart x q + x q := by
  classical
  have hex : ∃ i, y < (((blocks n).take i).map x).sum :=
    ⟨(blocks n).length, by rwa [List.take_length]⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_add_one.2 <| by
    rw [Nat.find_pos]
    simp
  have hlt : i < (blocks n).length := by
    by_contra hge
    have h := Nat.find_min' hex (m := (blocks n).length) (by rwa [List.take_length])
    omega
  have hlow := Nat.find_min hex (m := i) (by omega)
  have hhigh := Nat.find_spec hex
  rw [hi, List.take_add_one, List.getElem?_eq_getElem hlt] at hhigh
  rw [length_blocks] at hlt
  obtain ⟨q, hq⟩ : ∃ q : Fin n × Fin 10, blockIndex q = i :=
    ⟨(⟨i / 10, by omega⟩, ⟨i % 10, by omega⟩), by simp [blockIndex]; omega⟩
  subst hq
  have he := getElem_blocks q
  rw [List.getElem?_eq_getElem (by simpa [length_blocks] using hlt), Option.some.injEq] at he
  rw [he] at hhigh
  refine ⟨q, Nat.le_of_not_lt hlow, ?_⟩
  simpa [blockStart] using hhigh

/-- Distinct pieces have distinct numbers. -/
theorem position_injOn (x : Fin n × Fin 10 → ℕ) :
    Set.InjOn (position x) (allPieces x : Set (Piece n)) := by
  rintro ⟨t, k, j⟩ hp ⟨t', k', j'⟩ hq e
  simp [allPieces] at hp hq
  have hb := block_eq_of_mem x (q := (t, k)) (r := (t', k')) (y := position x (t, k, j))
    ⟨Nat.le_add_right _ _, by simp [position]; omega⟩
    ⟨e.symm ▸ Nat.le_add_right _ _, by simp [position] at e ⊢; omega⟩
  simp only [Prod.mk.injEq] at hb ⊢
  obtain ⟨rfl, rfl⟩ := hb
  simp [position] at e
  exact ⟨rfl, rfl, e⟩

/-- The numbers of the pieces are those of the universe. -/
theorem image_position (x : Fin n × Fin 10 → ℕ) :
    (allPieces x).image (position x) = Finset.range (total x) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨t, k, j⟩, hp, rfl⟩
    simp [allPieces] at hp
    have := blockStart_add_le_total x (t, k)
    simp [position]
    omega
  · intro hy
    obtain ⟨q, h₁, h₂⟩ := exists_block x hy
    exact ⟨(q.1, q.2, y - blockStart x q), by simp [allPieces]; omega,
      by simp [position]; omega⟩

/-- The edges of the pairing of two runs join the pieces with a common arc number. -/
theorem edge_pairRuns (r s : ArcRun) (odd : Bool) (u v : ℕ × Bool) :
    (pairRuns r s odd).Edge u v ↔
      ∃ i, r.Has i ∧ s.Has i ∧ u.1 = r.point i ∧ v.1 = s.point i ∧
        v.2 = Bool.xor u.2 odd := by
  obtain ⟨rs, rb, rw', rr⟩ := r
  obtain ⟨ss, sb, sw, sr⟩ := s
  simp only [Pairing.Edge, Pairing.image, pairRuns, ArcRun.Has, ArcRun.point, ArcRun.meetLow,
    ArcRun.meetHigh]
  generalize hlo : max rb sb = lo
  generalize hhi : min (rb + rw') (sb + sw) = hi
  constructor
  · rintro ⟨z, hz, h1, h2, h3⟩
    refine ⟨if rr then hi - 1 - z else lo + z, ?_, ?_, ?_, ?_, h3⟩ <;>
      cases rr <;> cases sr <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · rintro ⟨i, ⟨hr1, hr2⟩, ⟨hs1, hs2⟩, h1, h2, h3⟩
    refine ⟨if rr then hi - 1 - i else i - lo, ?_, ?_, ?_, h3⟩ <;>
      cases rr <;> cases sr <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- The pieces with the arc numbered `i` in the run of a type at a corner. -/
theorem exists_isPieceArc_iff (x : Fin n × Fin 10 → ℕ) {t : Fin n} {k : Fin 10} {a b : Fin 4}
    (hk : NormalSurface.arcNumber k a b = 1) (y i : ℕ) :
    (∃ j, NormalSurface.IsPieceArc x (t, k, j) a b i ∧ y = position x (t, k, j)) ↔
      (arcRun x t k b).Has i ∧ y = (arcRun x t k b).point i := by
  have hlayer : ∀ j, NormalSurface.pieceLayer x t k j b =
      if (arcRun x t k b).rev then (arcRun x t k b).base + (x (t, k) - 1 - j)
      else (arcRun x t k b).base + j := by
    intro j
    simp only [arcRun, NormalSurface.pieceLayer]
    by_cases h1 : k.val = b.val
    · simp [h1]
    · by_cases h2 : k.val < 7 <;> by_cases h3 : b.val = 0 ∨ b.val = k.val - 3 <;>
        simp [h1, h2]
  have hsize : (arcRun x t k b).size = x (t, k) := rfl
  have hstart : (arcRun x t k b).start = blockStart x (t, k) := rfl
  simp only [NormalSurface.IsPieceArc, hk, true_and, hlayer, ArcRun.Has, ArcRun.point, position,
    hsize, hstart]
  generalize (arcRun x t k b).rev = r
  generalize (arcRun x t k b).base = c
  generalize x (t, k) = m
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor
  · rintro ⟨j, ⟨hj, rfl⟩, rfl⟩; omega
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨i - c, by omega⟩
  · rintro ⟨j, ⟨hj, rfl⟩, rfl⟩; omega
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨m - 1 - (i - c), by omega⟩

/-- **The edges of the system are the shared arcs.** -/
theorem exists_edge_systemPairings_iff (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ)
    (u v : ℕ × Bool) :
    (∃ p ∈ systemPairings G x, p.Edge u v) ↔
      ∃ (p q : Piece n) (a b : Fin 4) (i : ℕ) (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)),
        G.pairing (p.1, a) = some (f, σ) ∧ SharesArc G x p q a b i ∧
          u.1 = position x p ∧ v.1 = position x q ∧
            v.2 = Bool.xor u.2 (flips σ p.2.1 q.2.1 b) := by
  constructor
  · rintro ⟨P, hP, hE⟩
    simp only [systemPairings, List.mem_flatMap, List.mem_finRange, true_and] at hP
    obtain ⟨t, a, hP⟩ := hP
    unfold facePairings at hP
    rcases hf : G.pairing (t, a) with _ | ⟨f, σ⟩
    · simp [hf] at hP
    simp only [hf, cornerPairings, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
      decide_eq_true_eq, List.mem_map] at hP
    obtain ⟨b, k, hk, l, hl, rfl⟩ := hP
    obtain ⟨i, hr, hs, hu, hv, hpar⟩ := (edge_pairRuns _ _ _ u v).1 hE
    obtain ⟨j, hj, hju⟩ := (exists_isPieceArc_iff x hk _ _).2 ⟨hr, hu⟩
    obtain ⟨j', hj', hjv⟩ := (exists_isPieceArc_iff x hl _ _).2 ⟨hs, hv⟩
    exact ⟨(t, k, j), (f.1, l, j'), a, b, i, f, σ, hf,
      ⟨f, σ, hf, by rintro rfl; simp [NormalSurface.arcNumber] at hk, hj, rfl, hj'⟩,
      hju, hjv, hpar⟩
  · rintro ⟨⟨t, k, j⟩, ⟨t', l, j'⟩, a, b, i, f, σ, hf, ⟨f', σ', hf', -, hp, ht, hq⟩,
      hu, hv, hpar⟩
    obtain ⟨rfl, rfl⟩ : f' = f ∧ σ' = σ := by
      simpa using hf'.symm.trans hf
    obtain rfl : t' = f'.1 := ht
    obtain ⟨hr, hu'⟩ := (exists_isPieceArc_iff x hp.2.1 u.1 i).1 ⟨j, hp, hu⟩
    obtain ⟨hs, hv'⟩ := (exists_isPieceArc_iff x hq.2.1 v.1 i).1 ⟨j', hq, hv⟩
    refine ⟨_, ?_, (edge_pairRuns _ _ (flips σ' k l b) u v).2 ⟨i, hr, hs, hu', hv', hpar⟩⟩
    simp only [systemPairings, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨t, a, ?_⟩
    simp only [facePairings, hf, cornerPairings, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_filter, decide_eq_true_eq, List.mem_map]
    exact ⟨b, k, hp.2.1, l, hq.2.1, rfl⟩

/-- The value of the weights at the number of a piece. -/
theorem valueAt_blockWeights {M : Type*} [AddCommGroup M] (x : Fin n × Fin 10 → ℕ)
    (w : Fin n × Fin 10 → M) {p : Piece n} (hp : p ∈ allPieces x) :
    valueAt (blockWeights x w) (position x p) = w (p.1, p.2.1) := by
  obtain ⟨t, k, j⟩ := p
  simp [allPieces] at hp
  have hnd : (blocks n).Nodup := by
    refine List.nodup_iff_injective_get.2 fun i i' h => Fin.ext ?_
    have key : ∀ i : Fin (blocks n).length, blockIndex ((blocks n).get i) = i.val := fun i => by
      have hlt : i.val < 10 * n := length_blocks n ▸ i.isLt
      have e := getElem_blocks (n := n) (⟨i / 10, by omega⟩, ⟨i % 10, by omega⟩)
      simp only [blockIndex, Nat.div_add_mod] at e
      rw [List.getElem?_eq_getElem i.isLt, Option.some.injEq] at e
      simp [blockIndex, e, Nat.div_add_mod]
    rw [← key i, ← key i', h]
  set y := position x (t, k, j)
  have hsum : ∀ L : List (Fin n × Fin 10), valueAt
      (L.flatMap fun q => [(blockStart x q, w q), (blockStart x q + x q, -w q)]) y =
        ((L.filter fun q => decide (blockStart x q ≤ y) &&
          decide (y < blockStart x q + x q)).map w).sum := by
    intro L
    induction L with
    | nil => simp [valueAt]
    | cons q L ih =>
      simp only [valueAt, List.flatMap_cons, List.cons_append, List.nil_append,
        List.filter_cons] at ih ⊢
      by_cases h1 : blockStart x q ≤ y <;> by_cases h2 : blockStart x q + x q ≤ y
      · simp [h1, h2, not_lt.2 h2, ih]
      · simp [h1, h2, not_le.1 h2, ih]
      · omega
      · simp [h1, h2, ih]
  rw [blockWeights, hsum]
  have hone : ((blocks n).filter fun q => decide (blockStart x q ≤ y) &&
      decide (y < blockStart x q + x q)) = [(t, k)] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (hnd.filter _) (by simp)).2
      fun q => ?_)
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton]
    have hme : blockStart x (t, k) ≤ y ∧ y < blockStart x (t, k) + x (t, k) := by
      simp [y, position]; omega
    refine ⟨fun h => block_eq_of_mem x h.2 hme, ?_⟩
    rintro rfl
    refine ⟨?_, hme⟩
    exact List.mem_of_getElem? (getElem_blocks (t, k))
  simp [hone]

end NormalSurfaces.OrbitCount
