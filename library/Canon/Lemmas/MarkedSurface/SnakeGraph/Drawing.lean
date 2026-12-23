/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# The snake graph in the plane

The tiles of a snake graph are squares in the plane.  A tile has the relative orientation `1` or
`-1`; each tile is glued to the one before along the edge that they share, and has the opposite
relative orientation.  The place of the first square determines all the others, and the graph formed
by the sides of the squares is the snake graph.

## Main definitions

* `MarkedSurface.CrossingPath.IsDrawing`: squares glued in this way.

## Main results

* `MarkedSurface.CrossingPath.existsUnique_isDrawing`: there is one drawing for each first square.
* `MarkedSurface.CrossingPath.IsDrawing.exists_embedding`: it is the snake graph.
-/

open Complex Cluster.Snake

namespace MarkedSurface.CrossingPath

/-! ### The tiles in the grid -/

section Grid

variable (b : ℕ → Bool) (s : Bool)

/-- The orientation of a tile, for the orientation `s` of the first. -/
def facing : ℕ → Bool
  | 0 => s
  | j + 1 => !facing j

/-- The lower left corner of a tile: it lies to the right of the tile before or above it. -/
def corner : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | j + 1 => corner j + if facing s j = b j then (1, 0) else (0, 1)

/-- The corners of a tile of a given orientation, seen from the lower left one. -/
def offset : Bool → Fin 4 → ℤ × ℤ
  | true => ![(0, 1), (0, 0), (1, 0), (1, 1)]
  | false => ![(1, 0), (0, 0), (0, 1), (1, 1)]

/-- The corners of the tiles as points of the grid. -/
def gridPoint (j : ℕ) (k : Fin 4) : ℤ × ℤ :=
  corner b s j + offset (facing s j) k

/-- The shared edge of two consecutive tiles is at one place. -/
theorem gridPoint_shared (j : ℕ) :
    gridPoint b s j (outSide b j) = gridPoint b s (j + 1) (inSide b j) ∧
      gridPoint b s j (outSide b j + 1) = gridPoint b s (j + 1) (inSide b j + 1) := by
  cases h : b j <;> cases h' : facing s j <;>
    simp [gridPoint, corner, facing, offset, outSide, inSide, h, h', add_assoc]

/-- The sum of the coordinates of a corner. -/
theorem gridPoint_sum (j : ℕ) (k : Fin 4) :
    (gridPoint b s j k).1 + (gridPoint b s j k).2 = j + ![1, 0, 1, 2] k := by
  have h : (corner b s j).1 + (corner b s j).2 = j := by
    induction j with
    | zero => simp [corner]
    | succ j ih =>
      rw [corner]
      split <;> simp <;> omega
  have h' : ∀ t k, (offset t k).1 + (offset t k).2 = ![1, 0, 1, 2] k := by decide
  have := h' (facing s j) k
  simp only [gridPoint, Prod.fst_add, Prod.snd_add]
  omega

/-- The corners of a tile are different points. -/
theorem gridPoint_inj {j : ℕ} {k k' : Fin 4} :
    gridPoint b s j k = gridPoint b s j k' ↔ k = k' := by
  have h : ∀ t k k', offset t k = offset t k' ↔ k = k' := by decide
  rw [gridPoint, gridPoint, add_right_inj, h]

/-- An edge of a tile other than the shared one is no edge of the tile before. -/
theorem gridPoint_edge_ne {j : ℕ} {k k' : Fin 4} (h : k' ≠ inSide b j) :
    s(gridPoint b s j k, gridPoint b s j (k + 1)) ≠
      s(gridPoint b s (j + 1) k', gridPoint b s (j + 1) (k' + 1)) := by
  have key : ∀ (t u : Bool) (k k' : Fin 4), k' ≠ (bif u then 1 else 0) →
      s(offset t k, offset t (k + 1)) ≠
        s((if t = u then ((1, 0) : ℤ × ℤ) else (0, 1)) + offset (!t) k',
          (if t = u then ((1, 0) : ℤ × ℤ) else (0, 1)) + offset (!t) (k' + 1)) := by
    decide
  intro e
  refine key (facing s j) (b j) k k' h ?_
  simp only [gridPoint, corner, facing, add_assoc, Sym2.eq_iff, add_right_inj] at e ⊢
  exact e

end Grid

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The point of the grid at a vertex of the snake graph. -/
def vertexPoint (s : Bool) : c.SnakeVertex → ℤ × ℤ :=
  Quot.lift (fun p => gridPoint c.turn s p.1 p.2) fun p q ⟨e, h⟩ => by
    rw [(c.shared_eq e).1, (c.shared_eq e).2] at h
    have := gridPoint_shared c.turn s p.1
    rw [e] at this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, this]

/-- Corners of consecutive tiles at one point are one vertex. -/
theorem mk_eq_of_succ (s : Bool) {j : ℕ} (hj : j < d) (hj' : j + 1 < d) {k k' : Fin 4}
    (h : gridPoint c.turn s j k = gridPoint c.turn s (j + 1) k') :
    (Quot.mk _ (⟨j, hj⟩, k) : c.SnakeVertex) = Quot.mk _ (⟨j + 1, hj'⟩, k') := by
  obtain ⟨h1, h2⟩ := gridPoint_shared c.turn s j
  obtain ⟨ho, hi⟩ := c.shared_eq (p := ⟨j, hj⟩) (q := ⟨j + 1, hj'⟩) rfl
  have hs := gridPoint_sum c.turn s j k
  rw [h, gridPoint_sum] at hs
  have key : ∀ (t : Bool) (k k' : Fin 4), (1 : ℤ) + ![1, 0, 1, 2] k' = ![1, 0, 1, 2] k →
      k' = (bif t then 1 else 0) ∨ k' = (bif t then 1 else 0) + 1 ∨
        k = (bif t then 2 else 3) ∨ k = (bif t then 2 else 3) + 1 := by decide
  refine Quot.sound ⟨rfl, ?_⟩
  rw [ho, hi]
  rcases key (c.turn j) k k' (by push_cast at hs; linarith) with e | e | e | e
  · exact Or.inl ⟨(gridPoint_inj c.turn s).1 (h.trans (by rw [e]; exact h1.symm)), e⟩
  · exact Or.inr ⟨(gridPoint_inj c.turn s).1 (h.trans (by rw [e]; exact h2.symm)), e⟩
  · exact Or.inl ⟨e, (gridPoint_inj c.turn s).1 (h.symm.trans (by rw [e]; exact h1))⟩
  · exact Or.inr ⟨e, (gridPoint_inj c.turn s).1 (h.symm.trans (by rw [e]; exact h2))⟩

/-- The vertices of the snake graph are different points. -/
theorem vertexPoint_injective (s : Bool) : Function.Injective (c.vertexPoint s) := by
  have key : ∀ (i j : ℕ) (hi : i < d) (hj : j < d) (k k' : Fin 4), i ≤ j →
      gridPoint c.turn s i k = gridPoint c.turn s j k' →
      (Quot.mk _ (⟨i, hi⟩, k) : c.SnakeVertex) = Quot.mk _ (⟨j, hj⟩, k') := by
    intro i j hi hj k k' hij h
    have hs := gridPoint_sum c.turn s i k
    rw [h, gridPoint_sum] at hs
    have hk : ∀ k : Fin 4, (0 : ℤ) ≤ ![1, 0, 1, 2] k ∧ (![1, 0, 1, 2] k : ℤ) ≤ 2 := by decide
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hn : n ≤ 2 := by
      have := (hk k).2
      have := (hk k').1
      omega
    interval_cases n
    · rw [(gridPoint_inj c.turn s).1 h]
      rfl
    · exact c.mk_eq_of_succ s hi hj h
    · have hm : ∃ m, gridPoint c.turn s i k = gridPoint c.turn s (i + 1) m := by
        have hl : ∀ (t : Bool) (k k' : Fin 4), (2 : ℤ) + ![1, 0, 1, 2] k' = ![1, 0, 1, 2] k →
            k = (bif t then 2 else 3) ∨ k = (bif t then 2 else 3) + 1 := by decide
        rcases hl (c.turn i) k k' (by push_cast at hs; linarith) with e | e <;> rw [e]
        exacts [⟨_, (gridPoint_shared c.turn s i).1⟩, ⟨_, (gridPoint_shared c.turn s i).2⟩]
      obtain ⟨m, hm⟩ := hm
      exact (c.mk_eq_of_succ s hi (by omega) hm).trans
        (c.mk_eq_of_succ s (by omega) hj (hm.symm.trans h))
  intro v w
  induction v using Quot.ind with | _ p =>
  induction w using Quot.ind with | _ q =>
  intro h
  rcases le_total (p.1 : ℕ) q.1 with hpq | hpq
  · exact key _ _ p.1.2 q.1.2 _ _ hpq h
  · exact (key _ _ q.1.2 p.1.2 _ _ hpq h.symm).symm

/-- The edges of the snake graph are different sides. -/
theorem eq_of_gridPoint (s : Bool) {e e' : c.SnakeEdge}
    (h : s(gridPoint c.turn s e.1.1 e.1.2, gridPoint c.turn s e.1.1 (e.1.2 + 1)) =
      s(gridPoint c.turn s e'.1.1 e'.1.2, gridPoint c.turn s e'.1.1 (e'.1.2 + 1))) : e = e' := by
  wlog hle : (e.1.1 : ℕ) ≤ e'.1.1 generalizing e e'
  · exact (this h.symm (by omega)).symm
  obtain ⟨⟨⟨j, hj⟩, k⟩, he⟩ := e
  obtain ⟨⟨⟨j', hj'⟩, k'⟩, he'⟩ := e'
  simp only at h hle
  have hs : (j : ℤ) + j + ![1, 1, 3, 3] k = j' + j' + ![1, 1, 3, 3] k' := by
    have h1 := gridPoint_sum c.turn s j k
    have h2 := gridPoint_sum c.turn s j (k + 1)
    have h3 := gridPoint_sum c.turn s j' k'
    have h4 := gridPoint_sum c.turn s j' (k' + 1)
    have hk : ∀ k : Fin 4, (![1, 0, 1, 2] k : ℤ) + ![1, 0, 1, 2] (k + 1) = ![1, 1, 3, 3] k := by
      decide
    have := hk k
    have := hk k'
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h2 <;> omega
  have hk : ∀ k : Fin 4, (1 : ℤ) ≤ ![1, 1, 3, 3] k ∧ (![1, 1, 3, 3] k : ℤ) ≤ 3 := by decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hn : n ≤ 1 := by
    have := (hk k).2
    have := (hk k').1
    omega
  interval_cases n
  · have key : ∀ (t : Bool) (k k' : Fin 4),
        s(offset t k, offset t (k + 1)) = s(offset t k', offset t (k' + 1)) → k = k' := by decide
    obtain rfl := key (facing s j) k k' (by
      simp only [gridPoint, Sym2.eq_iff, add_right_inj, Nat.add_zero] at h ⊢
      exact h)
    rfl
  · refine absurd h (gridPoint_edge_ne c.turn s ?_)
    have := he' ⟨j, hj⟩ rfl
    rwa [(c.shared_eq (p := ⟨j, hj⟩) (q := ⟨j + 1, hj'⟩) rfl).2] at this

/-! ### Edges of the grid in the plane -/

/-- A point of the grid in the plane. -/
def plane (p : ℤ × ℤ) : ℂ :=
  p.1 + p.2 * I

/-- A point of an edge of the grid. -/
theorem coordinates_of_mem {p q : ℤ × ℤ} {z : ℂ} (hz : z ∈ segment ℝ (plane p) (plane q)) :
    (q = p + (1, 0) → z.im = p.2 ∧ p.1 ≤ z.re ∧ z.re ≤ p.1 + 1) ∧
      (q = p + (0, 1) → z.re = p.1 ∧ p.2 ≤ z.im ∧ z.im ≤ p.2 + 1) := by
  obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hz
  obtain rfl : α = 1 - β := by linarith
  constructor <;> rintro rfl <;> simp [plane] <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Two different edges of the grid meet only at a common end. -/
theorem exists_common_end {p q p' q' : ℤ × ℤ} (h : q = p + (1, 0) ∨ q = p + (0, 1))
    (h' : q' = p' + (1, 0) ∨ q' = p' + (0, 1)) {z : ℂ} (hz : z ∈ segment ℝ (plane p) (plane q))
    (hz' : z ∈ segment ℝ (plane p') (plane q')) (hne : s(p, q) ≠ s(p', q')) :
    ∃ r ∈ s(p, q), r ∈ s(p', q') ∧ plane r = z := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p1', p2'⟩ := p'
  have hc := coordinates_of_mem hz
  have hc' := coordinates_of_mem hz'
  have w : ∀ m n : ℤ, z.re = m → z.im = n → plane (m, n) = z := fun m n h1 h2 =>
    Complex.ext (by simp [plane, h1]) (by simp [plane, h2])
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨a1, a2, a3⟩ := hc.1 h
    obtain ⟨b1, b2, b3⟩ := hc'.1 h'
    subst h h'
    simp only at a1 a2 a3 b1 b2 b3
    obtain rfl : p2 = p2' := by exact_mod_cast a1.symm.trans b1
    have h1 : p1 ≤ p1' + 1 := by exact_mod_cast a2.trans b3
    have h2 : p1' ≤ p1 + 1 := by exact_mod_cast b2.trans a3
    have h3 : p1 ≠ p1' := by rintro rfl; exact hne rfl
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · obtain rfl : p1' = p1 + 1 := by omega
      exact ⟨(p1 + 1, p2), by simp, by simp, w _ _ (le_antisymm (by simpa using a3) b2) a1⟩
    · obtain rfl : p1 = p1' + 1 := by omega
      exact ⟨(p1' + 1, p2), by simp, by simp, w _ _ (le_antisymm (by simpa using b3) a2) a1⟩
  · obtain ⟨a1, a2, a3⟩ := hc.1 h
    obtain ⟨b1, b2, b3⟩ := hc'.2 h'
    subst h h'
    simp only at a1 a2 a3 b1 b2 b3
    rw [b1] at a2 a3
    rw [a1] at b2 b3
    norm_cast at a2 a3 b2 b3
    refine ⟨(p1', p2), ?_, ?_, w _ _ b1 a1⟩
    · rcases a2.eq_or_lt with e | e
      · simp [e]
      · obtain rfl : p1' = p1 + 1 := by omega
        simp
    · rcases b2.eq_or_lt with e | e
      · simp [e]
      · obtain rfl : p2 = p2' + 1 := by omega
        simp
  · obtain ⟨a1, a2, a3⟩ := hc.2 h
    obtain ⟨b1, b2, b3⟩ := hc'.1 h'
    subst h h'
    simp only at a1 a2 a3 b1 b2 b3
    rw [b1] at a2 a3
    rw [a1] at b2 b3
    norm_cast at a2 a3 b2 b3
    refine ⟨(p1, p2'), ?_, ?_, w _ _ a1 b1⟩
    · rcases a2.eq_or_lt with e | e
      · simp [e]
      · obtain rfl : p2' = p2 + 1 := by omega
        simp
    · rcases b2.eq_or_lt with e | e
      · simp [e]
      · obtain rfl : p1 = p1' + 1 := by omega
        simp
  · obtain ⟨a1, a2, a3⟩ := hc.2 h
    obtain ⟨b1, b2, b3⟩ := hc'.2 h'
    subst h h'
    simp only at a1 a2 a3 b1 b2 b3
    obtain rfl : p1 = p1' := by exact_mod_cast a1.symm.trans b1
    have h1 : p2 ≤ p2' + 1 := by exact_mod_cast a2.trans b3
    have h2 : p2' ≤ p2 + 1 := by exact_mod_cast b2.trans a3
    have h3 : p2 ≠ p2' := by rintro rfl; exact hne rfl
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · obtain rfl : p2' = p2 + 1 := by omega
      exact ⟨(p1, p2 + 1), by simp, by simp, w _ _ a1 (le_antisymm (by simpa using a3) b2)⟩
    · obtain rfl : p2 = p2' + 1 := by omega
      exact ⟨(p1, p2' + 1), by simp, by simp, w _ _ a1 (le_antisymm (by simpa using b3) a2)⟩

/-! ### Drawings -/

/-- The corners `0, …, 3` of a tile in the plane: those of a unit square, in counterclockwise order
if the relative orientation `r` of the tile is `1` and in clockwise order if it is `-1`. -/
def IsTileSquare (r : ℤˣ) (p : Fin 4 → ℂ) : Prop :=
  ‖p 1 - p 0‖ = 1 ∧ ∀ i, p (i + 2) - p (i + 1) = ((r : ℤ) : ℂ) * I * (p (i + 1) - p i)

/-- The tiles of a path of triangles, with the relative orientations `r`, are glued as in the source
to the squares `t` in the plane: the next tile has the opposite relative orientation, and the edge
that the two tiles share is a side of both squares. -/
structure IsDrawing (r : Fin d → ℤˣ) (t : Fin d → Fin 4 → ℂ) : Prop where
  /-- Every tile is a unit square of its relative orientation. -/
  isTileSquare : ∀ j, IsTileSquare (r j) (t j)
  /-- Consecutive tiles have opposite relative orientations. -/
  orientation : ∀ j j' : Fin d, (j : ℕ) + 1 = j' → r j' = -r j
  /-- Consecutive tiles have a side in common. -/
  shared : ∀ j j' : Fin d, (j : ℕ) + 1 = j' →
    t j (c.sharedOut j j') = t j' (c.sharedIn j j') ∧
      t j (c.sharedOut j j' + 1) = t j' (c.sharedIn j j' + 1)

/-- A square of given orientation is determined by one of its sides. -/
theorem IsTileSquare.ext {r : ℤˣ} {p p' : Fin 4 → ℂ} (h : IsTileSquare r p)
    (h' : IsTileSquare r p') {i : Fin 4} (h1 : p i = p' i) (h2 : p (i + 1) = p' (i + 1)) :
    p = p' := by
  have h3 : p (i + 2) = p' (i + 2) := by
    have e := h.2 i
    have e' := h'.2 i
    rw [h1, h2, ← e'] at e
    exact sub_left_inj.1 e
  have h4 : p (i + 3) = p' (i + 3) := by
    have e := h.2 (i + 1)
    have e' := h'.2 (i + 1)
    rw [show i + 1 + 2 = i + 3 by omega, show i + 1 + 1 = i + 2 by omega] at e e'
    rw [h2, h3, ← e'] at e
    exact sub_left_inj.1 e
  funext k
  obtain rfl | rfl | rfl | rfl : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by omega
  exacts [h1, h2, h3, h4]

/-- The sign of an orientation. -/
def sign (s : Bool) : ℤˣ :=
  bif s then 1 else -1

/-- The tiles in the grid are squares, wherever the grid is placed. -/
theorem isTileSquare_gridPoint (b : ℕ → Bool) (s : Bool) {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) (j : ℕ) :
    IsTileSquare (sign (facing s j)) fun k => z + a * plane (gridPoint b s j k) := by
  have hp : ∀ k, plane (gridPoint b s j k) = plane (corner b s j) + plane (offset (facing s j) k) :=
    fun k => by simp [plane, gridPoint]; ring
  simp only [IsTileSquare, hp]
  cases facing s j
  · refine ⟨by simp [plane, offset, ← mul_sub, ha], fun i => ?_⟩
    fin_cases i <;> simp [plane, offset, sign] <;> ring_nf <;> simp
  · refine ⟨by simp [plane, offset, ← mul_sub, ha], fun i => ?_⟩
    fin_cases i <;> simp [plane, offset, sign] <;> ring_nf <;> simp

/-- The tiles in the grid are a drawing, wherever the grid is placed. -/
theorem isDrawing_gridPoint (s : Bool) {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    c.IsDrawing (fun j => sign (facing s j)) fun j k => z + a * plane (gridPoint c.turn s j k) where
  isTileSquare j := isTileSquare_gridPoint c.turn s ha z j
  orientation j j' h := by
    simp only [← h, facing]
    cases facing s j <;> simp [sign]
  shared j j' h := by
    simp only [(c.shared_eq h).1, (c.shared_eq h).2, ← h, (gridPoint_shared c.turn s j).1,
      (gridPoint_shared c.turn s j).2, and_self]

variable {c}

/-- A drawing is determined by its first square. -/
theorem IsDrawing.ext {r r' : Fin d → ℤˣ} {t t' : Fin d → Fin 4 → ℂ} (h : c.IsDrawing r t)
    (h' : c.IsDrawing r' t') (hd : 0 < d) (hr : r ⟨0, hd⟩ = r' ⟨0, hd⟩)
    (ht : t ⟨0, hd⟩ = t' ⟨0, hd⟩) : r = r' ∧ t = t' := by
  have key : ∀ (j : ℕ) (hj : j < d), r ⟨j, hj⟩ = r' ⟨j, hj⟩ ∧ t ⟨j, hj⟩ = t' ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hr, ht⟩
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have e : r ⟨j + 1, hj⟩ = r' ⟨j + 1, hj⟩ := by
        rw [h.orientation ⟨j, by omega⟩ _ rfl, h'.orientation ⟨j, by omega⟩ _ rfl, i1]
      have s := h.shared ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
      have s' := h'.shared ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
      rw [i2] at s
      exact ⟨e, (h.isTileSquare _).ext (e ▸ h'.isTileSquare _) (s.1.symm.trans s'.1)
        (s.2.symm.trans s'.2)⟩
  exact ⟨funext fun j => (key j j.2).1, funext fun j => (key j j.2).2⟩

/-- Every square is the first of the grid, suitably placed. -/
theorem IsTileSquare.exists_eq {r : ℤˣ} {p : Fin 4 → ℂ} (h : IsTileSquare r p) (b : ℕ → Bool) :
    ∃ (s : Bool) (a z : ℂ), ‖a‖ = 1 ∧ sign s = r ∧
      (fun k => z + a * plane (gridPoint b s 0 k)) = p := by
  have hn : ‖p 2 - p 1‖ = 1 := by
    have := h.2 0
    rw [zero_add, zero_add] at this
    rw [this]
    rcases Int.units_eq_one_or r with rfl | rfl <;> simp [h.1]
  rcases Int.units_eq_one_or r with rfl | rfl
  · refine ⟨true, p 2 - p 1, p 1, hn, rfl, ?_⟩
    refine (isTileSquare_gridPoint b true hn (p 1) 0).ext (i := 1) h ?_ ?_ <;>
      simp [gridPoint, corner, facing, offset, plane]
  · have ha : ‖-I * (p 2 - p 1)‖ = 1 := by simp [hn]
    refine ⟨false, -I * (p 2 - p 1), p 1, ha, rfl, ?_⟩
    refine (isTileSquare_gridPoint b false ha (p 1) 0).ext (i := 1) h ?_ ?_ <;>
      simp [gridPoint, corner, facing, offset, plane]
    linear_combination (p 1 - p 2) * I_mul_I

variable (c) in
/-- **The snake graph has one drawing for each place of the first square.** -/
theorem existsUnique_isDrawing (hd : 0 < d) {r₀ : ℤˣ} {p₀ : Fin 4 → ℂ} (h₀ : IsTileSquare r₀ p₀) :
    ∃! x : (Fin d → ℤˣ) × (Fin d → Fin 4 → ℂ),
      c.IsDrawing x.1 x.2 ∧ x.1 ⟨0, hd⟩ = r₀ ∧ x.2 ⟨0, hd⟩ = p₀ := by
  obtain ⟨s, a, z, ha, hs, hp⟩ := h₀.exists_eq c.turn
  refine ⟨(_, _), ⟨c.isDrawing_gridPoint s ha z, hs, hp⟩, ?_⟩
  rintro ⟨r, t⟩ ⟨h, hr, ht⟩
  obtain ⟨h1, h2⟩ := h.ext (c.isDrawing_gridPoint s ha z) hd (hr.trans hs.symm) (ht.trans hp.symm)
  exact Prod.ext h1 h2

/-- A side of a tile in the grid goes to the right or upwards, from one of its ends. -/
theorem exists_step (b : ℕ → Bool) (s : Bool) (j : ℕ) (k : Fin 4) :
    ∃ p q, s(gridPoint b s j k, gridPoint b s j (k + 1)) = s(p, q) ∧
      (q = p + (1, 0) ∨ q = p + (0, 1)) := by
  have key : ∀ (t : Bool) (k : Fin 4),
      (offset t (k + 1) = offset t k + (1, 0) ∨ offset t (k + 1) = offset t k + (0, 1)) ∨
        (offset t k = offset t (k + 1) + (1, 0) ∨ offset t k = offset t (k + 1) + (0, 1)) := by
    decide
  rcases key (facing s j) k with h | h
  · refine ⟨_, _, rfl, ?_⟩
    simpa only [gridPoint, add_assoc, add_right_inj] using h
  · refine ⟨_, _, Sym2.eq_swap, ?_⟩
    simpa only [gridPoint, add_assoc, add_right_inj] using h

/-- A point of the segment between two points of a placed grid. -/
theorem exists_mem_segment {z a x y w : ℂ} (h : w ∈ segment ℝ (z + a * x) (z + a * y)) :
    ∃ u ∈ segment ℝ x y, z + a * u = w := by
  obtain ⟨α, β, hα, hβ, hs, rfl⟩ := h
  refine ⟨_, ⟨α, β, hα, hβ, hs, rfl⟩, ?_⟩
  have : (α : ℂ) + β = 1 := by exact_mod_cast hs
  simp only [Complex.real_smul]
  linear_combination -z * this

/-- **The sides of the squares are the snake graph.**  In a drawing the corners that are one vertex
of the snake graph are one point, and different vertices are different points; every side of a
square is the edge of the snake graph which it stands for; and two different edges meet only at an
end that both have. -/
theorem IsDrawing.exists_embedding {r : Fin d → ℤˣ} {t : Fin d → Fin 4 → ℂ} (h : c.IsDrawing r t) :
    ∃ v : c.SnakeVertex → ℂ, Function.Injective v ∧ (∀ j k, v (Quot.mk _ (j, k)) = t j k) ∧
      (∀ j k, ∃ e : c.SnakeEdge, c.IsTileEdge j k e ∧
        segment ℝ (t j k) (t j (k + 1)) = segment ℝ (t e.1.1 e.1.2) (t e.1.1 (e.1.2 + 1))) ∧
      ∀ e e' : c.SnakeEdge, e ≠ e' → ∀ z ∈ segment ℝ (t e.1.1 e.1.2) (t e.1.1 (e.1.2 + 1)),
        z ∈ segment ℝ (t e'.1.1 e'.1.2) (t e'.1.1 (e'.1.2 + 1)) →
          ∃ w ∈ c.edgeEnds e, w ∈ c.edgeEnds e' ∧ v w = z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨Quot.lift (fun p => p.1.elim0) fun p => p.1.elim0,
      fun w => Quot.inductionOn w fun p => p.1.elim0, fun j => j.elim0, fun j => j.elim0,
      fun e => e.1.1.elim0⟩
  obtain ⟨s, a, z, ha, hs, hp⟩ := (h.isTileSquare ⟨0, hd⟩).exists_eq c.turn
  obtain ⟨-, rfl⟩ := h.ext (c.isDrawing_gridPoint s ha z) hd hs.symm hp.symm
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (ha ▸ one_ne_zero)
  have hinj : ∀ {x y : ℂ}, z + a * x = z + a * y → x = y := fun h =>
    mul_left_cancel₀ ha0 (add_left_cancel h)
  have hpl : Function.Injective plane := fun p q h => by
    have h1 := congrArg re h
    have h2 := congrArg im h
    simp only [plane, add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at h1 h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨fun w => z + a * plane (c.vertexPoint s w),
    fun w w' h => c.vertexPoint_injective s (hpl (hinj h)), fun j k => rfl, fun j k => ?_,
    fun e e' hne w hw hw' => ?_⟩
  · by_cases hk : ∀ i : Fin d, (i : ℕ) + 1 = j → k ≠ c.sharedIn i j
    · exact ⟨⟨(j, k), hk⟩, Or.inl rfl, rfl⟩
    · push Not at hk
      obtain ⟨i, hi, rfl⟩ := hk
      have hsh := (c.isDrawing_gridPoint s ha z).shared i j hi
      have ho : ∀ t t' : Bool, (bif t then 2 else 3 : Fin 4) ≠ bif t' then 1 else 0 := by decide
      refine ⟨⟨(i, c.sharedOut i j), fun l hl => ?_⟩, Or.inr ⟨hi, rfl, rfl⟩,
        congrArg₂ (segment ℝ) hsh.1.symm hsh.2.symm⟩
      rw [(c.shared_eq hi).1, (c.shared_eq hl).2]
      exact ho _ _
  · obtain ⟨u, hu, rfl⟩ := exists_mem_segment hw
    obtain ⟨u', hu', hz⟩ := exists_mem_segment hw'
    obtain rfl := hinj hz
    obtain ⟨p, q, h1, h2⟩ := exists_step c.turn s e.1.1 e.1.2
    obtain ⟨p', q', h1', h2'⟩ := exists_step c.turn s e'.1.1 e'.1.2
    have hseg : ∀ {x y x' y' : ℤ × ℤ}, s(x, y) = s(x', y') →
        segment ℝ (plane x) (plane y) = segment ℝ (plane x') (plane y') := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm _ _ _]
    obtain ⟨x, hx, hx', rfl⟩ := exists_common_end h2 h2' (hseg h1 ▸ hu) (hseg h1' ▸ hu')
      (h1 ▸ h1' ▸ fun h => hne (c.eq_of_gridPoint s h))
    rw [← h1] at hx
    rw [← h1'] at hx'
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 (show x ∈ (c.edgeEnds e).map (c.vertexPoint s) from hx)
    obtain ⟨v', hv', hvv⟩ := Sym2.mem_map.1
      (show c.vertexPoint s v ∈ (c.edgeEnds e').map (c.vertexPoint s) from hx')
    obtain rfl := c.vertexPoint_injective s hvv
    exact ⟨v', hv, hv', rfl⟩

end MarkedSurface.CrossingPath
