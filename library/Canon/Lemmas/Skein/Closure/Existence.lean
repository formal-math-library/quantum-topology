/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Cut
import Canon.Lemmas.Skein.Closure.EarBand
import Canon.Lemmas.Skein.Closure.EarList
import Canon.Lemmas.Skein.Closure.Maps
import Canon.Lemmas.Skein.Cut.SeamCrossings
import Canon.Lemmas.Skein.SummandParam
import Canon.Lemmas.Skein.EndCount
import Canon.Lemmas.Surface.IdealRealization.Separated

/-!
# Closing up a tangle in the fans of a closure

Let `P` be a closure pattern (`Surface.ClosurePattern`) of a labelling `side₀` of the sides of
a family of ideal triangles, and let `(c, a)` be a parametrised tangle of the glued space `S`
of `side₀` whose ends are numbered by the ears of `P`: the `i`-th highest end on the boundary
side `b` is the *strand* `(b, i)`.  The tangle is closed up in the fans.  In the triangle
`(b, j)` of the fan of `b` the strands `(b, i)`, `j ≤ i`, run on straight chords, at pairwise
different heights: the strand `(b, j)` from its point on the base to the middle of the final
side, rising to a height common to all ears, and the later strands from the base to the middle
of the spine, at the heights of their ends.  The tangle of `S` and the bands of the triangles of
the fans form a tangle of the cut closure all of whose ends are matched in pairs, so they are
glued to a tangle `U` of the closure, and a map which sends the class of a tangle transverse to
the sides of the fans to the sum of the classes of its lifts sends the class of `U` to the sum
of the classes of the cut tangle with all states of the crossings.

## Main definitions

* `Surface.ClosurePattern.StrandArc`: the strands in the triangles of the fans.
* `Surface.ClosurePattern.endCrossing`: the crossing of an end of the cut tangle.

## Main statements

* `Surface.ClosurePattern.exists_endCrossing_eq`: every crossing is the crossing of exactly two
  ends.
* `Skein.paramEndCount_earBand`: the numbers of ends of the bands of a triangle of a fan on its
  three sides.
* `Surface.ClosurePattern.exists_closure_tangle`: the closed-up tangle, its parts, and the sum
  of the classes of its lifts.
-/

universe u t v

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace Skein

/-- The middle point of the side `2` of the triangle of barycentric coordinates. -/
def sideMid₂ : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]

/-- The middle of the side `2` is a point of the ideal triangle. -/
theorem sideMid₂_mem : sideMid₂ ∈ Surface.idealTriangle := by
  refine Surface.mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [sideMid₂]
  · simp [sideMid₂]
    norm_num
  · fin_cases i <;> simp [sideMid₂]

/-- The point of the side `2` of a triangle which is glued to the point `X` of the side `k` of
another triangle. -/
def sideBase (k : Fin 3) (X : Fin 3 → ℝ) : Fin 3 → ℝ := ![X k, 0, X (k + 1)]

/-- The point glued to a point of a side of a triangle is a point of the ideal triangle. -/
theorem sideBase_mem {k : Fin 3} {X : Fin 3 → ℝ} (hX : X ∈ Surface.idealTriangle)
    (hk : X (k + 2) = 0) : sideBase k X ∈ Surface.idealTriangle := by
  have h0 := Surface.idealTriangle_nonneg hX k
  have h1 := Surface.idealTriangle_nonneg hX (k + 1)
  have hs := Surface.idealTriangle_sum hX k
  have l0 := Surface.idealTriangle_lt_one hX k
  have l1 := Surface.idealTriangle_lt_one hX (k + 1)
  refine Surface.mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [sideBase, h0, h1]
  · simp only [sideBase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linarith
  · fin_cases i <;> simp [sideBase, l0.ne, l1.ne]

/-- Finitely many positive numbers are all larger than one positive number. -/
theorem exists_pos_forall_lt_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r < f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀ / 2, half_pos (hf i₀), fun i => lt_of_lt_of_le (half_lt_self (hf i₀)) (hi₀ i)⟩

/-- Exactly one of the numbers `0, …, d - 1` is the last one, if there is any. -/
theorem sum_fin_ite_add_one_eq (d : ℕ) :
    (∑ k : Fin d, if (k : ℕ) + 1 = d then 1 else 0) = if 0 < d then 1 else 0 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun k _ => if_neg ?_]
    · simp
    · have := k.2
      simp only [Fin.val_castSucc]
      omega

variable {N : ℕ} {Bp : Fin N → Fin 3 → ℝ} {g : Fin N → ℝ} {H r : ℝ}

/-- **The numbers of ends of the bands of a triangle of a fan** over its three sides: of the
`N - j` strands which enter through the side `2`, one leaves through the side `1` and the
others through the side `0`. -/
theorem paramEndCount_earBand (hBp : ∀ i, Bp i ∈ Surface.idealTriangle)
    (hBp0 : ∀ i, Bp i 1 = 0) (j : ℕ) (i : Fin 3) :
    paramEndCount
        (fun k : Fin (N - j) => verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r)
        (Surface.ModelTriangle.triangulation.{u}.edgeSet i) =
      (![N - j - 1, if j < N then 1 else 0, N - j] : Fin 3 → ℕ) i := by
  have hmem : ∀ {k : Fin (N - j)} {ε : Bool} {i' : Fin 3},
      (verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam ε, 0)).1 ∈
        Surface.ModelTriangle.triangulation.{u}.edgeSet i' →
      ((verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam ε, 0)).1 ∈
        Surface.ModelTriangle.triangulation.{u}.edgeSet i ↔ i' = i) := by
    intro k ε i' hmem
    constructor
    · intro h
      by_contra hne
      exact Set.disjoint_left.1
        (Surface.ModelTriangle.triangulation.{u}.edgeSet_disjoint hne) hmem h
    · intro h
      rw [← h]
      exact hmem
  have hf : ∀ k : Fin (N - j),
      (verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam false, 0)).1 ∈
        Surface.ModelTriangle.triangulation.{u}.edgeSet i ↔ (2 : Fin 3) = i :=
    fun k => hmem (earArc_zero_mem_edgeSet hBp hBp0 j k)
  have ht : ∀ k : Fin (N - j),
      (verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam true, 0)).1 ∈
          Surface.ModelTriangle.triangulation.{u}.edgeSet i ↔
        (if (k : ℕ) + 1 = N - j then (1 : Fin 3) else 0) = i := by
    intro k
    have hk := k.2
    have h1 := earArc_one_mem_edgeSet.{u} (Bp := Bp) j k
    have h2 : (N - 1 - (k : ℕ) = j) ↔ ((k : ℕ) + 1 = N - j) := by omega
    simp only [h2] at h1
    exact hmem h1
  unfold paramEndCount
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hf, ht]
  have hsum := sum_fin_ite_add_one_eq (N - j)
  have hpos : (0 < N - j) ↔ (j < N) := by omega
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have h0 : ∀ k : Fin (N - j),
        ((if (if (k : ℕ) + 1 = N - j then (1 : Fin 3) else 0) = 0 then 1 else 0) +
          if (2 : Fin 3) = 0 then 1 else 0 : ℕ) =
        1 - (if (k : ℕ) + 1 = N - j then 1 else 0) := by
      intro k
      split_ifs <;> simp_all
    simp only [h0, Matrix.cons_val_zero]
    rw [Finset.sum_tsub_distrib _ fun k _ => by split_ifs <;> simp, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    split_ifs <;> omega
  · have h1 : ∀ k : Fin (N - j),
        ((if (if (k : ℕ) + 1 = N - j then (1 : Fin 3) else 0) = 1 then 1 else 0) +
          if (2 : Fin 3) = 1 then 1 else 0 : ℕ) =
        if (k : ℕ) + 1 = N - j then 1 else 0 := by
      intro k
      split_ifs <;> simp_all
    simp only [h1, Matrix.cons_val_one, hsum, hpos]
    rfl
  · have h2 : ∀ k : Fin (N - j),
        (if (if (k : ℕ) + 1 = N - j then (1 : Fin 3) else 0) = 2 then 1 else 0 : ℕ) = 0 := by
      intro k
      split_ifs <;> simp_all
    simp only [h2, if_true, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rfl

end Skein

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-! ### Strands and crossings -/

/-- The strands which run in the triangles of the fans: the pairs of a triangle `y = (b, j)` of
a fan and a strand `i` of the boundary side `b` with `j ≤ i`. -/
abbrev StrandArc : Type u :=
  Σ y : P.Ear, {i : Fin (P.num y.1) // (y.2 : ℕ) ≤ i}

variable {P} in
/-- Two triangles of the fan of one boundary side with the same number are equal. -/
theorem ear_ext {y y' : P.Ear} (h1 : y.1 = y'.1) (h2 : (y.2 : ℕ) = y'.2) : y = y' := by
  obtain ⟨b, j⟩ := y
  obtain ⟨b', j'⟩ := y'
  obtain rfl : b = b' := h1
  obtain rfl : j = j' := Fin.ext h2
  rfl

variable {P} in
/-- Two ears of the fan of one boundary side with the same number are equal. -/
theorem end_ext {x x' : P.End} (h1 : x.1 = x'.1) (h2 : (x.2 : ℕ) = x'.2) : x = x' := by
  obtain ⟨b, j⟩ := x
  obtain ⟨b', j'⟩ := x'
  obtain rfl : b = b' := h1
  obtain rfl : j = j' := Fin.ext h2
  rfl

variable {P} in
/-- Two strands in one triangle of a fan with the same number are equal. -/
theorem strandArc_ext {s s' : P.StrandArc} (h1 : s.1 = s'.1) (h2 : (s.2.1 : ℕ) = s'.2.1) :
    s = s' := by
  obtain ⟨y, i, hi⟩ := s
  obtain ⟨y', i', hi'⟩ := s'
  obtain rfl : y = y' := h1
  obtain rfl : i = i' := Fin.ext h2
  rfl

/-- The strands in the triangle `y = (b, j)` of a fan, numbered from the lowest one: the `k`-th
is the strand `num b - 1 - k`. -/
def strandEquiv (y : P.Ear) :
    Fin (P.num y.1 - (y.2 : ℕ)) ≃ {i : Fin (P.num y.1) // (y.2 : ℕ) ≤ i} where
  toFun k := ⟨⟨P.num y.1 - 1 - k, by omega⟩, by
    have := k.2
    change (y.2 : ℕ) ≤ P.num y.1 - 1 - k
    omega⟩
  invFun i := ⟨P.num y.1 - 1 - i.1, by
    have h1 := i.1.2
    have h2 := i.2
    omega⟩
  left_inv k := Fin.ext (by
    have := k.2
    change P.num y.1 - 1 - (P.num y.1 - 1 - (k : ℕ)) = k
    omega)
  right_inv i := Subtype.ext (Fin.ext (by
    have h1 := i.1.2
    change P.num y.1 - 1 - (P.num y.1 - 1 - (i.1 : ℕ)) = i.1
    omega))

/-- The crossing at the base of the triangle `y` of a fan by the strand `i`: a crossing of the
boundary side if `y` is the first triangle of the fan, and of the spine of the preceding ear
otherwise. -/
def baseCrossing (y : P.Ear) (i : Fin (P.num y.1)) : P.Crossing :=
  if h : 0 < (y.2 : ℕ) ∧ (y.2 : ℕ) ≤ i then
    Sum.inr (Sum.inl ⟨⟨y.1, ⟨(y.2 : ℕ) - 1, by have := i.2; omega⟩⟩,
      ⟨i, Fin.lt_def.2 (by change (y.2 : ℕ) - 1 < i; omega)⟩⟩)
  else Sum.inl ⟨y.1, i⟩

/-- The crossing at which the strand `i` leaves the triangle `y` of a fan: the final side for
the strand of the ear itself, and the spine for a later strand. -/
def exitCrossing (y : P.Ear) (i : Fin (P.num y.1)) (hi : (y.2 : ℕ) ≤ i) : P.Crossing :=
  if h : (y.2 : ℕ) < i then
    Sum.inr (Sum.inl ⟨⟨y.1, ⟨y.2, lt_of_le_of_lt hi i.2⟩⟩, ⟨i, Fin.lt_def.2 h⟩⟩)
  else Sum.inr (Sum.inr (P.pair ⟨y.1, ⟨y.2, lt_of_le_of_lt hi i.2⟩⟩))

variable {m : ℕ}

/-- The crossing of an end of the closed-up tangle cut along the sides of the fans: the ends of
the tangle of the surface cross the boundary sides, and the two ends of a strand in a triangle
of a fan cross its base and the side through which the strand leaves. -/
def endCrossing (e : Fin m × Bool ≃ P.End) : (Fin m ⊕ P.StrandArc) × Bool → P.Crossing
  | (Sum.inl k, ε) => Sum.inl (e (k, ε))
  | (Sum.inr s, false) => P.baseCrossing s.1 s.2.1
  | (Sum.inr s, true) => P.exitCrossing s.1 s.2.1 s.2.2

theorem baseCrossing_earOf (κ : P.Crossing → ℤˣ) (x : P.End) (i : Fin (P.num x.1)) :
    κ (P.baseCrossing (P.earOf x) i) = P.baseState κ x i := by
  unfold baseCrossing baseState
  by_cases h : 0 < (x.2 : ℕ) ∧ x.2 ≤ i
  · rw [dif_pos h, dif_pos (show 0 < ((P.earOf x).2 : ℕ) ∧ ((P.earOf x).2 : ℕ) ≤ i from h)]
    rfl
  · rw [dif_neg h, dif_neg (show ¬ (0 < ((P.earOf x).2 : ℕ) ∧ ((P.earOf x).2 : ℕ) ≤ i) from h)]

theorem exitCrossing_earOf_of_lt (x : P.End) (i : Fin (P.num x.1)) (hi : x.2 < i) :
    P.exitCrossing (P.earOf x) i (Fin.le_def.1 hi.le) = Sum.inr (Sum.inl ⟨x, ⟨i, hi⟩⟩) := by
  unfold exitCrossing
  rw [dif_pos (show ((P.earOf x).2 : ℕ) < i from Fin.lt_def.1 hi)]
  rfl

theorem exitCrossing_earOf_self (x : P.End) :
    P.exitCrossing (P.earOf x) x.2 le_rfl = Sum.inr (Sum.inr (P.pair x)) := by
  unfold exitCrossing
  rw [dif_neg (show ¬ ((P.earOf x).2 : ℕ) < x.2 from lt_irrefl _)]
  rfl

/-! ### Every crossing is the crossing of exactly two ends -/

/-- The ends which cross the boundary side at the crossing of the strand `z`: the end of the
tangle of the surface, and the first end of the strand in the first triangle of the fan. -/
theorem endCrossing_eq_inl_iff (e : Fin m × Bool ≃ P.End) (q : (Fin m ⊕ P.StrandArc) × Bool)
    (z : P.End) :
    P.endCrossing e q = Sum.inl z ↔
      q = (Sum.inl (e.symm z).1, (e.symm z).2) ∨
        q = (Sum.inr ⟨⟨z.1, 0⟩, ⟨z.2, Nat.zero_le _⟩⟩, false) := by
  constructor
  · intro h
    obtain ⟨k | ⟨⟨b, j⟩, i, hi⟩, _ | _⟩ := q
    · obtain rfl : e (k, false) = z := Sum.inl.inj h
      exact Or.inl (by simp)
    · obtain rfl : e (k, true) = z := Sum.inl.inj h
      exact Or.inl (by simp)
    · right
      change P.baseCrossing ⟨b, j⟩ i = Sum.inl z at h
      unfold baseCrossing at h
      split_ifs at h with hc
      obtain rfl := Sum.inl.inj h
      have hj : (j : ℕ) = 0 := by
        by_contra h0
        exact hc ⟨Nat.pos_of_ne_zero h0, hi⟩
      exact Prod.ext (congrArg Sum.inr (strandArc_ext (ear_ext rfl hj) rfl)) rfl
    · change P.exitCrossing ⟨b, j⟩ i hi = Sum.inl z at h
      unfold exitCrossing at h
      split_ifs at h
  · rintro (rfl | rfl)
    · change Sum.inl (e ((e.symm z).1, (e.symm z).2)) = Sum.inl z
      simp
    · change P.baseCrossing ⟨z.1, 0⟩ z.2 = Sum.inl z
      unfold baseCrossing
      rw [dif_neg (by simp)]

/-- The ends which cross a spine at the thread `w`: the second end of the strand in the ear of
the spine, and its first end in the next triangle of the fan. -/
theorem endCrossing_eq_thread_iff (e : Fin m × Bool ≃ P.End)
    (q : (Fin m ⊕ P.StrandArc) × Bool) (w : P.Thread) :
    P.endCrossing e q = Sum.inr (Sum.inl w) ↔
      q = (Sum.inr ⟨P.earOf w.1, ⟨w.2.1, Fin.le_def.1 w.2.2.le⟩⟩, true) ∨
        q = (Sum.inr ⟨P.earNext w.1, ⟨w.2.1, Fin.lt_def.1 w.2.2⟩⟩, false) := by
  constructor
  · intro h
    obtain ⟨k | ⟨⟨b, j⟩, i, hi⟩, _ | _⟩ := q
    · exact absurd h (by simp [endCrossing])
    · exact absurd h (by simp [endCrossing])
    · right
      change P.baseCrossing ⟨b, j⟩ i = Sum.inr (Sum.inl w) at h
      unfold baseCrossing at h
      split_ifs at h with hc
      obtain rfl := Sum.inl.inj (Sum.inr.inj h)
      refine Prod.ext (congrArg Sum.inr (strandArc_ext (ear_ext rfl ?_) rfl)) rfl
      have h1 : 0 < (j : ℕ) := hc.1
      change (j : ℕ) = (j : ℕ) - 1 + 1
      omega
    · left
      change P.exitCrossing ⟨b, j⟩ i hi = Sum.inr (Sum.inl w) at h
      unfold exitCrossing at h
      split_ifs at h with hc
      · obtain rfl := Sum.inl.inj (Sum.inr.inj h)
        exact Prod.ext (congrArg Sum.inr (strandArc_ext (ear_ext rfl rfl) rfl)) rfl
      · exact absurd (Sum.inr.inj h) (by simp)
  · rintro (rfl | rfl)
    · obtain ⟨x, i, hi⟩ := w
      exact P.exitCrossing_earOf_of_lt x i hi
    · obtain ⟨⟨b, j⟩, i, hi⟩ := w
      change P.baseCrossing ⟨b, j.succ⟩ i = _
      unfold baseCrossing
      rw [dif_pos ⟨by simp, Fin.lt_def.1 hi⟩]
      rfl

/-- The ends which cross a pair of matched final sides: the second ends of the strands of the
two ears in these ears. -/
theorem endCrossing_eq_pair_iff (e : Fin m × Bool ≃ P.End) (q : (Fin m ⊕ P.StrandArc) × Bool)
    (s : {s : Sym2 P.End // ∃ x, s = s(x, P.partner x)}) :
    P.endCrossing e q = Sum.inr (Sum.inr s) ↔
      ∃ x : P.End, P.pair x = s ∧ q = (Sum.inr ⟨P.earOf x, ⟨x.2, le_rfl⟩⟩, true) := by
  constructor
  · intro h
    obtain ⟨k | ⟨⟨b, j⟩, i, hi⟩, _ | _⟩ := q
    · exact absurd h (by simp [endCrossing])
    · exact absurd h (by simp [endCrossing])
    · change P.baseCrossing ⟨b, j⟩ i = Sum.inr (Sum.inr s) at h
      unfold baseCrossing at h
      split_ifs at h
      exact absurd (Sum.inr.inj h) (by simp)
    · change P.exitCrossing ⟨b, j⟩ i hi = Sum.inr (Sum.inr s) at h
      unfold exitCrossing at h
      split_ifs at h with hc
      · exact absurd (Sum.inr.inj h) (by simp)
      have hji : (j : ℕ) = i := le_antisymm hi (not_lt.1 hc)
      refine ⟨⟨b, i⟩, ?_, Prod.ext (congrArg Sum.inr (strandArc_ext (ear_ext rfl hji) rfl)) rfl⟩
      rw [← Sum.inr.inj (Sum.inr.inj h)]
      exact congrArg P.pair (end_ext rfl hji.symm)
  · rintro ⟨x, rfl, rfl⟩
    exact P.exitCrossing_earOf_self x

/-- **Every crossing is the crossing of exactly two ends.** -/
theorem exists_endCrossing_eq (e : Fin m × Bool ≃ P.End) (x : P.Crossing) :
    ∃ q q', q ≠ q' ∧ P.endCrossing e q = x ∧ P.endCrossing e q' = x ∧
      ∀ q'', P.endCrossing e q'' = x → q'' = q ∨ q'' = q' := by
  rcases x with z | w | s
  · exact ⟨_, _, by simp, (P.endCrossing_eq_inl_iff e _ z).2 (Or.inl rfl),
      (P.endCrossing_eq_inl_iff e _ z).2 (Or.inr rfl),
      fun q'' h => (P.endCrossing_eq_inl_iff e q'' z).1 h⟩
  · exact ⟨_, _, by simp, (P.endCrossing_eq_thread_iff e _ w).2 (Or.inl rfl),
      (P.endCrossing_eq_thread_iff e _ w).2 (Or.inr rfl),
      fun q'' h => (P.endCrossing_eq_thread_iff e q'' w).1 h⟩
  · obtain ⟨s, x₀, rfl⟩ := s
    refine ⟨(Sum.inr ⟨P.earOf x₀, ⟨x₀.2, le_rfl⟩⟩, true),
      (Sum.inr ⟨P.earOf (P.partner x₀), ⟨(P.partner x₀).2, le_rfl⟩⟩, true), ?_,
      (P.endCrossing_eq_pair_iff e _ _).2 ⟨x₀, rfl, rfl⟩,
      (P.endCrossing_eq_pair_iff e _ _).2 ⟨P.partner x₀, P.pair_partner x₀, rfl⟩, fun q'' h => ?_⟩
    · intro h
      have h1 : P.earOf x₀ = P.earOf (P.partner x₀) :=
        congrArg Sigma.fst (Sum.inr.inj (congrArg Prod.fst h))
      refine P.partner_ne x₀ (end_ext (congrArg Sigma.fst h1).symm ?_)
      have h2 := congrArg (fun y : P.Ear => (y.2 : ℕ)) h1
      exact h2.symm
    · obtain ⟨x, hx, rfl⟩ := (P.endCrossing_eq_pair_iff e q'' _).1 h
      rcases P.pair_eq_pair_iff.1 (hx.trans (rfl : _ = P.pair x₀)).symm with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- A function of the ends which takes the same value at the two ends of every crossing takes
the same value at any two ends with the same crossing. -/
theorem eq_of_endCrossing_eq {β : Type*} (e : Fin m × Bool ≃ P.End)
    (pos : (Fin m ⊕ P.StrandArc) × Bool → β)
    (h1 : ∀ z : P.End, pos (Sum.inl (e.symm z).1, (e.symm z).2) =
      pos (Sum.inr ⟨⟨z.1, 0⟩, ⟨z.2, Nat.zero_le _⟩⟩, false))
    (h2 : ∀ w : P.Thread, pos (Sum.inr ⟨P.earOf w.1, ⟨w.2.1, Fin.le_def.1 w.2.2.le⟩⟩, true) =
      pos (Sum.inr ⟨P.earNext w.1, ⟨w.2.1, Fin.lt_def.1 w.2.2⟩⟩, false))
    (h3 : ∀ x : P.End, pos (Sum.inr ⟨P.earOf x, ⟨x.2, le_rfl⟩⟩, true) =
      pos (Sum.inr ⟨P.earOf (P.partner x), ⟨(P.partner x).2, le_rfl⟩⟩, true))
    {q q' : (Fin m ⊕ P.StrandArc) × Bool} (h : P.endCrossing e q = P.endCrossing e q') :
    pos q = pos q' := by
  obtain ⟨x, hx⟩ : ∃ x, P.endCrossing e q' = x := ⟨_, rfl⟩
  rw [hx] at h
  rcases x with z | w | s
  · rcases (P.endCrossing_eq_inl_iff e q z).1 h with rfl | rfl <;>
      rcases (P.endCrossing_eq_inl_iff e q' z).1 hx with rfl | rfl
    · rfl
    · exact h1 z
    · exact (h1 z).symm
    · rfl
  · rcases (P.endCrossing_eq_thread_iff e q w).1 h with rfl | rfl <;>
      rcases (P.endCrossing_eq_thread_iff e q' w).1 hx with rfl | rfl
    · rfl
    · exact h2 w
    · exact (h2 w).symm
    · rfl
  · obtain ⟨x, hxs, rfl⟩ := (P.endCrossing_eq_pair_iff e q s).1 h
    obtain ⟨x', hxs', rfl⟩ := (P.endCrossing_eq_pair_iff e q' s).1 hx
    rcases P.pair_eq_pair_iff.1 (hxs.trans hxs'.symm) with rfl | rfl
    · rfl
    · exact h3 x

/-- A point of the base of the first triangle of a fan is glued to a point of the boundary side
of the surface. -/
theorem mk_ear_zero_eq (b : BoundarySide side₀) {X Y : idealTriangle}
    (hX : (X : Fin 3 → ℝ) (b.1.2 + 2) = 0) (hY : (Y : Fin 3 → ℝ) = sideBase b.1.2 X) :
    IdealRealization.mk P.side (Sum.inr ⟨b, 0⟩) Y = P.incl (IdealRealization.mk side₀ b.1.1 X) := by
  rw [incl_mk]
  refine IdealRealization.mk_eq_mk_of_glued ⟨2, b.1.2, by simp, ?_, ?_, hX, ?_, ?_⟩
  · simp
  · change (Y : Fin 3 → ℝ) 1 = 0
    rw [hY]
    simp [sideBase]
  · change (X : Fin 3 → ℝ) b.1.2 = (Y : Fin 3 → ℝ) 0
    rw [hY]
    simp [sideBase]
  · change (X : Fin 3 → ℝ) (b.1.2 + 1) = (Y : Fin 3 → ℝ) 2
    rw [hY]
    simp [sideBase]

/-- The middle of the base of the triangle of a fan which follows the ear `x` is glued to the
middle of the spine of `x`. -/
theorem mk_earNext_eq (x : P.End) {Y : idealTriangle} (hY : (Y : Fin 3 → ℝ) = sideMid₂) :
    IdealRealization.mk P.side (Sum.inr (P.earNext x)) Y =
      IdealRealization.mk P.side (Sum.inr (P.earOf x)) ⟨sideMid₀, sideMid₀_mem⟩ := by
  refine IdealRealization.mk_eq_mk_of_glued ⟨2, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · change (Y : Fin 3 → ℝ) 1 = 0
    rw [hY]
    simp [sideMid₂]
  · change sideMid₀ 2 = 0
    simp [sideMid₀]
  · change sideMid₀ 0 = (Y : Fin 3 → ℝ) 0
    rw [hY]
    simp [sideMid₀, sideMid₂]
  · change sideMid₀ 1 = (Y : Fin 3 → ℝ) 2
    rw [hY]
    simp [sideMid₀, sideMid₂]

/-- The middles of two matched final sides are glued to each other. -/
theorem mk_earOf_partner_eq (x : P.End) :
    IdealRealization.mk P.side (Sum.inr (P.earOf x)) ⟨sideMid₁, sideMid₁_mem⟩ =
      IdealRealization.mk P.side (Sum.inr (P.earOf (P.partner x))) ⟨sideMid₁, sideMid₁_mem⟩ := by
  refine IdealRealization.mk_eq_mk_of_glued ⟨1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : P.earOf x = P.earOf (P.partner x) := Sum.inr.inj (congrArg Prod.fst h)
    refine P.partner_ne x (end_ext (congrArg Sigma.fst h1).symm ?_)
    exact (congrArg (fun y : P.Ear => (y.2 : ℕ)) h1).symm
  · simp [P.pair_partner]
  · change sideMid₁ 0 = 0
    simp [sideMid₁]
  · change sideMid₁ 0 = 0
    simp [sideMid₁]
  · change sideMid₁ 1 = sideMid₁ 2
    simp [sideMid₁]
  · change sideMid₁ 2 = sideMid₁ 1
    simp [sideMid₁]


/-! ### The states of the ear bands -/

/-- The corner generator of a strand of an ear, read off from the states of the crossings of
its two ends. -/
theorem arcGen_baseState (κ : P.Crossing → ℤˣ) (b : BoundarySide side₀) (j i : Fin (P.num b))
    (hi : (j : ℕ) ≤ i) :
    arcGen 2 (if (i : ℕ) = j then 1 else 0) (P.baseState κ ⟨b, j⟩ i)
        (κ (P.exitCrossing (P.earOf ⟨b, j⟩) i hi)) = P.earGen κ ⟨b, j⟩ i := by
  by_cases hc : (i : ℕ) = j
  · obtain rfl : i = j := Fin.ext hc
    rw [if_pos rfl, P.exitCrossing_earOf_self ⟨b, i⟩, earGen, dif_neg (lt_irrefl _)]
    exact arcGen_add_one 1 _ _
  · have hlt : j < i := Fin.lt_def.2 (lt_of_le_of_ne hi (Ne.symm hc))
    rw [if_neg hc, P.exitCrossing_earOf_of_lt ⟨b, j⟩ i hlt, earGen, dif_pos hlt, arcGen,
      if_neg (by decide)]

/-! ### The closed-up tangle -/

/-- **Closing up a tangle in the fans.**  Let the ends of the tangle `(c, a)` of the surface be
numbered by the ears of the closure pattern `P`, the `i`-th highest end on the boundary side
`b` being the strand `(b, i)`.  Then there are a stated tangle `U` of the closure and, for all
states `κ` of the crossings of the sides of the fans, a stated tangle `Wt κ` of the cut closure
such that

* the part of `Wt κ` in the surface is the tangle `(c, a)` with the states of `κ` at its ends;
* the part of `Wt κ` in a triangle `y` of a fan has `P.earNum y i` ends on the side `i`;
* the class of the part of `Wt κ` in the ear `x` is the word of the corner generators of the
  strands of the ear: the strand of the ear at the corner `1`, above the later strands at the
  corner `2`;
* the part of `Wt κ` in a cap is empty;
* every linear map which sends the class of each stated tangle transverse to the sides of the
  fans to the sum of the classes of its lifts sends the class of `U` to the sum of the classes
  of the `Wt κ`. -/
theorem exists_closure_tangle [Finite F] [Fact (SideLeTwo side₀)]
    (hW : IsWallCut (orientation (side := P.cutSide)) (orientation (side := P.side)) P.proj
      P.wall)
    {r₀ : IdealRealization P.cutSide → IdealRealization side₀}
    (hincl : IsSummand (orientation (side := side₀)) (orientation (side := P.cutSide))
      P.cutIncl r₀)
    {rE : P.Ear → IdealRealization P.cutSide → ModelTriangle.{u}}
    (hear : ∀ y, IsSummand ModelTriangle.orientation.{u} (orientation (side := P.cutSide))
      (P.earMap y) (rE y))
    {n m : ℕ} {c : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    {a : Fin m → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a)
    (e : Fin m × Bool ≃ P.End)
    (hside : ∀ q, (a q.1 (endParam q.2, 0)).1 ∈ sideSet (e q).1)
    (hheight : ∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      (a q'.1 (endParam q'.2, 0)).2 < (a q.1 (endParam q.2, 0)).2) :
    ∃ (U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
      (Wt : (P.Crossing → ℤˣ) → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.cutSide)),
      (∀ κ, (Wt κ).boundaryPart hincl =
        StatedTangle.ofParam h fun j ε => κ (Sum.inl (e (j, ε)))) ∧
      (∀ κ y i, ((Wt κ).boundaryPart (hear y)).endCount
        (ModelTriangle.triangulation.{u}.edgeSet i) = P.earNum y i) ∧
      (∀ {R : Type v} [CommRing R] (r : Rˣ)
        (ψ : TriangleAlgebra R r ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r),
        IsCornerArcPresentation r ψ → ∀ κ (x : P.End),
        StatedSkein.mk ModelTriangle.orientation.{u} R r
            ((Wt κ).boundaryPart (hear (P.earOf x))) =
          ψ (TriangleAlgebra.gen R r
              (1, P.baseState κ x x.2, κ (Sum.inr (Sum.inr (P.pair x)))) *
            ((P.earTail κ x).map fun p => TriangleAlgebra.gen R r (2, p.1, p.2)).prod)) ∧
      (∀ κ b, (Wt κ).boundaryPart (hear (P.cap b)) =
        StatedTangle.empty (𝓡∂ 2) _ ℤˣ) ∧
      ∀ {R : Type v} [CommRing R] (r : Rˣ)
        (θ : StatedSkein (orientation (side := P.side)) R r →ₗ[R]
          StatedSkein (orientation (side := P.cutSide)) R r),
        (∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side),
          T.IsWallTransverse P.wall →
          θ (StatedSkein.mk _ R r T) =
            ∑ᶠ T₁ ∈ IsSplittingHom.lifts P.proj T, StatedSkein.mk _ R r T₁) →
        θ (StatedSkein.mk _ R r U) = ∑ᶠ κ : P.Crossing → ℤˣ, StatedSkein.mk _ R r (Wt κ) := by
  classical
  have hs₀ : SideLeTwo side₀ := Fact.out
  have : T2Space (IdealRealization P.cutSide) :=
    IdealRealization.t2Space (P.sideLeTwo_cutSide hs₀)
  -- the heights of the strands
  obtain ⟨G, hGdef⟩ : ∃ G : P.End → ℝ,
      ∀ z, G z = (a (e.symm z).1 (endParam (e.symm z).2, 0)).2 := ⟨_, fun _ => rfl⟩
  have hGlt : ∀ z z' : P.End, z.1 = z'.1 → (z.2 : ℕ) < z'.2 → G z' < G z := by
    intro z z' h1 h2
    have := hheight (e.symm z) (e.symm z')
      (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact h1)
      (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact h2)
    rw [hGdef, hGdef]
    exact this
  obtain ⟨H, hH⟩ : ∃ H, ∀ z, G z ≤ H := by
    obtain ⟨H, hH⟩ := (Set.finite_range G).bddAbove
    exact ⟨H, fun z => hH ⟨z, rfl⟩⟩
  obtain ⟨r, hr, hrlt⟩ := exists_pos_forall_lt_of_finite
    (fun p : {p : P.End × P.End // G p.2 < G p.1} => (G p.1.1 - G p.1.2) / 2)
    fun p => half_pos (sub_pos.2 p.2)
  have hg : ∀ (b : BoundarySide side₀) (i i' : Fin (P.num b)), i < i' →
      G ⟨b, i'⟩ + 2 * r < G ⟨b, i⟩ := by
    intro b i i' hii'
    have h1 := hGlt ⟨b, i⟩ ⟨b, i'⟩ rfl hii'
    have h2 := hrlt ⟨(⟨b, i⟩, ⟨b, i'⟩), h1⟩
    simp only at h2
    linarith
  -- the base points of the ends
  have hside' : ∀ z : P.End, ∃ x : idealTriangle, (x : Fin 3 → ℝ) (z.1.1.2 + 2) = 0 ∧
      IdealRealization.mk side₀ z.1.1.1 x = (a (e.symm z).1 (endParam (e.symm z).2, 0)).1 := by
    intro z
    have := hside (e.symm z)
    rw [e.apply_symm_apply] at this
    exact this
  choose X hX0 hXa using hside'
  obtain ⟨Bp, hBpdef⟩ : ∃ Bp : ∀ y : P.Ear, Fin (P.num y.1) → Fin 3 → ℝ,
      ∀ y i, Bp y i = if (y.2 : ℕ) = 0 then sideBase y.1.1.2 (X ⟨y.1, i⟩) else sideMid₂ :=
    ⟨_, fun _ _ => rfl⟩
  have hBp : ∀ y i, Bp y i ∈ idealTriangle := by
    intro y i
    rw [hBpdef]
    split_ifs
    · exact sideBase_mem (X _).2 (hX0 _)
    · exact sideMid₂_mem
  have hBp0 : ∀ y i, Bp y i 1 = 0 := by
    intro y i
    rw [hBpdef]
    split_ifs <;> simp [sideBase, sideMid₂]
  -- the bands of the triangles of the fans
  have hb : ∀ y : P.Ear, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
      (fun i : Fin 0 => i.elim0) fun k : Fin (P.num y.1 - (y.2 : ℕ)) =>
        verticalBand (earArc.{u} (Bp y) y.2 k) (earHeight (fun i => G ⟨y.1, i⟩) H y.2 k) r :=
    fun y => isTangleParam_earBand (hBp y) (hBp0 y) hr (hg y.1) (fun i => hH _) y.2
  obtain ⟨n', m', c', a', h', Φ, hA, hB, hparts⟩ :=
    hincl.exists_isTangleParam_sigma (L := ℤˣ) hear P.disjoint_range_cutIncl_earMap
      (fun y y' hyy' => P.disjoint_range_earMap hyy') h hb
  -- the rectangles, numbered by the arcs of the tangle and the strands
  obtain ⟨Ψ, hΨl, hΨr⟩ : ∃ Ψ : Fin m' ≃ Fin m ⊕ P.StrandArc,
      (∀ k, Ψ (Φ.symm (Sum.inl k)) = Sum.inl k) ∧
      ∀ y k, Ψ (Φ.symm (Sum.inr ⟨y, k⟩)) = Sum.inr ⟨y, P.strandEquiv y k⟩ :=
    ⟨Φ.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight P.strandEquiv)),
      fun k => by simp, fun y k => by simp⟩
  -- the middle points of the ends
  have hmidA : ∀ k ε, a' (Ψ.symm (Sum.inl k)) (endParam ε, 0) =
      Prod.map P.cutIncl (id : ℝ → ℝ) (a k (endParam ε, 0)) := by
    intro k ε
    rw [← hΨl k, Equiv.symm_apply_apply, hA]
    rfl
  have hmidB : ∀ y (k : Fin (P.num y.1 - (y.2 : ℕ))) ε,
      a' (Ψ.symm (Sum.inr ⟨y, P.strandEquiv y k⟩)) (endParam ε, 0) =
        Prod.map (P.earMap y) (id : ℝ → ℝ)
          (verticalBand (earArc.{u} (Bp y) y.2 k) (earHeight (fun i => G ⟨y.1, i⟩) H y.2 k) r
            (endParam ε, 0)) := by
    intro y k ε
    rw [← hΨr y k, Equiv.symm_apply_apply, hB]
    rfl
  have hmid : ∀ y (i : {i : Fin (P.num y.1) // (y.2 : ℕ) ≤ i}),
      Prod.map P.proj (id : ℝ → ℝ) (a' (Ψ.symm (Sum.inr ⟨y, i⟩)) (endParam false, 0)) =
          (IdealRealization.mk P.side (Sum.inr y) ⟨Bp y i.1, hBp y i.1⟩, G ⟨y.1, i.1⟩) ∧
        ((i.1 : ℕ) = y.2 →
          Prod.map P.proj (id : ℝ → ℝ) (a' (Ψ.symm (Sum.inr ⟨y, i⟩)) (endParam true, 0)) =
            (IdealRealization.mk P.side (Sum.inr y) ⟨sideMid₁, sideMid₁_mem⟩, H)) ∧
        ((i.1 : ℕ) ≠ y.2 →
          Prod.map P.proj (id : ℝ → ℝ) (a' (Ψ.symm (Sum.inr ⟨y, i⟩)) (endParam true, 0)) =
            (IdealRealization.mk P.side (Sum.inr y) ⟨sideMid₀, sideMid₀_mem⟩,
              G ⟨y.1, i.1⟩)) := by
    intro y i
    obtain ⟨k, rfl⟩ := (P.strandEquiv y).surjective i
    refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
    · rw [hmidB, verticalBand_earArc_false (hBp y) y.2 k]
      rfl
    · rw [hmidB, verticalBand_earArc_true_of_eq y.2 k hi]
      rfl
    · rw [hmidB, verticalBand_earArc_true_of_ne y.2 k hi]
      rfl
  -- the two ends of every crossing have the same image in the closure
  have h1 : ∀ z : P.End,
      Prod.map P.proj (id : ℝ → ℝ)
          (a' (Ψ.symm (Sum.inl (e.symm z).1)) (endParam (e.symm z).2, 0)) =
        Prod.map P.proj (id : ℝ → ℝ)
          (a' (Ψ.symm (Sum.inr ⟨⟨z.1, 0⟩, ⟨z.2, Nat.zero_le _⟩⟩)) (endParam false, 0)) := by
    intro z
    rw [(hmid ⟨z.1, 0⟩ ⟨z.2, Nat.zero_le _⟩).1, hmidA]
    refine Prod.ext ?_ (hGdef z).symm
    change P.proj (P.cutIncl (a (e.symm z).1 (endParam (e.symm z).2, 0)).1) = _
    rw [P.proj_cutIncl, ← hXa z]
    have hY : Bp ⟨z.1, 0⟩ z.2 = sideBase z.1.1.2 (X z) := by
      rw [hBpdef]
      exact if_pos rfl
    exact (P.mk_ear_zero_eq z.1 (hX0 z) hY).symm
  have h2 : ∀ w : P.Thread,
      Prod.map P.proj (id : ℝ → ℝ)
          (a' (Ψ.symm (Sum.inr ⟨P.earOf w.1, ⟨w.2.1, Fin.le_def.1 w.2.2.le⟩⟩))
            (endParam true, 0)) =
        Prod.map P.proj (id : ℝ → ℝ)
          (a' (Ψ.symm (Sum.inr ⟨P.earNext w.1, ⟨w.2.1, Fin.lt_def.1 w.2.2⟩⟩))
            (endParam false, 0)) := by
    rintro ⟨x, i, hi⟩
    rw [(hmid (P.earOf x) ⟨i, Fin.le_def.1 hi.le⟩).2.2 (Fin.lt_def.1 hi).ne',
      (hmid (P.earNext x) ⟨i, Fin.lt_def.1 hi⟩).1]
    have hY : Bp (P.earNext x) i = sideMid₂ := by rw [hBpdef, if_neg (by simp)]
    exact Prod.ext (P.mk_earNext_eq x hY).symm rfl
  have h3 : ∀ x : P.End,
      Prod.map P.proj (id : ℝ → ℝ)
          (a' (Ψ.symm (Sum.inr ⟨P.earOf x, ⟨x.2, le_rfl⟩⟩)) (endParam true, 0)) =
        Prod.map P.proj (id : ℝ → ℝ)
          (a' (Ψ.symm (Sum.inr ⟨P.earOf (P.partner x), ⟨(P.partner x).2, le_rfl⟩⟩))
            (endParam true, 0)) := by
    intro x
    rw [(hmid (P.earOf x) ⟨x.2, le_rfl⟩).2.1 rfl,
      (hmid (P.earOf (P.partner x)) ⟨(P.partner x).2, le_rfl⟩).2.1 rfl]
    exact Prod.ext (P.mk_earOf_partner_eq x) rfl
  -- the crossings of the ends
  obtain ⟨cr, hcr⟩ : ∃ cr : Fin m' × Bool → P.Crossing,
      ∀ q, cr q = P.endCrossing e (Ψ q.1, q.2) := ⟨_, fun _ => rfl⟩
  have hmatch : ∀ q q', cr q = cr q' →
      Prod.map P.proj (id : ℝ → ℝ) (a' q.1 (endParam q.2, 0)) =
        Prod.map P.proj (id : ℝ → ℝ) (a' q'.1 (endParam q'.2, 0)) := by
    intro q q' hq
    rw [hcr, hcr] at hq
    have := P.eq_of_endCrossing_eq e
      (fun q : (Fin m ⊕ P.StrandArc) × Bool =>
        Prod.map P.proj (id : ℝ → ℝ) (a' (Ψ.symm q.1) (endParam q.2, 0))) h1 h2 h3 hq
    simpa using this
  have hpair : ∀ x : P.Crossing, ∃ q q', q ≠ q' ∧ cr q = x ∧ cr q' = x ∧
      ∀ q'', cr q'' = x → q'' = q ∨ q'' = q' := by
    intro x
    obtain ⟨q, q', hne, hq, hq', huniq⟩ := P.exists_endCrossing_eq e x
    refine ⟨(Ψ.symm q.1, q.2), (Ψ.symm q'.1, q'.2), fun hqq' => hne ?_, ?_, ?_, fun q'' h'' => ?_⟩
    · exact Prod.ext (Ψ.symm.injective (Prod.mk.inj hqq').1) (Prod.mk.inj hqq').2
    · rw [hcr, Ψ.apply_symm_apply]
      exact hq
    · rw [hcr, Ψ.apply_symm_apply]
      exact hq'
    · rw [hcr] at h''
      rcases huniq _ h'' with hh | hh
      · left
        rw [← hh]
        simp
      · right
        rw [← hh]
        simp
  have : T2Space ModelTriangle.{u} := ModelTriangle.triangulation.{u}.t2Space
  obtain ⟨U, hU⟩ := hW.exists_apply_mk_eq_finsum_crossings h' cr hmatch hpair
  refine ⟨U, fun κ => StatedTangle.ofParam h' fun k ε => κ (cr (k, ε)), fun κ => ?_,
    fun κ y i => ?_, fun r' ψ hψ κ x => ?_, fun κ b => ?_, fun r' θ hθ => hU θ hθ⟩
  · rw [(hparts _).1]
    refine congrArg (StatedTangle.ofParam h) (funext fun k => funext fun ε => ?_)
    rw [hcr, hΨl]
    rfl
  · rw [(hparts _).2 y, StatedTangle.endCount_ofParam, paramEndCount_earBand (hBp y) (hBp0 y)]
    rfl
  · rw [(hparts _).2 (P.earOf x),
      mk_ofParam_earBand r' hψ (hBp _) (hBp0 _) hr (hg _) (fun i => hH _) _ (hb _),
      ← P.wordProd_earGen _ r' κ x]
    refine congrArg (fun l : List TriangleGen => ψ (TriangleAlgebra.wordProd _ r' l.reverse))
      (congrArg List.ofFn (funext fun k => ?_))
    rw [hcr, hcr, hΨr]
    change arcGen 2 _ (κ (P.baseCrossing (P.earOf x) (P.strandEquiv (P.earOf x) k).1))
      (κ (P.exitCrossing (P.earOf x) (P.strandEquiv (P.earOf x) k).1
        (P.strandEquiv (P.earOf x) k).2)) = _
    rw [P.baseCrossing_earOf κ x]
    obtain ⟨b, j⟩ := x
    exact P.arcGen_baseState κ b j (P.strandEquiv (P.earOf ⟨b, j⟩) k).1
      (P.strandEquiv (P.earOf ⟨b, j⟩) k).2
  · rw [(hparts _).2 (P.cap b)]
    refine StatedTangle.eq_empty_of_fst_eq_empty ?_
    have hemp : IsEmpty (Fin (P.num (P.cap b).1 - ((P.cap b).2 : ℕ))) :=
      ⟨fun k => by have := k.2; simp at this⟩
    simp [bandSystemSet, bandSet, arcBandSet]

end Surface.ClosurePattern
