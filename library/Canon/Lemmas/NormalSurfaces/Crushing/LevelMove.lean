/-
Moving a point along the segment between two opposite sides of a tetrahedron.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Moving a point to a level

Let an affine function be at most zero at the corners in `G` and at least `h > 0` at the others.
A point strictly between the side `G` and the opposite side lies on one segment from side to
side, on which the function takes each value in `[0, h]` once.  `NormalSurfaces.levelMove` is the
point of that segment with a given value.

## Main definitions and results

* `NormalSurfaces.IsLevelSplit`: the hypotheses on the function.
* `NormalSurfaces.levelMove`: the point.
* `NormalSurfaces.IsLevelSplit.eq_levelMove`: it is the only such point.

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace NormalSurfaces

/-- The weights of an affine function at most zero on `G` and at least `h > 0` off it. -/
structure IsLevelSplit (G : Finset (Fin 4)) (w : Fin 4 → ℝ) (h : ℝ) : Prop where
  /-- The weights on the side `G`. -/
  nonpos : ∀ i ∈ G, w i ≤ 0
  /-- The weights on the other side. -/
  le : ∀ i ∉ G, h ≤ w i
  /-- The bound is positive. -/
  pos : 0 < h

variable (G : Finset (Fin 4)) (w : Fin 4 → ℝ)

/-- The determinant of the two scalings. -/
def moveDet (y : Fin 4 → ℝ) : ℝ :=
  (∑ i ∈ G, y i) * (∑ i ∈ Gᶜ, y i * w i) - (∑ i ∈ Gᶜ, y i) * ∑ i ∈ G, y i * w i

/-- The point with the value `c` on the segment through `y` between the two sides. -/
noncomputable def levelMove (c : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ := fun i =>
  y i * if i ∈ G then ((∑ j ∈ Gᶜ, y j * w j) - c * ∑ j ∈ Gᶜ, y j) / moveDet G w y
    else (c * (∑ j ∈ G, y j) - ∑ j ∈ G, y j * w j) / moveDet G w y

variable {G w} {h c : ℝ} {y z : Fin 4 → ℝ}

/-- A sum with one factor on a group and another off it. -/
theorem sum_mul_ite (y : Fin 4 → ℝ) (α β : ℝ) :
    ∑ i, y i * (if i ∈ G then α else β) = α * ∑ i ∈ G, y i + β * ∑ i ∈ Gᶜ, y i := by
  rw [← Finset.sum_add_sum_compl G, Finset.mul_sum, Finset.mul_sum]
  refine congr_arg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · rw [if_pos hi, mul_comm]
  · rw [if_neg (Finset.mem_compl.1 hi), mul_comm]

/-- A weighted sum with one factor on a group and another off it. -/
theorem sum_ite_mul_weight (y : Fin 4 → ℝ) (α β : ℝ) :
    ∑ i, y i * (if i ∈ G then α else β) * w i =
      α * ∑ i ∈ G, y i * w i + β * ∑ i ∈ Gᶜ, y i * w i := by
  rw [← sum_mul_ite]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A value strictly between the bounds is taken off both sides. -/
theorem IsLevelSplit.sides_pos (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hsum : ∑ i, y i = 1) (hlev : ∑ i, y i * w i ∈ Ioo 0 h) :
    0 < ∑ i ∈ G, y i ∧ 0 < ∑ i ∈ Gᶜ, y i := by
  rw [← Finset.sum_add_sum_compl G] at hsum hlev
  constructor
  · refine (Finset.sum_nonneg fun i _ => hy i).lt_of_ne fun e => ?_
    have hA : ∑ i ∈ G, y i * w i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 e.symm i hi, zero_mul]
    have hB : h * ∑ i ∈ Gᶜ, y i ≤ ∑ i ∈ Gᶜ, y i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hs.le i (Finset.mem_compl.1 hi)) (hy i)
    rw [← e, zero_add] at hsum
    rw [hsum] at hB
    linarith [hlev.2]
  · refine (Finset.sum_nonneg fun i _ => hy i).lt_of_ne fun e => ?_
    have hB : ∑ i ∈ Gᶜ, y i * w i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 e.symm i hi, zero_mul]
    have hA : ∑ i ∈ G, y i * w i ≤ 0 := Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hy i) (hs.nonpos i hi)
    linarith [hlev.1]

/-- The determinant is positive off both sides. -/
theorem IsLevelSplit.moveDet_pos (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 < ∑ i ∈ G, y i) (hv : 0 < ∑ i ∈ Gᶜ, y i) : 0 < moveDet G w y := by
  have hA : ∑ i ∈ G, y i * w i ≤ 0 := Finset.sum_nonpos fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (hy i) (hs.nonpos i hi)
  have hB : h * ∑ i ∈ Gᶜ, y i ≤ ∑ i ∈ Gᶜ, y i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hs.le i (Finset.mem_compl.1 hi)) (hy i)
  have hB' : 0 < ∑ i ∈ Gᶜ, y i * w i := (mul_pos hs.pos hv).trans_le hB
  have := mul_nonpos_of_nonneg_of_nonpos hv.le hA
  rw [moveDet]
  linarith [mul_pos hu hB']

/-- The moved point lies in the tetrahedron. -/
theorem IsLevelSplit.levelMove_mem (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 < ∑ i ∈ G, y i) (hv : 0 < ∑ i ∈ Gᶜ, y i) (hc : c ∈ Icc 0 h) :
    (∀ i, 0 ≤ levelMove G w c y i) ∧ ∑ i, levelMove G w c y i = 1 := by
  have hd := hs.moveDet_pos hy hu hv
  refine ⟨fun i => mul_nonneg (hy i) ?_, ?_⟩
  · split_ifs with hi
    · refine div_nonneg (sub_nonneg.2 ?_) hd.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hc.2.trans (hs.le j (Finset.mem_compl.1 hj))) (hy j)
    · refine div_nonneg (sub_nonneg.2 ?_) hd.le
      exact (Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hy j)
        (hs.nonpos j hj)).trans (mul_nonneg hc.1 hu.le)
  · simp only [levelMove]
    rw [sum_mul_ite, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd.ne',
      moveDet]
    ring

/-- The moved point has the value. -/
theorem IsLevelSplit.sum_levelMove (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 < ∑ i ∈ G, y i) (hv : 0 < ∑ i ∈ Gᶜ, y i) :
    ∑ i, levelMove G w c y i * w i = c := by
  have hd' := (hs.moveDet_pos hy hu hv).ne'
  simp only [levelMove]
  rw [sum_ite_mul_weight, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd',
    moveDet]
  ring

/-- **Only the moved point is a scaling of both sides with that value.** -/
theorem IsLevelSplit.eq_levelMove (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 < ∑ i ∈ G, y i) (hv : 0 < ∑ i ∈ Gᶜ, y i) {α β : ℝ}
    (hz : ∀ i, z i = y i * if i ∈ G then α else β) (hsum : ∑ i, z i = 1)
    (hlev : ∑ i, z i * w i = c) : z = levelMove G w c y := by
  have hd := (hs.moveDet_pos hy hu hv).ne'
  simp only [hz] at hsum hlev
  rw [sum_mul_ite] at hsum
  rw [sum_ite_mul_weight] at hlev
  have hα : α = ((∑ j ∈ Gᶜ, y j * w j) - c * ∑ j ∈ Gᶜ, y j) / moveDet G w y := by
    rw [eq_div_iff hd, moveDet]
    linear_combination (∑ j ∈ Gᶜ, y j * w j) * hsum - (∑ j ∈ Gᶜ, y j) * hlev
  have hβ : β = (c * (∑ j ∈ G, y j) - ∑ j ∈ G, y j * w j) / moveDet G w y := by
    rw [eq_div_iff hd, moveDet]
    linear_combination (∑ j ∈ G, y j) * hlev - (∑ j ∈ G, y j * w j) * hsum
  funext i
  rw [hz i, hα, hβ]
  rfl

/-- A point is moved to its own value by staying. -/
theorem IsLevelSplit.levelMove_self (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hsum : ∑ i, y i = 1) (hu : 0 < ∑ i ∈ G, y i) (hv : 0 < ∑ i ∈ Gᶜ, y i) :
    levelMove G w (∑ i, y i * w i) y = y :=
  (hs.eq_levelMove hy hu hv (α := 1) (β := 1) (fun i => by simp) hsum rfl).symm

/-- Moving twice is moving to the last value. -/
theorem IsLevelSplit.levelMove_levelMove (hs : IsLevelSplit G w h) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 < ∑ i ∈ G, y i) (hv : 0 < ∑ i ∈ Gᶜ, y i) {c' : ℝ} (hc' : c' ∈ Ioo 0 h)
    (hc : c ∈ Icc 0 h) :
    levelMove G w c (levelMove G w c' y) = levelMove G w c y := by
  obtain ⟨hy', hsum'⟩ := hs.levelMove_mem hy hu hv (Ioo_subset_Icc_self hc')
  obtain ⟨hu', hv'⟩ := hs.sides_pos hy' hsum' (by rw [hs.sum_levelMove hy hu hv]; exact hc')
  refine hs.eq_levelMove hy hu hv
    (α := ((∑ j ∈ Gᶜ, y j * w j) - c' * ∑ j ∈ Gᶜ, y j) / moveDet G w y *
      (((∑ j ∈ Gᶜ, levelMove G w c' y j * w j) - c * ∑ j ∈ Gᶜ, levelMove G w c' y j) /
        moveDet G w (levelMove G w c' y)))
    (β := (c' * (∑ j ∈ G, y j) - ∑ j ∈ G, y j * w j) / moveDet G w y *
      ((c * (∑ j ∈ G, levelMove G w c' y j) - ∑ j ∈ G, levelMove G w c' y j * w j) /
        moveDet G w (levelMove G w c' y)))
    (fun i => ?_) (hs.levelMove_mem hy' hu' hv' hc).2 (hs.sum_levelMove hy' hu' hv')
  conv_lhs => rw [levelMove]
  by_cases hi : i ∈ G
  · simp only [if_pos hi]
    conv_lhs => arg 1; rw [levelMove, if_pos hi]
    ring
  · simp only [if_neg hi]
    conv_lhs => arg 1; rw [levelMove, if_neg hi]
    ring

/-- The moved point depends continuously on the value and the point. -/
theorem continuousOn_levelMove :
    ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => levelMove G w p.1 p.2)
      {p | moveDet G w p.2 ≠ 0} := by
  refine continuousOn_pi.2 fun i => ?_
  by_cases hi : i ∈ G
  all_goals
    simp only [levelMove, hi, if_true, if_false, moveDet]
    exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => hp)

end NormalSurfaces
