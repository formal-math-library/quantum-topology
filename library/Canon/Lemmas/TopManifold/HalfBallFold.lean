/-
The closed unit ball folded onto a closed half-ball along the coordinate of index zero.
-/
import Canon.Lemmas.TopManifold.HalfSpaceChart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Folding the ball onto a half-ball

For a sign `σ` the closed unit ball of `ℝⁿ` is carried onto the half-ball `σ y₀ ≤ 0` by moving
every point affinely along its vertical segment.  The hemisphere `σ y₀ ≤ 0` is fixed and the
hemisphere `σ y₀ ≥ 0` is projected onto the flat face.

## Main results

* `TopManifold.halfBallFold`: the homeomorphism.
* `TopManifold.halfBallFold_of_norm_eq_one`, `TopManifold.halfBallFold_apply_zero_eq_zero_iff`,
  `TopManifold.norm_halfBallFold_eq_one_iff`: what becomes of the sphere.

This file contains lemmas and auxiliary definitions for them only.
-/

open Set Metric

noncomputable section

namespace TopManifold

variable {n : ℕ} [NeZero n]

/-- Half the length of the vertical segment of the ball through a point. -/
def verticalRadius (y : EuclideanSpace ℝ (Fin n)) : ℝ := √(1 - (‖y‖ ^ 2 - y 0 ^ 2))

/-- Replacing the coordinate of index `0` keeps the square of the norm of the others. -/
theorem norm_setZeroth_sq_sub (y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ‖setZeroth y c‖ ^ 2 - c ^ 2 = ‖y‖ ^ 2 - y 0 ^ 2 := by
  rw [setZeroth, norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs, starRingEnd_apply,
    star_trivial]
  ring

/-- Vertical segments do not depend on the coordinate of index `0`. -/
theorem verticalRadius_setZeroth (y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    verticalRadius (setZeroth y c) = verticalRadius y := by
  rw [verticalRadius, setZeroth_apply_zero, norm_setZeroth_sq_sub, verticalRadius]

/-- The vertical radius is continuous. -/
theorem continuous_verticalRadius : Continuous (verticalRadius (n := n)) := by
  unfold verticalRadius
  fun_prop

/-- The square of the norm in terms of the vertical radius. -/
theorem norm_le_one_iff (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ 1 ↔ 0 ≤ 1 - (‖y‖ ^ 2 - y 0 ^ 2) ∧ |y 0| ≤ verticalRadius y := by
  constructor
  · intro h
    have h2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) h
    refine ⟨by nlinarith [sq_nonneg (y 0)], ?_⟩
    rw [verticalRadius, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  · rintro ⟨h0, h⟩
    rw [verticalRadius, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff h0] at h
    nlinarith [norm_nonneg y]

/-- The points of the sphere are the ends of the vertical segments. -/
theorem norm_eq_one_iff {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    ‖y‖ = 1 ↔ |y 0| = verticalRadius y := by
  obtain ⟨h0, -⟩ := (norm_le_one_iff y).1 hy
  rw [verticalRadius, ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (sq_nonneg _) h0]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    nlinarith [norm_nonneg y]

variable {σ : ℝ}

/-- A signed coordinate of modulus at most the radius. -/
theorem mul_mem_Icc (hσ : σ * σ = 1) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    σ * y 0 ∈ Icc (-verticalRadius y) (verticalRadius y) := by
  have h := ((norm_le_one_iff y).1 hy).2
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> rw [mem_Icc] <;>
    constructor <;> linarith [abs_le.1 h]

/-- **The fold of the ball onto the half-ball `σ y₀ ≤ 0`.** -/
def halfBallFold (hσ : σ * σ = 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      {z : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
        σ * (z : EuclideanSpace ℝ (Fin n)) 0 ≤ 0} where
  toFun y := by
    refine ⟨⟨setZeroth y.1 ((y.1 0 - σ * verticalRadius y.1) / 2), ?_⟩, ?_⟩
    · obtain ⟨h0, h⟩ := (norm_le_one_iff y.1).1 (mem_closedBall_zero_iff.1 y.2)
      have hm := mul_mem_Icc hσ (mem_closedBall_zero_iff.1 y.2)
      have hr := verticalRadius_setZeroth y.1 ((y.1 0 - σ * verticalRadius y.1) / 2)
      rw [mem_closedBall_zero_iff, norm_le_one_iff, hr, setZeroth_apply_zero]
      refine ⟨?_, abs_le.2 ?_⟩
      · rw [norm_setZeroth_sq_sub]
        exact h0
      · rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;>
          constructor <;> linarith [hm.1, hm.2]
    · show σ * setZeroth y.1 _ 0 ≤ 0
      rw [setZeroth_apply_zero]
      have hm := mul_mem_Icc hσ (mem_closedBall_zero_iff.1 y.2)
      rw [show σ * ((y.1 0 - σ * verticalRadius y.1) / 2) =
        (σ * y.1 0 - σ * σ * verticalRadius y.1) / 2 by ring, hσ]
      linarith [hm.2]
  invFun z := by
    refine ⟨setZeroth z.1.1 (2 * z.1.1 0 + σ * verticalRadius z.1.1), ?_⟩
    have hm := mul_mem_Icc hσ (mem_closedBall_zero_iff.1 z.1.2)
    have hz : σ * z.1.1 0 ≤ 0 := z.2
    obtain ⟨h0, -⟩ := (norm_le_one_iff z.1.1).1 (mem_closedBall_zero_iff.1 z.1.2)
    rw [mem_closedBall_zero_iff, norm_le_one_iff, verticalRadius_setZeroth, setZeroth_apply_zero]
    refine ⟨?_, abs_le.2 ?_⟩
    · rw [norm_setZeroth_sq_sub]
      exact h0
    · rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;>
        constructor <;> linarith [hm.1, hm.2]
  left_inv y := Subtype.ext (by
    simp only [setZeroth_setZeroth, setZeroth_apply_zero, verticalRadius_setZeroth]
    exact (congrArg (setZeroth y.1) (by ring)).trans (setZeroth_self y.1))
  right_inv z := Subtype.ext (Subtype.ext (by
    simp only [setZeroth_setZeroth, setZeroth_apply_zero, verticalRadius_setZeroth]
    exact (congrArg (setZeroth z.1.1) (by ring)).trans (setZeroth_self z.1.1)))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_setZeroth.comp (continuous_subtype_val.prodMk
      (by have := continuous_verticalRadius (n := n); fun_prop))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_setZeroth.comp ((continuous_subtype_val.comp continuous_subtype_val).prodMk
      (by have := continuous_verticalRadius (n := n); fun_prop))

/-- The fold in coordinates. -/
theorem coe_halfBallFold (hσ : σ * σ = 1) (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((halfBallFold hσ y).1 : EuclideanSpace ℝ (Fin n)) =
      setZeroth y.1 ((y.1 0 - σ * verticalRadius y.1) / 2) :=
  rfl

/-- The fold changes only the coordinate of index `0`. -/
theorem halfBallFold_apply_of_ne (hσ : σ * σ = 1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) {i : Fin n} (hi : i ≠ 0) :
    ((halfBallFold hσ y).1 : EuclideanSpace ℝ (Fin n)) i = y.1 i :=
  setZeroth_apply_of_ne _ _ hi

/-- The hemisphere `σ y₀ ≤ 0` is fixed. -/
theorem halfBallFold_of_norm_eq_one (hσ : σ * σ = 1)
    {y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1) (h : σ * y.1 0 ≤ 0) :
    (halfBallFold hσ y).1 = y := by
  refine Subtype.ext ?_
  have he := (norm_eq_one_iff hy.le).1 hy
  rw [coe_halfBallFold]
  refine (congrArg (setZeroth y.1) ?_).trans (setZeroth_self y.1)
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · rw [abs_of_nonpos (by linarith)] at he
    linarith
  · rw [abs_of_nonneg (by linarith)] at he
    linarith

/-- The flat face comes from the hemisphere `σ y₀ ≥ 0`. -/
theorem halfBallFold_apply_zero_eq_zero_iff (hσ : σ * σ = 1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((halfBallFold hσ y).1 : EuclideanSpace ℝ (Fin n)) 0 = 0 ↔
      ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 ∧ 0 ≤ σ * y.1 0 := by
  have hy := mem_closedBall_zero_iff.1 y.2
  have hr : 0 ≤ verticalRadius y.1 := Real.sqrt_nonneg _
  rw [coe_halfBallFold, setZeroth_apply_zero, norm_eq_one_iff hy]
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · constructor
    · intro h
      exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith, by linarith⟩
    · rintro ⟨h, h0⟩
      rw [abs_of_nonneg (by linarith)] at h
      linarith
  · constructor
    · intro h
      exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith, by linarith⟩
    · rintro ⟨h, h0⟩
      rw [abs_of_nonpos (by linarith)] at h
      linarith

/-- The sphere part of the half-ball comes from the hemisphere `σ y₀ ≤ 0`. -/
theorem norm_halfBallFold_eq_one_iff (hσ : σ * σ = 1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖((halfBallFold hσ y).1 : EuclideanSpace ℝ (Fin n))‖ = 1 ↔
      ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 ∧ σ * y.1 0 ≤ 0 := by
  have hm := mul_mem_Icc hσ (mem_closedBall_zero_iff.1 y.2)
  have hr : 0 ≤ verticalRadius y.1 := Real.sqrt_nonneg _
  refine ⟨fun h => ?_, fun ⟨h, h0⟩ => by rw [halfBallFold_of_norm_eq_one hσ h h0]; exact h⟩
  rw [norm_eq_one_iff h.le, coe_halfBallFold, setZeroth_apply_zero, verticalRadius_setZeroth] at h
  rw [norm_eq_one_iff (mem_closedBall_zero_iff.1 y.2)]
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · rw [abs_of_nonpos (by linarith [hm.2])] at h
    exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith, by linarith⟩
  · rw [abs_of_nonneg (by linarith [hm.2])] at h
    exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith, by linarith⟩

end TopManifold
