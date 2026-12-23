/-
The boundary circle of an embedded disk.
-/
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The boundary circle of an embedded disk

The boundary circle of the closed unit disk is run once by `circleMap 0 1 (2 * π * t)` for
`t ∈ [0, 1)`.  A map of the disk that is an immersion along its boundary takes the radius at a
boundary point to a vector that is not tangent to the image of the boundary circle.

## Main results

* `StatementNotions.hasDerivAt_comp_circleMap`: the velocity of the image of the boundary circle.
* `StatementNotions.fderiv_circleMap_ne_smul_deriv`: the image of the radius is not tangent.
-/

open Metric Set Complex
open scoped Real ContDiff

namespace StatementNotions

theorem circleMap_mem_closedBall_one (t : ℝ) : circleMap 0 1 (2 * π * t) ∈ closedBall (0 : ℂ) 1 :=
  circleMap_mem_closedBall 0 zero_le_one _

theorem norm_circleMap_one (t : ℝ) : ‖circleMap 0 1 (2 * π * t)‖ = 1 := by
  simp

theorem circleMap_two_pi_add_one (t : ℝ) :
    circleMap 0 1 (2 * π * (t + 1)) = circleMap 0 1 (2 * π * t) := by
  rw [mul_add, mul_one]
  exact periodic_circleMap 0 1 _

theorem eq_of_circleMap_two_pi_eq {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : circleMap 0 1 (2 * π * s) = circleMap 0 1 (2 * π * t)) : s = t := by
  have hst : |s - t| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  refine mul_left_cancel₀ Real.two_pi_pos.ne' (eq_of_circleMap_eq one_ne_zero ?_ h)
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_lt_of_lt_one_right Real.two_pi_pos hst

theorem contDiff_circleMap_two_pi : ContDiff ℝ ∞ fun t : ℝ => circleMap 0 1 (2 * π * t) :=
  (contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

/-- The velocity of the image of the boundary circle. -/
theorem hasDerivAt_comp_circleMap (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (circleMap 0 1 (2 * π * t)))
      ((2 * π) • fderiv ℝ f (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t) * I)) t := by
  have h := (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
  rw [← map_smul]
  refine ((hf _).hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  simp

/-- The image of the radius at a point of the boundary circle is not tangent to the image of the
circle. -/
theorem fderiv_circleMap_ne_smul_deriv (hf : Differentiable ℝ f) (t r : ℝ)
    (hi : Function.Injective (fderiv ℝ f (circleMap 0 1 (2 * π * t)))) :
    fderiv ℝ f (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t)) ≠
      r • deriv (fun t : ℝ => f (circleMap 0 1 (2 * π * t))) t := by
  rw [(hasDerivAt_comp_circleMap hf t).deriv, smul_smul, ← map_smul]
  intro h
  have h0 : circleMap 0 1 (2 * π * t) ≠ 0 := circleMap_ne_center one_ne_zero
  have h1 : (1 : ℂ) = (r * (2 * π) : ℝ) * I := by
    apply mul_left_cancel₀ h0
    simpa [mul_comm, mul_assoc, mul_left_comm] using hi h
  simpa using congrArg re h1

/-- The image of the boundary circle is immersed. -/
theorem deriv_comp_circleMap_ne_zero (hf : Differentiable ℝ f) (t : ℝ)
    (hi : Function.Injective (fderiv ℝ f (circleMap 0 1 (2 * π * t)))) :
    deriv (fun t : ℝ => f (circleMap 0 1 (2 * π * t))) t ≠ 0 := by
  rw [(hasDerivAt_comp_circleMap hf t).deriv]
  refine smul_ne_zero Real.two_pi_pos.ne' fun h => ?_
  have h := hi (h.trans (map_zero _).symm)
  exact mul_ne_zero (circleMap_ne_center one_ne_zero) I_ne_zero h

end StatementNotions
