/-
Functions that increase along the field of a saddle.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Functions at a saddle

At the saddle `(w, -2 y)` of `ℂ × ℝ` we find functions with small support that increase along the
field nearly as fast as the distance from the origin.

## Main definitions

* `SeibergWitten.HeegaardPlug.smoothNorm`: a smooth approximation of the norm.

## Main results

* `SeibergWitten.HeegaardPlug.exists_saddle`.
-/

open Metric Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-- A smooth approximation of the norm. -/
def smoothNorm (δ : ℝ) (w : E) : ℝ := √(‖w‖ ^ 2 + δ ^ 2)

variable {δ : ℝ} (hδ : 0 < δ) (w : E)

/-- The approximation is at least the norm. -/
theorem norm_le_smoothNorm : ‖w‖ ≤ smoothNorm δ w :=
  (Real.le_sqrt (norm_nonneg w) (by positivity)).2 (by linarith [sq_nonneg δ])

include hδ

/-- The approximation is at least `δ`. -/
theorem le_smoothNorm : δ ≤ smoothNorm δ w :=
  (Real.le_sqrt hδ.le (by positivity)).2 (by linarith [sq_nonneg ‖w‖])

/-- The approximation exceeds the norm by at most `δ`. -/
theorem smoothNorm_le : smoothNorm δ w ≤ ‖w‖ + δ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg w]⟩

/-- The radial derivative of the approximation is nearly the norm. -/
theorem sub_le_norm_sq_div : ‖w‖ - δ ≤ ‖w‖ ^ 2 / smoothNorm δ w := by
  have h1 := le_smoothNorm hδ w
  have h2 := norm_le_smoothNorm (δ := δ) w
  have h3 : smoothNorm δ w ^ 2 = ‖w‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (hδ.trans_le h1)]
  nlinarith

/-- The derivative of a smooth approximation of the norm. -/
theorem hasFDerivAt_smoothNorm [InnerProductSpace ℝ E] :
    HasFDerivAt (smoothNorm δ) ((smoothNorm δ w)⁻¹ • innerSL ℝ w) w := by
  have h1 : 0 < ‖w‖ ^ 2 + δ ^ 2 := by positivity
  refine (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const (δ ^ 2)).sqrt h1.ne').congr_fderiv ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smoothNorm]
  congr 1
  field_simp
  norm_num

end Norm

/-- There is a function with small support that increases along the saddle field `(w, -2 y)`, nearly
as fast as the norm of the point. Its derivative is bounded by a constant that does not depend on
the error. -/
theorem exists_saddle : ∃ B : ℝ, ∀ δ > 0, ∃ φ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ p ∉ closedBall (0 : ℂ × ℝ) (1 / 2), φ p = 0) ∧ (∀ p v, |fderiv ℝ φ p v| ≤ B * ‖v‖) ∧
      ∀ p ∈ ball (0 : ℂ × ℝ) (1 / 4), max 0 (‖p‖ - δ) ≤ fderiv ℝ φ p (p.1, -2 * p.2) := by
  let χ : ContDiffBump (0 : ℂ × ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨B, hB⟩ := (continuous_norm.smul (hχ.continuous_fderiv
    (by simp))).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ).smul_left
  refine ⟨2 + B, fun δ hδ => ?_⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, 3 * d = δ := ⟨δ / 3, by positivity, by ring⟩
  set n : ℂ × ℝ → ℝ := fun p => smoothNorm d p.1 - smoothNorm d p.2
  have h1 (p v : ℂ × ℝ) : fderiv ℝ (fun p => χ p * n p) p v =
      χ p * (⟪p.1, v.1⟫ / smoothNorm d p.1 - ⟪p.2, v.2⟫ / smoothNorm d p.2) +
        n p * fderiv ℝ χ p v := by
    have h2 := (((hasFDerivAt_smoothNorm hd p.1).comp p hasFDerivAt_fst).sub
      ((hasFDerivAt_smoothNorm hd p.2).comp p hasFDerivAt_snd))
    have h3 := ((hχ.differentiable (by simp) p).hasFDerivAt.fun_mul h2).fderiv
    refine (congrArg (fun A => A v) h3).trans ?_
    rw [div_eq_inv_mul ⟪p.1, v.1⟫, div_eq_inv_mul ⟪p.2, v.2⟫]
    rfl
  have h2 (p : ℂ × ℝ) : |n p| ≤ ‖p‖ := by
    rw [abs_le]
    constructor
    · linarith [le_smoothNorm hd p.1, smoothNorm_le hd p.2, norm_snd_le p]
    · linarith [le_smoothNorm hd p.2, smoothNorm_le hd p.1, norm_fst_le p]
  have h3 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w v : E) :
      |⟪w, v⟫ / smoothNorm d w| ≤ ‖v‖ := by
    have h4 := hd.trans_le (le_smoothNorm hd w)
    rw [abs_div, abs_of_pos h4, div_le_iff₀ h4]
    refine (abs_real_inner_le_norm w v).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_smoothNorm w) (norm_nonneg v)
  refine ⟨fun p => χ p * n p, ?_, fun p hp => ?_, fun p v => ?_, fun p hp => ?_⟩
  · refine hχ.mul (ContDiff.sub ?_ ?_)
    exacts [((contDiff_fst.norm_sq ℝ).add contDiff_const).sqrt fun p => by positivity,
      ((contDiff_snd.norm_sq ℝ).add contDiff_const).sqrt fun p => by positivity]
  · have h4 : p ∉ Function.support χ := by
      rw [χ.support_eq]
      exact fun h => hp (ball_subset_closedBall h)
    exact mul_eq_zero_of_left (Function.notMem_support.1 h4) _
  · have h4 := hB p
    have h5 : |n p * fderiv ℝ χ p v| ≤ B * ‖v‖ := by
      rw [abs_mul]
      refine (mul_le_mul (h2 p) ((fderiv ℝ χ p).le_opNorm v) (abs_nonneg _)
        (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
      refine le_of_eq_of_le ?_ h4
      rw [Pi.smul_apply', norm_smul, norm_norm]
    have h6 : |χ p * (⟪p.1, v.1⟫ / smoothNorm d p.1 - ⟪p.2, v.2⟫ / smoothNorm d p.2)| ≤
        1 * (‖v‖ + ‖v‖) := by
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact mul_le_mul χ.le_one ((abs_sub _ _).trans (add_le_add ((h3 _ _).trans (norm_fst_le v))
        ((h3 _ _).trans (norm_snd_le v)))) (abs_nonneg _) zero_le_one
    rw [h1]
    exact ((abs_add_le _ _).trans (add_le_add h6 h5)).trans_eq (by ring)
  · have h4 := χ.eventuallyEq_one_of_mem_ball hp
    have h5 : fderiv ℝ (fun p => χ p * n p) p (p.1, -2 * p.2) =
        ‖p.1‖ ^ 2 / smoothNorm d p.1 + 2 * (‖p.2‖ ^ 2 / smoothNorm d p.2) := by
      have h6 : ⟪p.2, -2 * p.2⟫ = -2 * ‖p.2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right]
        rfl
      rw [h1, h4.fderiv_eq, h4.self_of_nhds, h6, real_inner_self_eq_norm_sq]
      simp
      ring
    have h6 := sub_le_norm_sq_div hd p.1
    have h7 := sub_le_norm_sq_div hd p.2
    have h8 : 0 ≤ ‖p.1‖ ^ 2 / smoothNorm d p.1 := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have h9 : 0 ≤ ‖p.2‖ ^ 2 / smoothNorm d p.2 := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    rw [h5]
    refine max_le (by positivity) ?_
    have h10 : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    linarith

end SeibergWitten.HeegaardPlug
