/-
The Cauchy transform in the uniform norm.
-/
import Canon.Lemmas.MeasurableRiemannMapping.CauchyTransform

/-!
# The Cauchy transform in the uniform norm

On functions with support in a fixed disc the Cauchy transform is bounded in the uniform norm, and
it does not lose derivatives.

## Main results

* `MeasurableRiemann.norm_cauchyTransform_sub_le`: the bound.
* `MeasurableRiemann.contDiff_cauchyTransform_of_hasCompactSupport`: finitely many derivatives.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ContDiff

noncomputable section

namespace MeasurableRiemann

open StableMappingClass.Moduli

variable {σ τ : ℂ → ℂ} {r C : ℝ}

/-- A continuous function on a disc against the kernel. -/
theorem integrable_div_sub (hσ : Continuous σ) (hs : ∀ x ∉ closedBall 0 r, σ x = 0) (z : ℂ) :
    Integrable fun x => σ x / (z - x) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hσ.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset (s := closedBall 0 r) fun x hx =>
    by_contra fun h => hx (by simp [hs x h])).1 ?_
  refine ((setIntegral_norm_inv_sub_le r z).1.const_mul C).mono'
    (hσ.measurable.div (measurable_id.const_sub z)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx => ?_)
  rw [norm_div, div_eq_mul_inv, ← norm_inv, ← neg_sub, inv_neg, norm_neg]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- **The Cauchy transform in the uniform norm.** -/
theorem norm_cauchyTransform_sub_le (hC : 0 ≤ C) (hσ : Continuous σ) (hτ : Continuous τ)
    (hσs : ∀ x ∉ closedBall 0 r, σ x = 0) (hτs : ∀ x ∉ closedBall 0 r, τ x = 0)
    (h : ∀ x ∈ closedBall 0 r, ‖σ x - τ x‖ ≤ C) (z : ℂ) :
    ‖cauchyTransform σ z - cauchyTransform τ z‖ ≤ π⁻¹ * kernelBound r * C := by
  have hb := setIntegral_norm_inv_sub_le r z
  rw [cauchyTransform_apply, cauchyTransform_apply, ← mul_sub, ← integral_sub
    (integrable_div_sub hσ hσs z) (integrable_div_sub hτ hτs z), norm_mul, norm_inv, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 r) fun x hx => by
    simp [hσs x hx, hτs x hx]]
  refine (norm_integral_le_of_norm_le (hb.1.mul_const C)
    (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx => ?_)).trans ?_
  · rw [← sub_div, norm_div, div_eq_inv_mul, ← norm_inv, ← neg_sub x z, inv_neg, norm_neg]
    exact mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hb.2 hC

/-- The transform of a function of class `Cⁿ` with compact support is of class `Cⁿ`. -/
theorem contDiff_cauchyTransform_of_hasCompactSupport {n : ℕ∞} (hσ : ContDiff ℝ n σ)
    (hc : HasCompactSupport σ) : ContDiff ℝ n (cauchyTransform σ) := by
  convert hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    (locallyIntegrable_inv.smul (π : ℂ)⁻¹) hσ using 1
  funext z
  rw [convolution_def, cauchyTransform, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp [div_eq_mul_inv]
  ring

end MeasurableRiemann
