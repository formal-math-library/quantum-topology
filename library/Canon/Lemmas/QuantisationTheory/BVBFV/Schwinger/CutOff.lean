/-
The Schwinger representation of a negative power, cut off at both ends.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Schwinger representation, cut off

For `0 < p` and `r ≠ 0` one has `∫ s in (0, ∞), s ^ (p - 1) exp (-r² s) = Γ p (1 / r²) ^ p`.
Cutting the integral to `[δ, 1/δ]` multiplies this value by a number in `[0, 1]` tending to one
as `δ` tends to zero from above.  This is the regularisation of an edge of a seam cluster.

## Main definitions

* `QuantisationTheory.BVBFV.Schwinger.kernel p r s`: the integrand.
* `QuantisationTheory.BVBFV.Schwinger.cutOff p δ r`: the fraction kept by the cut to `[δ, 1/δ]`.

## Main results

* `QuantisationTheory.BVBFV.Schwinger.cutOff_mul`: the cut integral.
* `QuantisationTheory.BVBFV.Schwinger.cutOff_mem_Icc`: the fraction lies in `[0, 1]`.
* `QuantisationTheory.BVBFV.Schwinger.tendsto_cutOff`: it tends to one.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.Schwinger

/-- The integrand of the Schwinger representation of `(1 / r²) ^ p`. -/
def kernel (p r s : ℝ) : ℝ :=
  s ^ (p - 1) * Real.exp (-(r ^ 2 * s))

/-- The fraction of the Schwinger integral lying in `[δ, 1/δ]`. -/
def cutOff (p δ r : ℝ) : ℝ :=
  (∫ s in Icc δ δ⁻¹, kernel p r s) / ∫ s in Ioi 0, kernel p r s

theorem kernel_nonneg {p r s : ℝ} (hs : 0 < s) : 0 ≤ kernel p r s :=
  mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le

/-- The Schwinger representation. -/
theorem integral_kernel {p r : ℝ} (hp : 0 < p) (hr : r ≠ 0) :
    ∫ s in Ioi 0, kernel p r s = (1 / r ^ 2) ^ p * Real.Gamma p :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by positivity)

theorem integral_kernel_pos {p r : ℝ} (hp : 0 < p) (hr : r ≠ 0) :
    0 < ∫ s in Ioi 0, kernel p r s := by
  have h : 0 < 1 / r ^ 2 := by positivity
  rw [integral_kernel hp hr]
  exact mul_pos (Real.rpow_pos_of_pos h _) (Real.Gamma_pos_of_pos hp)

theorem integrableOn_kernel {p r : ℝ} (hp : 0 < p) (hr : r ≠ 0) :
    IntegrableOn (kernel p r) (Ioi 0) :=
  by_contra fun h => (integral_kernel_pos hp hr).ne' (integral_undef h)

/-- The cut integral is the fraction times the whole. -/
theorem cutOff_mul {p r : ℝ} (hp : 0 < p) (hr : r ≠ 0) (δ : ℝ) :
    cutOff p δ r * ((1 / r ^ 2) ^ p * Real.Gamma p) = ∫ s in Icc δ δ⁻¹, kernel p r s := by
  rw [← integral_kernel hp hr, cutOff, div_mul_cancel₀ _ (integral_kernel_pos hp hr).ne']

/-- The fraction lies in `[0, 1]`. -/
theorem cutOff_mem_Icc {p δ : ℝ} (hδ : 0 < δ) (r : ℝ) : cutOff p δ r ∈ Icc (0 : ℝ) 1 := by
  have hsub : Icc δ δ⁻¹ ⊆ Ioi (0 : ℝ) := fun s hs => hδ.trans_le hs.1
  have hall : 0 ≤ ∫ s in Ioi 0, kernel p r s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => kernel_nonneg hs
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Icc
    fun s hs => kernel_nonneg (hsub hs)) hall, ?_⟩
  by_cases hi : IntegrableOn (kernel p r) (Ioi 0)
  · refine div_le_one_of_le₀ (setIntegral_mono_set hi ?_ hsub.eventuallyLE) hall
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => kernel_nonneg hs
  · simp [cutOff, integral_undef hi]

/-- The fraction tends to one. -/
theorem tendsto_cutOff {p r : ℝ} (hp : 0 < p) (hr : r ≠ 0) :
    Tendsto (fun δ => cutOff p δ r) (𝓝[>] 0) (𝓝 1) := by
  have hI := integral_kernel_pos hp hr
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] 0) fun δ : ℝ => Icc δ δ⁻¹ :=
    ((aecover_Ioi_of_Ici (tendsto_id.mono_left nhdsWithin_le_nhds)).inter
      (aecover_Iic tendsto_inv_nhdsGT_zero))
  have h := hc.integral_tendsto_of_countably_generated (integrableOn_kernel hp hr)
  have heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ s in Icc δ δ⁻¹, kernel p r s ∂(volume.restrict (Ioi 0))) /
        (∫ s in Ioi 0, kernel p r s) = cutOff p δ r := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [cutOff, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 (show Icc δ δ⁻¹ ⊆ Ioi 0 from fun s hs => hδ.trans_le hs.1)]
  simpa [div_self hI.ne'] using (h.div_const _).congr' heq

theorem measurable_kernel (p : ℝ) : Measurable fun z : ℝ × ℝ => kernel p z.1 z.2 := by
  unfold kernel
  fun_prop

/-- The fraction is measurable in `r`. -/
theorem measurable_cutOff (p δ : ℝ) : Measurable (cutOff p δ) :=
  ((measurable_kernel p).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc δ δ⁻¹))).measurable.div
    ((measurable_kernel p).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable

end QuantisationTheory.BVBFV.Schwinger
