/-
The sign of the variable in the series of the non-perturbative kernels.
-/
import Canon.Lemmas.AdditionalLemmas.AiryCorrection
import Canon.Lemmas.AdditionalLemmas.TopologicalRecursion.EvalNeg
import Canon.Lemmas.FurtherNotions.ArctanSegment.Kernel

/-!
# The kernel near a ramification point

In Airy's equation `ħ² ψ'' = x ψ` the first correction to `x^(-1/4) exp (S / ħ)`, with
`S = 2/3 x^(3/2)`, is `5/72 ħ / S` (`AdditionalLemmas.AiryCorrection.isBigO_defect_iff`).  The
non-perturbative kernel of a spectral curve has the same first correction where its end point comes
near a ramification point.  This fixes the sign of `ħ` in its series.

## Main results

* `TopologicalRecursion.exists_coeff_one_kernel_eq`: the first coefficient on a curve of genus zero.
* `TopologicalRecursion.exists_tendsto_coeff_one_kernel`: its limit is that of Airy's equation.
-/

open Canon.Models.RiemannSphereOnePoint AdditionalLemmas.TopologicalRecursion FurtherTheory
  FurtherNotions.ArctanSegment Filter Set Topology
open scoped Manifold

noncomputable section

namespace TopologicalRecursion

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The first coefficient of the kernel on the curve with `u = i arctan s²` and `v = -2i arctan s`,
for a path on which `s` runs from `a` to `b`. -/
theorem exists_coeff_one_kernel_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ħ : ℂ) :
    ∃ hv, PowerSeries.coeff 1 (nonperturbativeKernel ArctanCurve.curve (vA := ![]) (vB := ![])
      (γ := ![segment a b]) (v := ![branch a b]) (fun i => i.elim0) hv 0 0 ħ).2 =
        -(((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 24 +
          (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) := by
  refine ⟨fun k => by rw [Subsingleton.elim k 0]; exact isLogBranch_segment a b, ?_⟩
  rw [nonperturbativeKernel_eq _ _ _ _ _ _ (ArctanCurve.isPeriodData ![] 0)]
  simp only [thetaMean_of_genus_zero, chainSeries_sumElim, chainSeries_of_isEmpty]
  rw [map_one, inv_one, mul_one, coeff_evalNegHom, pow_one, neg_one_mul]
  exact congrArg _ (coeff_one_chainSeries_eq ha hb)

/-- **The kernel has the first correction of Airy's equation** where its end point `b` comes near
the ramification point `0`.  There the integral of `(v - v(0)) du` from `0` to `b` takes the place
of `S`, and the correction is `5/72 ħ / S`. -/
theorem exists_tendsto_coeff_one_kernel {a : ℝ} (ha : 0 < a) (ħ : ℂ) :
    ∃ (h : ∀ i, IsLogBranch ArctanCurve.ℓ (ArctanCurve.noCycles i) (![] i) ∧
        IsLogBranch ArctanCurve.ℓ (ArctanCurve.noCycles i) (![] i))
      (hv : ∀ b k, IsLogBranch ArctanCurve.ℓ (![segment a b] k) (![branch a b] k)),
      Tendsto (fun b : ℝ => PowerSeries.coeff 1
        (nonperturbativeKernel ArctanCurve.curve h (hv b) 0 0 ħ).2 *
          ∫ t in (0 : ℝ)..1, (ArctanCurve.branch b t - ArctanCurve.branch b 0) *
            formAlong ArctanCurve.curve.du (ArctanCurve.path b) t) (𝓝[>] 0) (𝓝 (5 / 72)) := by
  refine ⟨fun i => i.elim0,
    fun b k => by rw [Subsingleton.elim k 0]; exact isLogBranch_segment a b, ?_⟩
  have h : Tendsto (fun b : ℝ => -(((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 24 +
      (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96) * b ^ 3) (𝓝[>] 0)
        (𝓝 (5 / 96)) := by
    refine ((Continuous.tendsto' (f := fun b : ℝ => -(((a⁻¹ * b - 1) ^ 3 -
      ((b - a) * b) ^ 3) / 24 + (a⁻¹ ^ 3 * b ^ 3 - 1 + (a⁻¹ * b ^ 3 - b ^ 2) -
        (b ^ 3 - a ^ 3) * b ^ 3 - (b - a) * b ^ 3) / 96)) (by fun_prop) 0 (5 / 96)
          (by norm_num)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    field_simp
  have h1 := AdditionalLemmas.AiryCorrection.tendsto_mul_integral h
  rw [show ((5 / 96 * (4 / 3) : ℝ) : ℂ) = 5 / 72 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  obtain ⟨hv, h2⟩ := exists_coeff_one_kernel_eq ha hb ħ
  rw [h2, Complex.ofReal_neg]

end TopologicalRecursion

end
