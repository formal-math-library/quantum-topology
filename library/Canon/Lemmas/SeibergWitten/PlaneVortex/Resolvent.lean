/-
The resolvent of the Laplacian on Euclidean spaces.
-/
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The resolvent of the Laplacian

For `c > 0` and a smooth function `h` with compact support the equation `c u - Δ u = h` has a
smooth solution that vanishes at infinity.  It is found with the Fourier transform.

## Main results

* `SeibergWitten.PlaneVortex.exists_sub_laplacian_eq`: the solution.
-/

open Filter FourierTransform InnerProductSpace Laplacian SchwartzMap
open scoped ContDiff Real Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {c : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The equation `c u - Δ u = h` for Schwartz functions. -/
theorem exists_smul_sub_laplacian_eq (hc : 0 < c) (h : 𝓢(E, ℂ)) :
    ∃ u : 𝓢(E, ℂ), c • u - Δ u = h := by
  borelize E
  have h1 : (fun ξ : E => (c + (2 * π) ^ 2 * ‖ξ‖ ^ 2)⁻¹).HasTemperateGrowth := by
    have h2 := (Function.HasTemperateGrowth.const (E := E) c⁻¹).mul
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp
        ((2 * π / √c) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
    have h3 : (fun ξ : E => (c + (2 * π) ^ 2 * ‖ξ‖ ^ 2)⁻¹) =
        (fun _ => c⁻¹) * ((fun ξ => (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) ∘
          ((2 * π / √c) • ContinuousLinearMap.id ℝ E)) := by
      funext ξ
      change _ = c⁻¹ * (1 + ‖(2 * π / √c) • ξ‖ ^ 2) ^ (-1 : ℝ)
      rw [Real.rpow_neg_one, ← mul_inv, norm_smul, mul_pow ‖_‖, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hc.le]
      field_simp
    rw [h3]
    exact h2
  have h2 : (fun ξ : E => ‖ξ‖ ^ 2).HasTemperateGrowth := Function.hasTemperateGrowth_norm_sq E
  refine ⟨fourierMultiplierCLM ℂ (fun ξ : E => (c + (2 * π) ^ 2 * ‖ξ‖ ^ 2)⁻¹) h, ?_⟩
  rw [laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_fourierMultiplierCLM_apply h2 h1,
    neg_smul, sub_neg_eq_add, fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    ← FourierTransform.fourierInv_smul, ← FourierTransform.fourierInv_smul,
    ← FourierTransform.fourierInv_add]
  have h3 : c • smulLeftCLM ℂ (fun ξ : E => (c + (2 * π) ^ 2 * ‖ξ‖ ^ 2)⁻¹) (𝓕 h) +
      (2 * π) ^ 2 • smulLeftCLM ℂ ((fun ξ : E => ‖ξ‖ ^ 2) *
        fun ξ : E => (c + (2 * π) ^ 2 * ‖ξ‖ ^ 2)⁻¹) (𝓕 h) = 𝓕 h := by
    ext ξ
    rw [add_apply, smul_apply, smul_apply, smulLeftCLM_apply_apply h1,
      smulLeftCLM_apply_apply (h2.mul h1), Pi.mul_apply, smul_smul, smul_smul, ← add_smul,
      ← mul_assoc, ← add_mul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [h3, fourierInv_fourier_eq]

/-- **The equation `c u - Δ u = h`** has a smooth solution that vanishes at infinity, for smooth `h`
with compact support. -/
theorem exists_sub_laplacian_eq (hc : 0 < c) {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ Tendsto u (cocompact E) (𝓝 0) ∧ ∀ z, c * u z - Δ u z = h z := by
  obtain ⟨u, hu⟩ := exists_smul_sub_laplacian_eq hc
    ((hs.comp_left (g := ((↑) : ℝ → ℂ)) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh))
  refine ⟨fun z => (u z).re, Complex.reCLM.contDiff.comp u.smooth', ?_, fun z => ?_⟩
  · exact (Complex.continuous_re.tendsto' 0 0 rfl).comp (zero_at_infty u)
  · have h1 : Δ (fun z => (u z).re) z = (Δ u z).re := by
      rw [laplacian_apply]
      exact ((u.smooth 2).contDiffAt (x := z)).laplacian_CLM_comp_left (l := Complex.reCLM)
    have h2 : (c • u z - Δ u z).re = (h z : ℂ).re := by
      rw [← smul_apply, ← sub_apply, hu]
      rfl
    rw [h1]
    simpa using h2

end SeibergWitten.PlaneVortex
