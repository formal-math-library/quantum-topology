/-
Zeros of families of functions with a common differential of trivial kernel are isolated.
-/
import Canon.Lemmas.SU2Rep.SliceFrame
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolated zeros, uniformly in a parameter

Let `h w` be functions of a real parameter `t` and of a vector `v` of a finite-dimensional space
that vanish for `v = 0`.  If no vector but `0` is killed by all their derivatives in `v` at
`(t₀, 0)`, then near `(t₀, 0)` the functions have no common zeros but those with `v = 0`.

## Main results

* `ComparisonTheorems.Walker.eventually_eq_zero_of_fderiv`
-/

open Topology Filter

namespace ComparisonTheorems.Walker

/-- If functions `h w` of a parameter `t` and a vector `v` vanish for `v = 0`, and their derivatives
in `v` at `(t₀, 0)` have no common zero but `0`, then all their common zeros near `(t₀, 0)` have
`v = 0`. -/
theorem eventually_eq_zero_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Type*} {h : W → ℝ × E → ℝ} {t₀ : ℝ}
    (hd : ∀ w, ContDiffAt ℝ 1 (h w) (t₀, 0)) (h0 : ∀ w t, h w (t, 0) = 0)
    (hinj : ∀ v : E, (∀ w, fderiv ℝ (h w) (t₀, 0) (0, v) = 0) → v = 0) :
    ∀ᶠ z : ℝ × E in 𝓝 (t₀, 0), (∀ w, h w z = 0) → z.2 = 0 := by
  obtain ⟨w, hw⟩ := SU2Rep.exists_fin_forall_eq_zero (fun w : W =>
    ((fderiv ℝ (h w) (t₀, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap)
    fun v hv => hinj v hv
  let H : ℝ × E → Fin (Module.finrank ℝ E) → ℝ := fun z j => h (w j) z
  let H' : ℝ × E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ :=
    ContinuousLinearMap.pi fun j => fderiv ℝ (h (w j)) (t₀, 0)
  have hs : HasStrictFDerivAt H H' (t₀, 0) :=
    hasStrictFDerivAt_pi.2 fun j => (hd (w j)).hasStrictFDerivAt (by simp)
  let L : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ := H'.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hL : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hw v fun j => congrFun hv j
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.exists_antilipschitzWith hL
  have htend : Tendsto (fun z : ℝ × E => (z, (z.1, (0 : E)))) (𝓝 (t₀, 0))
      (𝓝 ((t₀, 0), (t₀, 0))) :=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).tendsto' _ _ rfl
  have hK' : (0 : ℝ) < (2 * K)⁻¹ := by positivity
  filter_upwards [(hs.isLittleO.comp_tendsto htend).def hK'] with z hz hzero
  have e : z - (z.1, (0 : E)) = (0, z.2) := by ext <;> simp
  have e1 : H z = 0 := funext fun j => hzero (w j)
  have e2 : H (z.1, 0) = 0 := funext fun j => h0 (w j) z.1
  simp only [Function.comp_apply, e, e1, e2, sub_zero, zero_sub, norm_neg] at hz
  have h1 : ‖z.2‖ ≤ K * ‖L z.2‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist z.2 0
  have h2 : ‖L z.2‖ ≤ (2 * K : ℝ)⁻¹ * ‖z.2‖ := by
    refine hz.trans_eq ?_
    simp [Prod.norm_def]
  have h3 : ‖z.2‖ ≤ ‖z.2‖ / 2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 K.coe_nonneg).trans_eq ?_)
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  exact norm_le_zero_iff.1 (by linarith)

end ComparisonTheorems.Walker
