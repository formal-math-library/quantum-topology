/-
A smooth family of immersions of the plane, starting at the identity, that is not a family of
injective maps.
-/
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The spiral family of immersions of the plane

The maps `Φ u z = (exp (2 π i u z) - 1) / (2 π i u)`, extended by the identity at `u = 0`, depend
smoothly on `u` and `z` and are immersions of the plane, and `Φ 1` has period `1`.

* `Skein.spiralPush`: the family.
* `Skein.contDiff_spiralPush`, `Skein.spiralPush_zero`, `Skein.injective_mfderiv_spiralPush`,
  `Skein.not_injective_spiralPush_one`: its properties.
-/

open scoped Manifold ContDiff
open Complex

noncomputable section

namespace Skein

/-- The family `Φ u z = (exp (2 π i u z) - 1) / (2 π i u)`, with `Φ 0 z = z`. -/
def spiralPush (u : ℝ) (z : ℂ) : ℂ :=
  z * Hyperbolic.expSlope (2 * Real.pi * I * u * z)

/-- The family is smooth in both variables together. -/
theorem contDiff_spiralPush : ContDiff ℝ ∞ (Function.uncurry spiralPush) := by
  have h : ContDiff ℝ ∞ Hyperbolic.expSlope :=
    (Hyperbolic.differentiable_expSlope.contDiff : ContDiff ℂ ∞ _).restrict_scalars ℝ
  exact contDiff_snd.mul (h.comp
    ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_snd))

/-- The family starts at the identity. -/
theorem spiralPush_zero (z : ℂ) : spiralPush 0 z = z := by
  simp [spiralPush, Hyperbolic.expSlope_zero]

/-- The complex derivative of `Φ u` at `z` is `exp (2 π i u z)`. -/
theorem hasDerivAt_spiralPush (u : ℝ) (z : ℂ) :
    HasDerivAt (spiralPush u) (Complex.exp (2 * Real.pi * I * u * z)) z := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h : spiralPush 0 = id := funext spiralPush_zero
    simpa [h] using hasDerivAt_id z
  · set a : ℂ := 2 * Real.pi * I * u
    have ha : a ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hu)
    have h : spiralPush u = fun w => (Complex.exp (a * w) - 1) / a := funext fun w => by
      rw [eq_div_iff ha, ← Hyperbolic.mul_expSlope]
      show w * Hyperbolic.expSlope (a * w) * a = _
      ring
    rw [h]
    have h1 : HasDerivAt (fun w => (Complex.exp (a * w) - 1) / a)
        (Complex.exp (a * z) * (a * 1) / a) z :=
      (((hasDerivAt_id z).const_mul a).cexp.sub_const 1).div_const a
    exact h1.congr_deriv (by field_simp)

/-- Every map of the family is an immersion. -/
theorem injective_mfderiv_spiralPush (u : ℝ) (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (spiralPush u) z) := by
  rw [mfderiv_eq_fderiv,
    ((hasDerivAt_spiralPush u z).hasFDerivAt.restrictScalars ℝ).fderiv]
  exact mul_left_injective₀ (Complex.exp_ne_zero _)

/-- The map at time `1` has period `1`, so it is not injective. -/
theorem not_injective_spiralPush_one : ¬ Function.Injective (spiralPush 1) := by
  intro h
  have h1 : spiralPush 1 1 = spiralPush 1 0 := by
    have h2 := Hyperbolic.mul_expSlope (2 * Real.pi * I : ℂ)
    rw [Complex.exp_two_pi_mul_I, sub_self, mul_eq_zero] at h2
    simp [spiralPush, h2.resolve_left Complex.two_pi_I_ne_zero]
  exact one_ne_zero (h h1)

end Skein
