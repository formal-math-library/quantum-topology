/-
Angle functions of curves in the unit circle.
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angle functions of curves in the unit circle

## Main results

* `Manifold.exists_angle_of_norm_eq_one`
-/

open scoped ContDiff Real
open MeasureTheory

noncomputable section

namespace Manifold

/-- A continuously differentiable curve `g` in the unit circle of `ℂ` has a continuous angle
function `Θ`, with `g t = exp (2 π i Θ t)`, whose increments are
`(1 / 2π) ∫ Im (conj g · g')`. -/
theorem exists_angle_of_norm_eq_one {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (h1 : ∀ t, ‖g t‖ = 1) :
    ∃ Θ : ℝ → ℝ, Continuous Θ ∧ (∀ t, g t = Complex.exp (2 * π * Θ t * Complex.I)) ∧
      ∀ a b, Θ b - Θ a = (2 * π)⁻¹ * ∫ t in a..b, (starRingEnd ℂ (g t) * deriv g t).im := by
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable one_ne_zero t).hasDerivAt
  have hcd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t => (starRingEnd ℂ (g t) * deriv g t).im := ⟨_, rfl⟩
  have hcc : Continuous c := by
    rw [hc]
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp hg.continuous).mul hcd)
  have hgg : ∀ t, starRingEnd ℂ (g t) * g t = 1 := by
    intro t
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1 t]
    simp
  have hre : ∀ t, (starRingEnd ℂ (g t) * deriv g t).re = 0 := by
    intro t
    have h2 : HasDerivAt (fun s => starRingEnd ℂ (g s) * g s)
        (starRingEnd ℂ (deriv g t) * g t + starRingEnd ℂ (g t) * deriv g t) t :=
      (hd t).star.mul (hd t)
    have h3 : (fun s => starRingEnd ℂ (g s) * g s) = fun _ => (1 : ℂ) := funext hgg
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const t (1 : ℂ))
    have h5 := congrArg Complex.re h4
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h5
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  have hder : ∀ t, deriv g t = Complex.I * (c t : ℂ) * g t := by
    intro t
    have h2 : starRingEnd ℂ (g t) * deriv g t = Complex.I * (c t : ℂ) := by
      rw [hc]
      apply Complex.ext
      · rw [hre t]; simp
      · simp
    calc deriv g t = (starRingEnd ℂ (g t) * g t) * deriv g t := by rw [hgg t, one_mul]
      _ = (starRingEnd ℂ (g t) * deriv g t) * g t := by ring
      _ = _ := by rw [h2]
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, g 0 = Complex.exp (2 * π * θ₀ * Complex.I) := by
    refine ⟨Complex.arg (g 0) / (2 * π), ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (g 0)
    rw [h1 0, Complex.ofReal_one, one_mul] at h2
    refine h2.symm.trans ?_
    congr 1
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  let Θ : ℝ → ℝ := fun t => θ₀ + (2 * π)⁻¹ * ∫ s in (0 : ℝ)..t, c s
  have hΘd : ∀ t, HasDerivAt Θ ((2 * π)⁻¹ * c t) t := fun t =>
    (((hcc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul _).const_add _
  have hΘc : Continuous Θ := continuous_iff_continuousAt.2 fun t => (hΘd t).continuousAt
  let u : ℝ → ℂ := fun t => g t * Complex.exp (-(2 * π * Θ t * Complex.I))
  have hud : ∀ t, HasDerivAt u 0 t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => -(2 * π * (Θ s : ℂ) * Complex.I))
        (-(2 * π * (((2 * π)⁻¹ * c t : ℝ) : ℂ) * Complex.I)) t :=
      ((((hΘd t).ofReal_comp).const_mul (2 * π : ℂ)).mul_const Complex.I).neg
    have h3 := (hd t).mul h2.cexp
    have h4 : deriv g t * Complex.exp (-(2 * π * (Θ t : ℂ) * Complex.I)) +
        g t * (Complex.exp (-(2 * π * (Θ t : ℂ) * Complex.I)) *
          -(2 * π * (((2 * π)⁻¹ * c t : ℝ) : ℂ) * Complex.I)) = 0 := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hder t]
      push_cast
      field_simp
      ring
    rw [h4] at h3
    exact h3
  have hu : ∀ t, u t = 1 := by
    intro t
    have h2 := is_const_of_deriv_eq_zero (fun s => (hud s).differentiableAt)
      (fun s => (hud s).deriv) t 0
    rw [h2]
    show g 0 * Complex.exp (-(2 * π * (Θ 0 : ℂ) * Complex.I)) = 1
    have h3 : Θ 0 = θ₀ := by
      show θ₀ + (2 * π)⁻¹ * ∫ s in (0 : ℝ)..0, c s = θ₀
      rw [intervalIntegral.integral_same, mul_zero, add_zero]
    rw [h3, hθ₀, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ⟨Θ, hΘc, fun t => ?_, fun a b => ?_⟩
  · have h2 := hu t
    have h3 : g t = u t * Complex.exp (2 * π * (Θ t : ℂ) * Complex.I) := by
      show g t = g t * Complex.exp (-(2 * π * (Θ t : ℂ) * Complex.I)) *
        Complex.exp (2 * π * (Θ t : ℂ) * Complex.I)
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h3, h2, one_mul]
  · show θ₀ + (2 * π)⁻¹ * (∫ s in (0 : ℝ)..b, c s) -
      (θ₀ + (2 * π)⁻¹ * ∫ s in (0 : ℝ)..a, c s) = _
    rw [← hc, ← intervalIntegral.integral_interval_sub_left (hcc.intervalIntegrable 0 b)
      (hcc.intervalIntegrable 0 a)]
    ring

end Manifold
