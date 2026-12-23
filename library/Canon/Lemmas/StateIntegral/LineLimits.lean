/-
The quantum dilogarithm at the two ends of the real line.
-/
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.PhiFunctionalEquation

/-!
# `Φ_b` at the ends of the line

For `b > 0` the values `Φ_b(x)` at real `x` tend to `1` at `-∞` and behave at `+∞` like
`exp (π i x²) exp (π i (b² + b⁻²) / 12)`; so `x ↦ Φ_b(-x)` does not tend to `1` at `-∞`.

## Main results

* `StateIntegral.tendsto_faddeevPhi_atBot`, `StateIntegral.tendsto_faddeevPhi_mul_atTop`.
* `StateIntegral.not_tendsto_faddeevPhi_neg_atBot`.
-/

open Filter Topology Complex
open scoped Real

noncomputable section

namespace StateIntegral

/-- `Φ_b(x) → 1` as `x → -∞`. -/
theorem tendsto_faddeevPhi_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => faddeevPhi b x) atBot (𝓝 1) := by
  have hh : |(0 : ℂ).im| < (b + b⁻¹) / 2 := by simp only [zero_im, abs_zero]; positivity
  have h := ((continuous_exp.tendsto _).comp (tendsto_phiLog hb hh)).comp tendsto_neg_atBot_atTop
  rw [exp_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, ofReal_neg, neg_neg, add_zero]
  exact (faddeevPhi_eq hb (by simp only [ofReal_im, abs_zero]; positivity)).symm

/-- `Φ_b(x) exp (-π i x²) → exp (π i (b² + b⁻²) / 12)` as `x → +∞`. -/
theorem tendsto_faddeevPhi_mul_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => faddeevPhi b x * exp (-(π * I * (x : ℂ) ^ 2))) atTop
      (𝓝 (exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))) := by
  have hm := (tendsto_faddeevPhi_atBot hb).comp tendsto_neg_atTop_atBot
  have h := (tendsto_const_nhds
    (x := exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))).div hm one_ne_zero
  rw [div_one] at h
  refine h.congr' ((hm.eventually_ne one_ne_zero).mono fun x hx => ?_)
  have e := faddeevPhi_mul_neg hb (z := (x : ℂ))
    (by simp only [ofReal_im, abs_zero]; positivity)
  simp only [Function.comp_apply, ofReal_neg] at hx ⊢
  have e' : exp (-(π * I * (x : ℂ) ^ 2)) * exp (π * I * (x : ℂ) ^ 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [Pi.div_apply, Function.comp_apply, ofReal_neg, div_eq_iff hx]
  linear_combination -(exp (-(π * I * (x : ℂ) ^ 2))) * e -
    exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) * e'

/-- The reflected function `x ↦ Φ_b(-x)` does not tend to `1` at `-∞`. -/
theorem not_tendsto_faddeevPhi_neg_atBot {b : ℝ} (hb : 0 < b) :
    ¬ Tendsto (fun x : ℝ => faddeevPhi b (-x : ℝ)) atBot (𝓝 1) := fun h => by
  have hp : Tendsto (fun x : ℝ => faddeevPhi b x) atTop (𝓝 1) :=
    (h.comp tendsto_neg_atTop_atBot).congr fun x => by simp
  have hq := (tendsto_faddeevPhi_mul_atTop hb).div hp one_ne_zero
  rw [div_one] at hq
  have hg : Tendsto (fun x : ℝ => exp (-(π * I * (x : ℂ) ^ 2))) atTop
      (𝓝 (exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))) := by
    refine hq.congr' ((hp.eventually_ne one_ne_zero).mono fun x hx => ?_)
    simp only [Pi.div_apply]
    rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hx]
  -- along `x² = n` the values alternate between `1` and `-1`
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hn := hg.comp hs
  have hv : ∀ n : ℕ, exp (-(π * I * ((Real.sqrt n : ℝ) : ℂ) ^ 2)) = (-1 : ℂ) ^ n := fun n => by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), ofReal_natCast,
      show -(π * I * (n : ℂ)) = (n : ℂ) * -(π * I) by ring, exp_nat_mul, exp_neg, exp_pi_mul_I]
    norm_num
  simp only [Function.comp_def, hv] at hn
  have h1 : Tendsto (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) atTop
      (𝓝 (exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))) :=
    hn.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) atTop
      (𝓝 (-exp (π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12))) := by
    simpa [pow_succ] using hn.neg
  exact exp_ne_zero _ (CharZero.eq_neg_self_iff.1 (tendsto_nhds_unique h1 h2))

end StateIntegral

end
