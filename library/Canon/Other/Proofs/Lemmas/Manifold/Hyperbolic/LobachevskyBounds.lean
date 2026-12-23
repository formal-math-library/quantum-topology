import Canon.Other.Proofs.Lemmas.Analysis.SinTaylorBounds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two-sided bounds of Lobachevsky's function

From `x exp (-x²/6 - x⁴/140) ≤ sin x ≤ x exp (-x²/6)` the Lobachevsky function differs from
`θ (1 - log (2 θ)) + θ³ / 18` by at most `θ⁵ / 700` up to `π / 2`.

## Main results

* `Canon.le_lobachevsky`
* `Canon.lobachevsky_le`
* `Canon.lobachevsky_pi_mul_le`, `Canon.le_lobachevsky_pi_mul`
-/

noncomputable section

open Real Set MeasureTheory intervalIntegral

namespace Canon

variable {θ : ℝ}

/-- The integral of `log (2 t)` less a polynomial. -/
theorem integral_log_two_mul_sub (hθ : 0 < θ) (c : ℝ) :
    ∫ t in (0 : ℝ)..θ, (log 2 + log t - (t ^ 2 / 6 + c * t ^ 4)) =
      θ * (log (2 * θ) - 1) - θ ^ 3 / 18 - c * θ ^ 5 / 5 := by
  rw [integral_sub (intervalIntegrable_const.add intervalIntegrable_log')
      ((by fun_prop : Continuous fun t : ℝ => t ^ 2 / 6 + c * t ^ 4).intervalIntegrable _ _),
    integral_add intervalIntegrable_const intervalIntegrable_log', intervalIntegral.integral_const,
    integral_log, integral_add ((by fun_prop : Continuous fun t : ℝ => t ^ 2 / 6).intervalIntegrable
      _ _) ((by fun_prop : Continuous fun t : ℝ => c * t ^ 4).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    log_mul two_ne_zero hθ.ne']
  simp
  ring

/-- A lower bound of Lobachevsky's function up to `π / 2`. -/
theorem le_lobachevsky (hθ : 0 < θ) (hθ' : θ ≤ π / 2) :
    θ * (1 - log (2 * θ)) + θ ^ 3 / 18 ≤ lobachevsky θ := by
  have hI : ∫ t in (0 : ℝ)..θ, log |2 * sin t| ≤
      ∫ t in (0 : ℝ)..θ, (log 2 + log t - (t ^ 2 / 6 + 0 * t ^ 4)) := by
    refine integral_mono_on_of_le_Ioo hθ.le (intervalIntegrable_log_abs_two_mul_sin 0 θ)
      ((intervalIntegrable_const.add intervalIntegrable_log').sub
        ((by fun_prop : Continuous fun t : ℝ => t ^ 2 / 6 + 0 * t ^ 4).intervalIntegrable _ _))
      fun t ht => ?_
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    rw [abs_of_pos (by positivity), ← log_mul two_ne_zero ht.1.ne', zero_mul, add_zero]
    calc log (2 * sin t) ≤ log (2 * t * exp (-(t ^ 2 / 6))) := by
          refine log_le_log (by positivity) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (sin_le_mul_exp ht.1.le (by linarith [ht.2])) zero_le_two
      _ = _ := by rw [log_mul (by linarith [ht.1]) (exp_ne_zero _), log_exp]; ring
  rw [integral_log_two_mul_sub hθ] at hI
  have hL : lobachevsky θ = -∫ t in (0 : ℝ)..θ, log |2 * sin t| := rfl
  simp only [abs_mul, Nat.abs_ofNat] at hL hI
  linarith

/-- An upper bound of Lobachevsky's function up to `π / 2`. -/
theorem lobachevsky_le (hθ : 0 < θ) (hθ' : θ ≤ π / 2) :
    lobachevsky θ ≤ θ * (1 - log (2 * θ)) + θ ^ 3 / 18 + θ ^ 5 / 700 := by
  have hI : ∫ t in (0 : ℝ)..θ, (log 2 + log t - (t ^ 2 / 6 + 1 / 140 * t ^ 4)) ≤
      ∫ t in (0 : ℝ)..θ, log |2 * sin t| := by
    refine integral_mono_on_of_le_Ioo hθ.le ((intervalIntegrable_const.add
      intervalIntegrable_log').sub ((by fun_prop : Continuous fun t : ℝ =>
        t ^ 2 / 6 + 1 / 140 * t ^ 4).intervalIntegrable _ _))
      (intervalIntegrable_log_abs_two_mul_sin 0 θ) fun t ht => ?_
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    rw [abs_of_pos (by positivity), ← log_mul two_ne_zero ht.1.ne']
    calc log (2 * t) - (t ^ 2 / 6 + 1 / 140 * t ^ 4)
        = log (2 * t * exp (-(t ^ 2 / 6 + t ^ 4 / 140))) := by
          rw [log_mul (by linarith [ht.1]) (exp_ne_zero _), log_exp]; ring
      _ ≤ log (2 * sin t) := by
          refine log_le_log (mul_pos (by linarith [ht.1]) (exp_pos _)) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_exp_le_sin ht.1.le (by linarith [ht.2])) zero_le_two
  rw [integral_log_two_mul_sub hθ] at hI
  have hL : lobachevsky θ = -∫ t in (0 : ℝ)..θ, log |2 * sin t| := rfl
  simp only [abs_mul, Nat.abs_ofNat] at hL hI
  linarith

/-- The Taylor polynomial of the exponential that is compared with a number to bound its
logarithm. -/
def expSum (r : ℝ) : ℝ :=
  1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 + r ^ 7 / 5040 +
    r ^ 8 / 40320

/-- The exponential lies within `|r| ^ 9 / 326592` of its polynomial for `|r| ≤ 1`. -/
theorem abs_exp_sub_expSum_le {r : ℝ} (hr : |r| ≤ 1) :
    |exp r - expSum r| ≤ |r| ^ 9 / 326592 := by
  have h := Real.exp_bound hr (show 0 < 9 by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [expSum]
  convert h using 1
  ring

/-- A rational lower bound of a logarithm. -/
theorem le_log_of_expSum {c r : ℝ} (hr : |r| ≤ 1) (h : expSum r + |r| ^ 9 / 326592 ≤ c) :
    r ≤ log c := by
  have := abs_le.1 (abs_exp_sub_expSum_le hr)
  rw [le_log_iff_exp_le (by linarith [exp_pos r])]
  linarith

/-- A rational upper bound of a logarithm. -/
theorem log_le_of_expSum {c r : ℝ} (hc : 0 < c) (hr : |r| ≤ 1)
    (h : c ≤ expSum r - |r| ^ 9 / 326592) : log c ≤ r := by
  have := abs_le.1 (abs_exp_sub_expSum_le hr)
  rw [log_le_iff_le_exp hc]
  linarith

/-- A rational lower bound of a logarithm, through the double of the argument. -/
theorem le_log_of_expSum_two {c r : ℝ} (hr : |r + 693148 / 1000000| ≤ 1)
    (h : expSum (r + 693148 / 1000000) + |r + 693148 / 1000000| ^ 9 / 326592 ≤ 2 * c) :
    r ≤ log c := by
  have h2 := le_log_of_expSum hr h
  have hc : 0 < c := by
    have := abs_le.1 (abs_exp_sub_expSum_le hr)
    linarith [exp_pos (r + 693148 / 1000000)]
  rw [log_mul two_ne_zero hc.ne'] at h2
  linarith [log_two_lt_d9]

/-- An upper bound of `Λ (π q)` from rational bounds of `π q` and of its logarithm. -/
theorem lobachevsky_pi_mul_le {q a b r : ℝ} (ha : 0 < a) (hqa : a ≤ π * q) (hqb : π * q ≤ b)
    (hq : q ≤ 1 / 2) (hr : r ≤ log a) :
    lobachevsky (π * q) ≤ max (a * (306853 / 1000000 - r)) (b * (306853 / 1000000 - r)) +
      b ^ 3 / 18 + b ^ 5 / 700 := by
  have hθ : 0 < π * q := ha.trans_le hqa
  refine (lobachevsky_le hθ (by nlinarith [pi_pos])).trans ?_
  have hl : 693147 / 1000000 + r ≤ log (2 * (π * q)) := by
    rw [log_mul two_ne_zero hθ.ne']
    linarith [log_two_gt_d9, hr.trans (log_le_log ha hqa)]
  have hmax : π * q * (306853 / 1000000 - r) ≤
      max (a * (306853 / 1000000 - r)) (b * (306853 / 1000000 - r)) := by
    rcases le_total 0 (306853 / 1000000 - r) with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hqb h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hqa h)
  have h3 : (π * q) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hθ.le hqb 3
  have h5 : (π * q) ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hθ.le hqb 5
  nlinarith [mul_le_mul_of_nonneg_left hl hθ.le]

/-- A lower bound of `Λ (π q)` from rational bounds of `π q` and of its logarithm. -/
theorem le_lobachevsky_pi_mul {q a b r : ℝ} (ha : 0 < a) (hqa : a ≤ π * q) (hqb : π * q ≤ b)
    (hq : q ≤ 1 / 2) (hr : log b ≤ r) (hr' : r ≤ 306852 / 1000000) :
    a * (306852 / 1000000 - r) + a ^ 3 / 18 ≤ lobachevsky (π * q) := by
  have hθ : 0 < π * q := ha.trans_le hqa
  refine le_trans ?_ (le_lobachevsky hθ (by nlinarith [pi_pos]))
  have hl : log (2 * (π * q)) ≤ 693148 / 1000000 + r := by
    rw [log_mul two_ne_zero hθ.ne']
    linarith [log_two_lt_d9, (log_le_log hθ hqb).trans hr]
  have h3 : a ^ 3 ≤ (π * q) ^ 3 := pow_le_pow_left₀ ha.le hqa 3
  have h1 : a * (306852 / 1000000 - r) ≤ π * q * (306852 / 1000000 - r) :=
    mul_le_mul_of_nonneg_right hqa (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl hθ.le]

end Canon

end
