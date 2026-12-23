import Canon.StateIntegral.Dilogarithm
import Canon.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.NumberTheory.ZetaValues

/-!
# The dilogarithm on the unit circle and the volume of the figure-eight knot

The series of the dilogarithm converges to it on the closed unit disc, so its imaginary part at
`exp (iθ)` is `2 Λ(θ/2)` and its real part is a quadratic polynomial in `θ`. In particular twice
the imaginary part at `exp (πi/3)` is the volume of the complement of the figure-eight knot.

## Main results

* `Complex.hasSum_dilog_of_norm_le_one`: the series on the closed disc.
* `Complex.dilog_exp_mul_I_im`, `Complex.dilog_exp_mul_I_re`: the values on the unit circle.
* `Complex.two_mul_im_dilog_eq_figureEightVolume`: `2 Im Li₂ (exp (πi/3))` is the volume.
* `Hyperbolic.figureEightVolume_zero_bounds`: its value to five decimal places.
* `Complex.rogersDilogAt_sixth`, `Complex.rogersDilogAt_five_sixths`: the two values of `R`.
-/

open MeasureTheory

namespace Hyperbolic

open Real intervalIntegral

/-- Two-sided bounds for `log (sin t / t)` for small `t`, sharp to order four. -/
theorem log_sin_div_bounds_small {t : ℝ} (h0 : 0 < t) (h1 : t ^ 2 ≤ 11 / 40) :
    -(t ^ 2 / 6 + t ^ 4 / 180 + t ^ 6 / 800) ≤ log (sin t / t) ∧
      log (sin t / t) ≤ -(t ^ 2 / 6 + t ^ 4 / 180 - t ^ 6 / 10000) := by
  have ht1 : t ≤ 1 := by nlinarith
  have hs := abs_sin_sub_le (x := t) (by rwa [abs_of_pos h0])
  rw [abs_of_pos h0] at hs
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  obtain ⟨s, rfl⟩ : ∃ s, s = t ^ 2 := ⟨_, rfl⟩
  have e4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  have e6 : t ^ 6 = (t ^ 2) ^ 3 := by ring
  rw [e4, e6]
  have hdiv : 1 - t ^ 2 / 6 + (t ^ 2) ^ 2 / 120 - (t ^ 2) ^ 3 / 4410 ≤ sin t / t ∧
      sin t / t ≤ 1 - t ^ 2 / 6 + (t ^ 2) ^ 2 / 120 + (t ^ 2) ^ 3 / 4410 := by
    rw [le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> linarith
  have hpos : 0 < sin t / t := div_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])) h0
  generalize hS : t ^ 2 = S at *
  have hS0 : 0 ≤ S := hS ▸ sq_nonneg t
  have e2 : 0 ≤ S ^ 2 := by positivity
  have e3 : 0 ≤ S ^ 3 := by positivity
  have e5 : 0 ≤ S ^ 5 := by positivity
  have k4 : S ^ 4 ≤ 11 / 40 * S ^ 3 := by nlinarith
  have k5 : S ^ 5 ≤ 11 / 40 * S ^ 4 := by nlinarith
  have k6 : S ^ 6 ≤ 11 / 40 * S ^ 5 := by nlinarith
  have k7 : S ^ 7 ≤ 11 / 40 * S ^ 6 := by nlinarith
  have k8 : S ^ 8 ≤ 11 / 40 * S ^ 7 := by nlinarith
  have k9 : S ^ 9 ≤ 11 / 40 * S ^ 8 := by nlinarith
  have e7 : 0 ≤ S ^ 7 := by positivity
  have e9 : 0 ≤ S ^ 9 := by positivity
  constructor
  · rw [le_log_iff_exp_le hpos]
    refine le_trans ?_ hdiv.1
    obtain ⟨b, hb⟩ : ∃ b, b = S / 6 + S ^ 2 / 180 + S ^ 3 / 800 := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have hb1 : b ≤ 1 := by rw [hb]; nlinarith
    have h := (abs_le.mp (Real.exp_bound (x := -b) (by rwa [abs_neg, abs_of_nonneg hb0])
      (n := 4) (by norm_num))).2
    rw [abs_neg, abs_of_nonneg hb0] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    have h' : exp (-b) ≤ 1 - b + b ^ 2 / 2 := by
      have h3 : 0 ≤ b ^ 3 := by positivity
      have h4 : b ^ 4 ≤ b ^ 3 := pow_le_pow_of_le_one hb0 hb1 (by norm_num)
      linarith
    rw [← hb]
    refine h'.trans ?_
    rw [hb]
    ring_nf
    ring_nf at k4 k5 k6 e3 e5
    linarith
  · rw [log_le_iff_le_exp hpos]
    refine hdiv.2.trans ?_
    obtain ⟨a, ha⟩ : ∃ a, a = S / 6 + S ^ 2 / 180 - S ^ 3 / 10000 := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; nlinarith
    have ha1 : a ≤ 1 := by rw [ha]; nlinarith
    have h := (abs_le.mp (Real.exp_bound (x := -a) (by rwa [abs_neg, abs_of_nonneg ha0])
      (n := 5) (by norm_num))).1
    rw [abs_neg, abs_of_nonneg ha0] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    have h' : 1 - a + a ^ 2 / 2 - a ^ 3 / 6 ≤ exp (-a) := by
      have h4 : 0 ≤ a ^ 4 := by positivity
      have h5 : a ^ 5 ≤ a ^ 4 := pow_le_pow_of_le_one ha0 ha1 (by norm_num)
      linarith
    rw [← ha]
    refine le_trans ?_ h'
    rw [ha]
    ring_nf
    ring_nf at k4 k5 k6 k7 k8 k9 e3 e5 e7 e9
    linarith

/-- The volume function of the figure-eight knot is `6 Λ(π/3)` at the complete structure. -/
theorem figureEightVolume_zero : figureEightVolume 0 = 6 * lobachevsky (π / 3) := by
  simp [figureEightVolume]

/-- The volume of the complement of the figure-eight knot to five decimal places. -/
theorem figureEightVolume_zero_bounds :
    2.02988 < figureEightVolume 0 ∧ figureEightVolume 0 < 2.02989 := by
  have ha : (0.5235987755982988 : ℝ) < π / 6 := by linarith [pi_gt_d20]
  have hb : π / 6 < (0.5235987755982990 : ℝ) := by linarith [pi_lt_d20]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = π / 6 := ⟨_, rfl⟩
  rw [← hθ] at ha hb
  have h0 : 0 < θ := by linarith
  have hlog : log (π / 3) = log 2 + log θ := by
    rw [hθ, ← log_mul two_ne_zero (by positivity)]
    congr 1
    ring
  have hbd : 0.0461175971812 ≤ log (π / 3) ∧ log (π / 3) ≤ 0.0461175971814 := by
    have hxl : (1 : ℝ) + 0.0471975511965976 ≤ π / 3 := by linarith [pi_gt_d20]
    have hxh : π / 3 ≤ (1 : ℝ) + 0.0471975511965980 := by linarith [pi_lt_d20]
    have key (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :=
      abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := -x)
        (by rwa [abs_neg, abs_of_nonneg hx0]) 9)
    constructor
    · refine le_trans ?_ (log_le_log (by norm_num) hxl)
      have h := (key 0.0471975511965976 (by norm_num) (by norm_num)).1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢
      linarith
    · refine (log_le_log (by positivity) hxh).trans ?_
      have h := (key 0.0471975511965980 (by norm_num) (by norm_num)).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢
      linarith
  have hpt : ∀ t ∈ Set.Ioo 0 θ, log |2 * sin t| = log 2 + log t + log (sin t / t) ∧
      t ^ 2 ≤ 11 / 40 := by
    intro t ht
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_gt_three])
    refine ⟨?_, by nlinarith [ht.1, ht.2]⟩
    rw [abs_of_pos (by positivity), log_div hst.ne' ht.1.ne', log_mul two_ne_zero hst.ne']
    ring
  have hint := intervalIntegrable_log_abs_two_mul_sin 0 θ
  obtain ⟨i1, e1⟩ := integral_log_sub_poly θ (-(1 / 10000))
  obtain ⟨i2, e2⟩ := integral_log_sub_poly θ (1 / 800)
  have hle1 := integral_mono_on_of_le_Ioo h0.le hint i1 fun t ht => by
    obtain ⟨e, hs⟩ := hpt t ht
    rw [e]
    linarith [(log_sin_div_bounds_small ht.1 hs).2]
  have hle2 := integral_mono_on_of_le_Ioo h0.le i2 hint fun t ht => by
    obtain ⟨e, hs⟩ := hpt t ht
    rw [e]
    linarith [(log_sin_div_bounds_small ht.1 hs).1]
  rw [e1] at hle1
  rw [e2] at hle2
  have hV : figureEightVolume 0 = -4 * ∫ t in (0 : ℝ)..θ, log |2 * sin t| := by
    have h := lobachevsky_pi_div_six
    rw [← hθ, lobachevsky] at h
    rw [figureEightVolume_zero]
    linarith
  have hpa (n : ℕ) : (0.5235987755982988 : ℝ) ^ n ≤ θ ^ n := pow_le_pow_left₀ (by norm_num) ha.le n
  have hpb (n : ℕ) : θ ^ n ≤ (0.5235987755982990 : ℝ) ^ n := pow_le_pow_left₀ h0.le hb.le n
  have hm1 : (0.5235987755982988 : ℝ) * (1 - 0.0461175971814) ≤ θ * (1 - log (π / 3)) :=
    mul_le_mul ha.le (by linarith) (by norm_num) h0.le
  have hm2 : θ * (1 - log (π / 3)) ≤ (0.5235987755982990 : ℝ) * (1 - 0.0461175971812) :=
    mul_le_mul hb.le (by linarith) (by linarith) (by norm_num)
  rw [hlog] at hm1 hm2
  have a3 := hpa 3; have a5 := hpa 5; have a7 := hpa 7
  have b3 := hpb 3; have b5 := hpb 5; have b7 := hpb 7
  rw [hV]
  constructor <;> norm_num at * <;> linarith

end Hyperbolic

namespace Complex

/-- The power series of the dilogarithm converges to it on the closed unit disc. -/
theorem hasSum_dilog_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z ^ n / (n : ℂ) ^ 2) (dilog z) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_pow two_ne_zero, div_zero,
    sub_zero]
  let F : ℕ → ℝ → ℂ := fun n t => (t : ℂ) ^ n * (z ^ (n + 1) / ((n : ℂ) + 1))
  have hint (n : ℕ) : IntegrableOn (F n) (Set.Ioo 0 1) :=
    ((show Continuous (F n) by fun_prop).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Set.Ioo_subset_Icc_self
  have hval (n : ℕ) : ∫ t in Set.Ioo (0 : ℝ) 1, F n t = z ^ (n + 1) / (((n + 1 : ℕ) : ℂ)) ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [F, ← ofReal_pow, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, integral_pow]
    push_cast
    field_simp
    simp
  have hsum : Summable fun n => ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
    have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖F n t‖ ≤ t ^ n / ((n + 1 : ℕ) : ℝ) := fun t ht => by
      have e : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      simp only [F, norm_mul, norm_div, norm_pow, e, norm_natCast, norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      rw [mul_div_assoc']
      gcongr
      exact mul_le_of_le_one_right (pow_nonneg ht.1.le n) (pow_le_one₀ (norm_nonneg z) hz)
    refine (setIntegral_mono_on (hint n).norm
      (((show Continuous fun t : ℝ => t ^ n / ((n + 1 : ℕ) : ℝ) by fun_prop).continuousOn
        (s := Set.Icc 0 1)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo hle).trans
      (le_of_eq ?_)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div, integral_pow]
    push_cast
    field_simp
    simp
  have key := MeasureTheory.hasSum_integral_of_summable_integral_norm hint hsum
  simp only [hval] at key
  convert! key using 1
  rw [dilog, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have htz : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    calc t * ‖z‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.1.le
      _ < 1 := by linarith [ht.2]
  have h1 := ((hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log htz)).div_const (t : ℂ)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h1
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
  rw [← neg_div, ← h1.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [F]
  push_cast
  field_simp
  ring

/-- On the unit circle the imaginary part of the dilogarithm is `2 Λ(θ/2)`. -/
theorem dilog_exp_mul_I_im (θ : ℝ) :
    (dilog (exp (θ * I))).im = 2 * Hyperbolic.lobachevsky (θ / 2) := by
  have h := hasSum_im (hasSum_dilog_of_norm_le_one (z := exp (θ * I)) (norm_exp_ofReal_mul_I θ).le)
  refine h.unique ?_
  convert! (Hyperbolic.hasSum_lobachevsky (θ / 2)).mul_left 2 using 1
  funext n
  rw [← exp_nat_mul, show ((n : ℂ) * (θ * I)) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
    ← ofReal_natCast, ← ofReal_pow, div_ofReal_im, exp_ofReal_mul_I_im]
  rw [show 2 * (n : ℝ) * (θ / 2) = n * θ by ring]
  ring

/-- On the unit circle the real part of the dilogarithm is `π²/6 - θ (2π - θ) / 4`. -/
theorem dilog_exp_mul_I_re {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    (dilog (exp (θ * I))).re = Real.pi ^ 2 / 6 - θ * (2 * Real.pi - θ) / 4 := by
  have h := hasSum_re (hasSum_dilog_of_norm_le_one (z := exp (θ * I)) (norm_exp_ofReal_mul_I θ).le)
  refine h.unique ?_
  have hπ := Real.pi_pos
  have hb := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := θ / (2 * Real.pi))
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact h1⟩
  convert! hb using 1
  · funext n
    rw [← exp_nat_mul, show ((n : ℂ) * (θ * I)) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring,
      ← ofReal_natCast, ← ofReal_pow, div_ofReal_re, exp_ofReal_mul_I_re,
      show 2 * Real.pi * n * (θ / (2 * Real.pi)) = n * θ by field_simp]
    ring
  · simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_two,
      bernoulli_one, Nat.choose, Polynomial.eval_monomial, Nat.factorial]
    field_simp
    ring

/-- Twice the imaginary part of `Li₂ (exp (πi/3))` is the volume of the figure-eight knot. -/
theorem two_mul_im_dilog_eq_figureEightVolume :
    2 * (dilog (exp (Real.pi * I / 3))).im = Hyperbolic.figureEightVolume 0 := by
  rw [show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
    dilog_exp_mul_I_im, Hyperbolic.figureEightVolume_zero,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Hyperbolic.lobachevsky_pi_div_six]
  ring

/-- `1 - exp (πi/3) = exp (-πi/3)`. -/
theorem one_sub_exp_pi_div_three_mul_I :
    1 - exp (Real.pi * I / 3) = exp (-Real.pi * I / 3) := by
  rw [show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
    show -(Real.pi : ℂ) * I / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext
  · simp only [sub_re, one_re, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]
    norm_num
  · simp only [sub_im, one_im, exp_ofReal_mul_I_im, Real.sin_neg]
    norm_num

/-- `R` at `exp (πi/3)` on the principal sheet. -/
theorem rogersDilogAt_sixth :
    rogersDilogAt (exp (Real.pi * I / 3)) (Real.pi * I / 3) =
      -((Real.pi : ℂ) ^ 2 / 12) + ((dilog (exp (Real.pi * I / 3))).im : ℂ) * I := by
  have hπ := Real.pi_pos
  have hre : ((dilog (exp (Real.pi * I / 3))).re : ℂ) = (Real.pi : ℂ) ^ 2 / 36 := by
    rw [show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      dilog_exp_mul_I_re (by positivity) (by linarith)]
    push_cast
    ring
  rw [rogersDilogAt, one_sub_exp_pi_div_three_mul_I, log_exp (by simp; linarith)
    (by simp; linarith)]
  nth_rw 1 [← re_add_im (dilog _)]
  rw [hre]
  linear_combination (-(Real.pi : ℂ) ^ 2 / 18) * I_sq

/-- `R` at `exp (-πi/3)` on the sheet of the logarithm `5πi/3`. -/
theorem rogersDilogAt_five_sixths :
    rogersDilogAt (exp (-Real.pi * I / 3)) (5 * Real.pi * I / 3) =
      -(5 * (Real.pi : ℂ) ^ 2 / 12) - ((dilog (exp (Real.pi * I / 3))).im : ℂ) * I := by
  have hπ := Real.pi_pos
  have he : exp (-(Real.pi : ℂ) * I / 3) = exp (((5 * Real.pi / 3 : ℝ) : ℂ) * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have hre : ((dilog (exp (-(Real.pi : ℂ) * I / 3))).re : ℂ) = (Real.pi : ℂ) ^ 2 / 36 := by
    rw [he, dilog_exp_mul_I_re (by positivity) (by linarith)]
    push_cast
    ring
  have him : (dilog (exp (-(Real.pi : ℂ) * I / 3))).im = -(dilog (exp (Real.pi * I / 3))).im := by
    rw [show -(Real.pi : ℂ) * I / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * I by push_cast; ring,
      show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      dilog_exp_mul_I_im, dilog_exp_mul_I_im, neg_div, Hyperbolic.lobachevsky_neg]
    ring
  have h1 : 1 - exp (-(Real.pi : ℂ) * I / 3) = exp (Real.pi * I / 3) := by
    linear_combination one_sub_exp_pi_div_three_mul_I
  rw [rogersDilogAt, h1, log_exp (by simp; linarith) (by simp; linarith)]
  nth_rw 1 [← re_add_im (dilog _)]
  rw [hre, him]
  push_cast
  linear_combination (5 * (Real.pi : ℂ) ^ 2 / 18) * I_sq

end Complex
