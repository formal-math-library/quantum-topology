/-
Profiles for pushing sheets off the contraction of a capped torus.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles of the push-off

A sheet is pushed down by the profile `exp (1 - 1 / (1 - t ^ 2))`, which is `1` at `0`, vanishes
outside `(-1, 1)` and takes the value `exp (-1)` at exactly the two times `± √(1/2)`, with
derivative of opposite sign to the time.

## Main results

* `TopologicalFour.PushOff.profile`, `TopologicalFour.PushOff.plateau`,
  `TopologicalFour.PushOff.sgnStep`: the profiles.
* `TopologicalFour.PushOff.sq_mem_Ioo_of_profile_near`: where the profile is near `exp (-1)`.
* `TopologicalFour.PushOff.shift_profile`: `shift` inverts the profile there.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour.PushOff

/-- The profile of a push: `exp (1 - 1 / (1 - t ^ 2))` on `(-1, 1)`, zero elsewhere. -/
def profile (t : ℝ) : ℝ := exp 1 * expNegInvGlue (1 - t ^ 2)

/-- A smooth function which is `1` where `y ^ 2 ≤ 3` and `0` where `4 ≤ y ^ 2`. -/
def plateau (y : ℝ) : ℝ := smoothTransition (4 - y ^ 2)

/-- A smooth sign: `1` from `1/10` on and `-1` up to `-1/10`. -/
def sgnStep (t : ℝ) : ℝ := smoothTransition (10 * t) - smoothTransition (-(10 * t))

/-- The band `3/10 ≤ t ^ 2 ≤ 7/10`, smoothly cut off inside `1/10 < t ^ 2 < 9/10`. -/
def band (t : ℝ) : ℝ :=
  smoothTransition (5 * (t ^ 2 - 1 / 10)) * smoothTransition (5 * (9 / 10 - t ^ 2))

/-- The time at which the pushed sheets meet. -/
def meetTime : ℝ := √(1 / 2)

/-- The change of time which raises the profile value `exp (-1)` of the first sheet by `v`. -/
def shift (v : ℝ) : ℝ := √(1 - (1 - log (exp (-1) - v / 3))⁻¹) - meetTime

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_sgnStep : ContDiff ℝ ∞ sgnStep :=
  (smoothTransition.contDiff.comp (by fun_prop)).sub (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_band : ContDiff ℝ ∞ band :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

theorem profile_nonneg (t : ℝ) : 0 ≤ profile t := mul_nonneg (exp_pos _).le (expNegInvGlue.nonneg _)

theorem profile_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) : profile t = 0 := by
  rw [profile, expNegInvGlue.zero_of_nonpos, mul_zero]
  nlinarith [sq_abs t]

theorem profile_of_abs_lt_one {t : ℝ} (h : |t| < 1) : profile t = exp (1 - (1 - t ^ 2)⁻¹) := by
  have h' : ¬1 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [profile, expNegInvGlue, if_neg h', ← exp_add]
  ring_nf

theorem profile_zero : profile 0 = 1 := by
  rw [profile_of_abs_lt_one (by norm_num)]
  norm_num

theorem profile_le_one (t : ℝ) : profile t ≤ 1 := by
  by_cases h : |t| < 1
  · rw [profile_of_abs_lt_one h, exp_le_one_iff, sub_nonpos]
    exact (one_le_inv₀ (by nlinarith [sq_abs t, abs_nonneg t])).2 (by nlinarith)
  · rw [profile_of_one_le_abs (not_lt.1 h)]
    exact zero_le_one

theorem hasDerivAt_profile {t : ℝ} (h : |t| < 1) :
    HasDerivAt profile (-(2 * t / (1 - t ^ 2) ^ 2 * profile t)) t := by
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [sq_abs t, abs_nonneg t]
  have h1 : HasDerivAt (fun s : ℝ => exp (1 - (1 - s ^ 2)⁻¹))
      (exp (1 - (1 - t ^ 2)⁻¹) * -(2 * t / (1 - t ^ 2) ^ 2)) t := by
    refine HasDerivAt.exp (HasDerivAt.congr_deriv ((((hasDerivAt_pow 2 t).const_sub 1).inv
      hne).const_sub 1) ?_)
    simp
  refine (h1.congr_deriv (by rw [profile_of_abs_lt_one h]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with s hs
  exact profile_of_abs_lt_one hs

theorem plateau_nonneg (y : ℝ) : 0 ≤ plateau y := smoothTransition.nonneg _

theorem plateau_le_one (y : ℝ) : plateau y ≤ 1 := smoothTransition.le_one _

theorem plateau_of_sq_le {y : ℝ} (h : y ^ 2 ≤ 3) : plateau y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem plateau_of_le_sq {y : ℝ} (h : 4 ≤ y ^ 2) : plateau y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem sq_lt_of_plateau_ne_zero {y : ℝ} (h : plateau y ≠ 0) : y ^ 2 < 4 :=
  not_le.1 fun h' => h (plateau_of_le_sq h')

theorem sgnStep_of_le {t : ℝ} (h : 1 / 10 ≤ t) : sgnStep t = 1 := by
  rw [sgnStep, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem sgnStep_of_le_neg {t : ℝ} (h : t ≤ -(1 / 10)) : sgnStep t = -1 := by
  rw [sgnStep, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith), zero_sub]

theorem abs_sgnStep_le_one (t : ℝ) : |sgnStep t| ≤ 1 :=
  abs_le.2 ⟨by rw [sgnStep]; linarith [smoothTransition.nonneg (10 * t),
      smoothTransition.le_one (-(10 * t))],
    by rw [sgnStep]; linarith [smoothTransition.le_one (10 * t),
      smoothTransition.nonneg (-(10 * t))]⟩

theorem mul_sgnStep_nonneg (t : ℝ) : 0 ≤ t * sgnStep t := by
  rcases le_total 0 t with h | h
  · refine mul_nonneg h ?_
    rw [sgnStep, smoothTransition.zero_of_nonpos (by linarith : -(10 * t) ≤ 0), sub_zero]
    exact smoothTransition.nonneg _
  · refine mul_nonneg_of_nonpos_of_nonpos h ?_
    rw [sgnStep, smoothTransition.zero_of_nonpos (by linarith : 10 * t ≤ 0), zero_sub]
    exact neg_nonpos.2 (smoothTransition.nonneg _)

theorem band_nonneg (t : ℝ) : 0 ≤ band t :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem band_le_one (t : ℝ) : band t ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem band_of_mem {t : ℝ} (h : t ^ 2 ∈ Icc (3 / 10 : ℝ) (7 / 10)) : band t = 1 := by
  rw [band, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

theorem sq_mem_of_band_ne_zero {t : ℝ} (h : band t ≠ 0) : t ^ 2 ∈ Ioo (1 / 10 : ℝ) (9 / 10) := by
  refine ⟨not_le.1 fun h' => h ?_, not_le.1 fun h' => h ?_⟩
  · rw [band, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [band, smoothTransition.zero_of_nonpos (x := 5 * (9 / 10 - t ^ 2)) (by linarith), mul_zero]

theorem meetTime_mem : meetTime ∈ Ioo (7 / 10 : ℝ) (71 / 100) :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem exp_neg_one_mem : exp (-1) ∈ Ioo (1 / 3 : ℝ) (1 / 2) := by
  have h1 : exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : 2 < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [exp_neg, one_div, one_div]
  exact ⟨inv_strictAnti₀ (exp_pos _) h1, inv_strictAnti₀ two_pos h2⟩

/-- Where the profile is within `1/12` of `exp (-1)`, the square of the time is between `1/3` and
`3/5`. -/
theorem sq_mem_Ioo_of_profile_near {t : ℝ} (h : |profile t - exp (-1)| ≤ 1 / 12) :
    t ^ 2 ∈ Ioo (1 / 3 : ℝ) (3 / 5) := by
  obtain ⟨he, he'⟩ := exp_neg_one_mem
  obtain ⟨hlo, hhi⟩ := abs_le.1 h
  have ht : |t| < 1 := not_le.1 fun h' => by rw [profile_of_one_le_abs h'] at hlo; linarith
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [profile_of_abs_lt_one ht] at hlo hhi
  have hu : exp (-(3 / 2)) < exp (1 - (1 - t ^ 2)⁻¹) := by
    have h' : exp (-(3 / 2)) = exp (-1) * exp (-(1 / 2)) := by rw [← exp_add]; norm_num
    have h'' : exp (-(1 / 2) : ℝ) ≤ 2 / 3 := by
      rw [exp_neg]
      exact (inv_anti₀ (by norm_num) (add_one_le_exp (1 / 2 : ℝ))).trans (by norm_num)
    nlinarith [exp_pos (-1 : ℝ)]
  have hl : exp (1 - (1 - t ^ 2)⁻¹) < exp (-(1 / 2)) := by
    have h' : exp (-(1 / 2)) = exp (-1) * exp (1 / 2) := by rw [← exp_add]; norm_num
    have h'' : (3 / 2 : ℝ) ≤ exp (1 / 2) := by linarith [add_one_le_exp (1 / 2 : ℝ)]
    nlinarith [exp_pos (-1 : ℝ)]
  have hu' := exp_lt_exp.1 hu
  have hl' := exp_lt_exp.1 hl
  have hm : (1 - t ^ 2) * (1 - t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  exact ⟨by nlinarith, by nlinarith⟩

/-- The time change undoes the profile. -/
theorem shift_profile {t : ℝ} (ht : |t| < 1) :
    shift (3 * (exp (-1) - profile t)) = |t| - meetTime := by
  rw [shift, show exp (-1) - 3 * (exp (-1) - profile t) / 3 = profile t by ring,
    profile_of_abs_lt_one ht, log_exp, sub_sub_cancel, inv_inv, sub_sub_cancel, sqrt_sq_eq_abs]

theorem shift_zero : shift 0 = 0 := by
  rw [shift, zero_div, sub_zero, log_exp, meetTime, sub_eq_zero]
  norm_num

/-- The time change is smooth where its argument is less than one in absolute value. -/
theorem contDiffOn_shift : ContDiffOn ℝ ∞ shift (Ioo (-1) 1) := by
  obtain ⟨he, he'⟩ := exp_neg_one_mem
  intro v hv
  have h1 : 0 < exp (-1) - v / 3 := by linarith [hv.2]
  have h2 : exp (-1) - v / 3 < 1 := by linarith [hv.1]
  have h3 : log (exp (-1) - v / 3) < 0 := log_neg h1 h2
  have h4 : (1 - log (exp (-1) - v / 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlog : ContDiffAt ℝ ∞ (fun u : ℝ => log (exp (-1) - u / 3)) v :=
    (contDiffAt_const.sub (contDiffAt_id.div_const 3)).log h1.ne'
  refine (ContDiffAt.sub ?_ contDiffAt_const).contDiffWithinAt
  refine (contDiffAt_const.sub ((contDiffAt_const.sub hlog).inv ?_)).sqrt ?_
  · exact sub_ne_zero.2 (by linarith)
  · exact sub_ne_zero.2 h4.ne'

/-- The time change moves by less than one. -/
theorem abs_shift_le_one {v : ℝ} (hv : |v| < 1) : |shift v| ≤ 1 := by
  obtain ⟨he, he'⟩ := exp_neg_one_mem
  obtain ⟨h0, h0'⟩ := abs_lt.1 hv
  have h1 : 0 < exp (-1) - v / 3 := by linarith
  have h2 : exp (-1) - v / 3 < 1 := by linarith
  have h3 : (0 : ℝ) < (1 - log (exp (-1) - v / 3))⁻¹ := by
    exact inv_pos.2 (by linarith [log_neg h1 h2])
  have h4 : √(1 - (1 - log (exp (-1) - v / 3))⁻¹) ≤ 1 := sqrt_le_one.2 (by linarith)
  obtain ⟨hm, hm'⟩ := meetTime_mem
  exact abs_le.2 ⟨by rw [shift]; linarith [sqrt_nonneg (1 - (1 - log (exp (-1) - v / 3))⁻¹)],
    by rw [shift]; linarith⟩

end TopologicalFour.PushOff
