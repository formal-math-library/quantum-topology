import Canon.Lemmas.StateIntegral.Growth
import Canon.Lemmas.StateIntegral.PhiFunctionalEquation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The integrand of Ramanujan's beta integral for the quantum dilogarithm

The function `Φ_b(t + a) / Φ_b(t + c) · exp (2πiwt)` is bounded by a decaying exponential on
horizontal lines, its line integral is holomorphic in `w` and unchanged by translating the line.

## Main results

* `StateIntegral.faddeevPhi_sub_half_mul`: the functional equation inside the strip.
* `StateIntegral.exists_bound_faddeevPhi_strip`: two-sided bounds on closed substrips.
* `StateIntegral.betaIntegral_translate`: translation of the line.
* `StateIntegral.differentiableAt_betaIntegral`: holomorphy in the frequency.
-/

open MeasureTheory Filter Topology Complex Set
open scoped Real

noncomputable section

namespace StateIntegral

/-- Half the width of the strip, `(b + b⁻¹) / 2`. -/
def phiHalfWidth (b : ℝ) : ℝ :=
  (b + b⁻¹) / 2

/-- The half width is positive. -/
theorem phiHalfWidth_pos {b : ℝ} (hb : 0 < b) : 0 < phiHalfWidth b := by
  unfold phiHalfWidth
  positivity

/-- Faddeev's function does not vanish in the strip. -/
theorem faddeevPhi_ne_zero' {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < phiHalfWidth b) :
    faddeevPhi b z ≠ 0 :=
  faddeevPhi_ne_zero hb hz

/-- Faddeev's function is holomorphic in the strip. -/
theorem differentiableAt_faddeevPhi' {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : |z.im| < phiHalfWidth b) : DifferentiableAt ℂ (faddeevPhi b) z :=
  differentiableAt_faddeevPhi hb hz

/-- The functional equation of Faddeev's function inside the strip, in the step `b`. -/
theorem faddeevPhi_sub_half_mul {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < b⁻¹ / 2) :
    faddeevPhi b (z - b / 2 * I) =
      (1 + exp (2 * π * b * z)) * faddeevPhi b (z + b / 2 * I) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  rw [faddeevPhi_eq hb (by simp only [sub_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re,
      ofReal_im, I_re, I_im]; rw [abs_lt]; constructor <;> linarith),
    faddeevPhi_eq hb (by simp only [add_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re,
      ofReal_im, I_re, I_im]; rw [abs_lt]; constructor <;> linarith)]
  exact exp_phiLog_sub_half hb hz

/-- Bounds of Faddeev's function on a closed substrip: on the right it behaves as `exp (πiz²)`. -/
theorem exists_bound_faddeevPhi_strip {b Y : ℝ} (hb : 0 < b) (hY : Y < phiHalfWidth b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.im| ≤ Y →
      ‖faddeevPhi b z‖ ≤ K * Real.exp (-(2 * π * max z.re 0 * z.im)) ∧
        ‖(faddeevPhi b z)⁻¹‖ ≤ K * Real.exp (2 * π * max z.re 0 * z.im) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_of_re_nonpos hb hY
  obtain ⟨K', hK0', hK'⟩ := exists_bound_faddeevPhi_of_re_nonneg hb hY
  refine ⟨max K K', lt_max_of_lt_left hK0, fun z hz => ?_⟩
  rcases le_total z.re 0 with h | h
  · obtain ⟨h1, h2⟩ := hK z h hz
    rw [max_eq_right h, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, norm_inv]
    exact ⟨h2.trans (le_max_left _ _),
      ((inv_le_comm₀ ((inv_pos.2 hK0).trans_le h1) hK0).2 h1).trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2⟩ := hK' z h hz
    rw [max_eq_left h, norm_inv]
    refine ⟨h2.trans (by gcongr; exact le_max_right _ _), ?_⟩
    set E := Real.exp (2 * π * z.re * z.im) with hE
    rw [Real.exp_neg, ← hE] at h1
    have hpos : 0 < K'⁻¹ * E⁻¹ := by positivity
    calc ‖faddeevPhi b z‖⁻¹ ≤ (K'⁻¹ * E⁻¹)⁻¹ := inv_anti₀ hpos h1
      _ = K' * E := by rw [mul_inv, inv_inv, inv_inv]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The integrand of the beta integral. -/
def betaIntegrand (b : ℝ) (a c w z : ℂ) : ℂ :=
  faddeevPhi b (z + a) / faddeevPhi b (z + c) * exp (2 * π * I * w * z)

/-- The beta integral along the real line. -/
def betaIntegral (b : ℝ) (a c w : ℂ) : ℂ :=
  ∫ t : ℝ, betaIntegrand b a c w t

/-- Clipping at zero moves by at most the amount of a translation. -/
theorem abs_max_add_zero_sub_le (t r : ℝ) : |max (t + r) 0 - max t 0| ≤ |r| := by
  simpa using abs_max_sub_max_le_abs (t + r) t 0

/-- The norm of the exponential factor. -/
theorem norm_exp_two_pi_I_mul (w z : ℂ) :
    ‖exp (2 * π * I * w * z)‖ = Real.exp (-(2 * π * (w.re * z.im + w.im * z.re))) := by
  rw [norm_exp]
  congr 1
  simp [mul_re, mul_im]
  ring

/-- The ratio of two values of Faddeev's function decays on the right at the rate of the
difference of the imaginary parts. -/
theorem exists_bound_phiRatio {b Y : ℝ} (hb : 0 < b) (hY : Y < phiHalfWidth b) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) (u v : ℂ), |u.im| ≤ Y → |v.im| ≤ Y → |u.re| ≤ R → |v.re| ≤ R →
      ‖faddeevPhi b (t + u) / faddeevPhi b (t + v)‖ ≤
        K * Real.exp (-(2 * π * max t 0 * (u.im - v.im))) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_strip hb hY
  refine ⟨K * K * Real.exp (4 * π * |R| * |Y|), by positivity, fun t u v hu hv hur hvr => ?_⟩
  have h1 := (hK (t + u) (by simpa using hu)).1
  have h2 := (hK (t + v) (by simpa using hv)).2
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add] at h1 h2
  rw [div_eq_mul_inv, norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (K * K) (Real.exp (4 * π * |R| * |Y|)),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have e1 : |(max (t + u.re) 0 - max t 0) * u.im| ≤ |R| * |Y| := by
    rw [abs_mul]
    exact mul_le_mul ((abs_max_add_zero_sub_le t u.re).trans (hur.trans (le_abs_self R)))
      (hu.trans (le_abs_self Y)) (abs_nonneg _) (abs_nonneg _)
  have e2 : |(max (t + v.re) 0 - max t 0) * v.im| ≤ |R| * |Y| := by
    rw [abs_mul]
    exact mul_le_mul ((abs_max_add_zero_sub_le t v.re).trans (hvr.trans (le_abs_self R)))
      (hv.trans (le_abs_self Y)) (abs_nonneg _) (abs_nonneg _)
  obtain ⟨e1, -⟩ := abs_le.1 e1
  obtain ⟨-, e2⟩ := abs_le.1 e2
  nlinarith [Real.pi_pos]

/-- The integrand of the beta integral decays exponentially at both ends of a line in a substrip,
uniformly in bounded sets of parameters. -/
theorem exists_bound_betaIntegrand {b Y : ℝ} (hb : 0 < b) (hY : Y < phiHalfWidth b) (R : ℝ)
    (a c : ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t y : ℝ) (w : ℂ), |a.im + y| ≤ Y → |c.im + y| ≤ Y →
      |y| * |w.re| ≤ R → ∀ m : ℝ, m ≤ -w.im → m ≤ a.im - c.im + w.im →
        ‖betaIntegrand b a c w (t + y * I)‖ ≤ K * Real.exp (-(2 * π * m) * |t|) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_phiRatio hb hY (max |a.re| |c.re|)
  refine ⟨K * Real.exp (2 * π * R), by positivity, fun t y w ha hc hR m hm1 hm2 => ?_⟩
  have h := hK t (a + y * I) (c + y * I) (by simpa using ha) (by simpa using hc)
    (by simp) (by simp)
  rw [show (a + y * I).im - (c + y * I).im = a.im - c.im by simp] at h
  rw [betaIntegrand, norm_mul, norm_exp_two_pi_I_mul, add_assoc, add_assoc,
    add_comm ((y : ℂ) * I) a, add_comm ((y : ℂ) * I) c]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im, mul_zero,
    sub_zero, add_zero, mul_one, zero_add]
  have hy : -(w.re * y) ≤ R := by
    refine le_trans ?_ hR
    rw [← abs_mul, mul_comm w.re]
    exact neg_le_abs _
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, abs_of_nonpos ht]
    nlinarith [mul_le_mul_of_nonneg_left hy Real.two_pi_pos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 (neg_nonneg.2 ht))
        Real.two_pi_pos.le]
  · rw [max_eq_left ht, abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left hy Real.two_pi_pos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 ht) Real.two_pi_pos.le]

/-- The integrand of the beta integral is holomorphic where both arguments are in the strip. -/
theorem differentiableAt_betaIntegrand {b : ℝ} (hb : 0 < b) {a c w z : ℂ}
    (ha : |(z + a).im| < phiHalfWidth b) (hc : |(z + c).im| < phiHalfWidth b) :
    DifferentiableAt ℂ (betaIntegrand b a c w) z := by
  unfold betaIntegrand
  refine DifferentiableAt.mul (DifferentiableAt.div ?_ ?_ (faddeevPhi_ne_zero' hb hc))
    (by fun_prop)
  · exact (differentiableAt_faddeevPhi' hb ha).comp z (differentiableAt_id.add_const a)
  · exact (differentiableAt_faddeevPhi' hb hc).comp z (differentiableAt_id.add_const c)

/-- The integrand is continuous along a line in the strip. -/
theorem continuous_betaIntegrand_line {b y : ℝ} (hb : 0 < b) {a c w : ℂ}
    (ha : |a.im + y| < phiHalfWidth b) (hc : |c.im + y| < phiHalfWidth b) :
    Continuous fun t : ℝ => betaIntegrand b a c w (t + y * I) :=
  continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + y * I)
      (differentiableAt_betaIntegrand hb (by simpa [add_comm] using ha)
        (by simpa [add_comm] using hc)).continuousAt
      (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + y * I).continuousAt

/-- The integrand is integrable along the real line. -/
theorem integrable_betaIntegrand {b : ℝ} (hb : 0 < b) {a c w : ℂ}
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b)
    (hw : w.im < 0) (hw' : 0 < a.im - c.im + w.im) :
    Integrable fun t : ℝ => betaIntegrand b a c w t := by
  obtain ⟨K, -, hK⟩ := exists_bound_betaIntegrand hb (max_lt ha hc) 0 a c
  have h0 := continuous_betaIntegrand_line (y := 0) (w := w) hb (by simpa using ha)
    (by simpa using hc)
  simp only [ofReal_zero, zero_mul, add_zero] at h0
  have hm : 0 < min (-w.im) (a.im - c.im + w.im) := lt_min (neg_pos.2 hw) hw'
  refine ((integrable_exp_neg_mul_abs (a := 2 * π * min (-w.im) (a.im - c.im + w.im))
    (by positivity)).const_mul K).mono' h0.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simpa using hK t 0 w (by simp) (by simp) (by simp) _ (min_le_left _ _) (min_le_right _ _)

/-- The value at a translated point. -/
theorem betaIntegrand_add (b : ℝ) (a c w z s : ℂ) :
    betaIntegrand b a c w (z + s) =
      exp (2 * π * I * w * s) * betaIntegrand b (a + s) (c + s) w z := by
  simp only [betaIntegrand]
  rw [mul_add, exp_add, add_assoc, add_comm s a, add_assoc, add_comm s c]
  ring

/-- A bound of an imaginary part between two values inside the strip. -/
theorem abs_add_le_max_of_mem {x s y : ℝ} (hy : y ∈ Icc 0 s) :
    |x + y| ≤ max |x| |x + s| := by
  rcases le_total 0 (x + y) with h | h
  · rw [abs_of_nonneg h]
    exact le_max_of_le_right (le_trans (by linarith [hy.2]) (le_abs_self _))
  · rw [abs_of_nonpos h]
    exact le_max_of_le_left (le_trans (by linarith [hy.1]) (neg_le_abs _))

/-- Moving the line: translating both parameters by `is` multiplies the beta integral by
`exp (2πws)`. -/
theorem betaIntegral_translate {b : ℝ} (hb : 0 < b) {a c w : ℂ} {s : ℝ} (hs : 0 < s)
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b)
    (ha' : |a.im + s| < phiHalfWidth b) (hc' : |c.im + s| < phiHalfWidth b)
    (hw : w.im < 0) (hw' : 0 < a.im - c.im + w.im) :
    betaIntegral b (a + s * I) (c + s * I) w = exp (2 * π * w * s) * betaIntegral b a c w := by
  obtain ⟨K, -, hK⟩ := exists_bound_betaIntegrand hb
    (max_lt (max_lt ha ha') (max_lt hc hc')) (s * |w.re|) a c
  set m := min (-w.im) (a.im - c.im + w.im)
  have hm : 0 < m := lt_min (neg_pos.2 hw) hw'
  have hYa : ∀ y ∈ Icc (0 : ℝ) s,
      |a.im + y| ≤ max (max |a.im| |a.im + s|) (max |c.im| |c.im + s|) := fun y hy =>
    (abs_add_le_max_of_mem hy).trans (le_max_left _ _)
  have hYc : ∀ y ∈ Icc (0 : ℝ) s,
      |c.im + y| ≤ max (max |a.im| |a.im + s|) (max |c.im| |c.im + s|) := fun y hy =>
    (abs_add_le_max_of_mem hy).trans (le_max_right _ _)
  have hbd : ∀ t y : ℝ, y ∈ Icc (0 : ℝ) s →
      ‖betaIntegrand b a c w (t + y * I)‖ ≤ K * Real.exp (-(2 * π * m) * |t|) := fun t y hy =>
    hK t y w (hYa y hy) (hYc y hy)
      (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hy.1], hy.2⟩) (abs_nonneg _)) m
      (min_le_left _ _) (min_le_right _ _)
  have hint : ∀ y ∈ Icc (0 : ℝ) s,
      Integrable fun t : ℝ => betaIntegrand b a c w (t + y * I) := fun y hy =>
    ((integrable_exp_neg_mul_abs (a := 2 * π * m) (by positivity)).const_mul K).mono'
      (continuous_betaIntegrand_line hb ((abs_add_le_max_of_mem hy).trans_lt (max_lt ha ha'))
        ((abs_add_le_max_of_mem hy).trans_lt (max_lt hc hc'))).aestronglyMeasurable
      (Eventually.of_forall fun t => hbd t y hy)
  have hB : Tendsto (fun R : ℝ => K * Real.exp (-(2 * π * m) * |R|)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (by
        have : 0 < 2 * π * m := by positivity
        linarith : -(2 * π * m) < 0))).const_mul K)
  have hzero := Complex.integral_lineDiff_eq_sum_residues (f := betaIntegrand b a c w) (a := 0)
    (b := s) (S := ∅) (c := fun _ => 0) (d := fun _ => 0) hs (by simp)
    (fun z hz _ => differentiableAt_betaIntegrand hb
      (by
        rw [add_im, add_comm]
        exact (abs_add_le_max_of_mem hz).trans_lt (max_lt ha ha'))
      (by
        rw [add_im, add_comm]
        exact (abs_add_le_max_of_mem hz).trans_lt (max_lt hc hc')))
    (by simp) (hint 0 ⟨le_rfl, hs.le⟩) (hint s ⟨hs.le, le_rfl⟩) hB
    (Eventually.of_forall fun R y hy => ⟨hbd R y hy, by simpa using hbd (-R) y hy⟩)
  simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_empty, mul_zero] at hzero
  rw [sub_eq_zero] at hzero
  rw [betaIntegral, betaIntegral, hzero, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [betaIntegrand_add b a c w t, ← mul_assoc, ← exp_add]
  rw [show 2 * (π : ℂ) * w * s + 2 * π * I * w * (s * I) =
    2 * π * w * s * (1 + I * I) by ring, I_mul_I]
  simp

/-- The beta integral is holomorphic in the frequency. -/
theorem differentiableAt_betaIntegral {b : ℝ} (hb : 0 < b) {a c w₀ : ℂ}
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b)
    (hw : w₀.im < 0) (hw' : 0 < a.im - c.im + w₀.im) :
    DifferentiableAt ℂ (betaIntegral b a c) w₀ := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_betaIntegrand hb (max_lt ha hc) 0 a c
  set m := min (-w₀.im) (a.im - c.im + w₀.im)
  have hm : 0 < m := lt_min (neg_pos.2 hw) hw'
  have hball : ∀ w ∈ Metric.ball w₀ (m / 2),
      m / 2 ≤ -w.im ∧ m / 2 ≤ a.im - c.im + w.im := fun w hwb => by
    have h := (abs_im_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.1 hwb)
    rw [sub_im, abs_lt] at h
    have h1 : m ≤ -w₀.im := min_le_left _ _
    have h2 : m ≤ a.im - c.im + w₀.im := min_le_right _ _
    constructor <;> linarith [h.1, h.2]
  have hcont : ∀ w : ℂ, Continuous fun t : ℝ => betaIntegrand b a c w t := fun w => by
    simpa using continuous_betaIntegrand_line (y := 0) (w := w) hb (by simpa using ha)
      (by simpa using hc)
  have hbd : ∀ (t : ℝ), ∀ w ∈ Metric.ball w₀ (m / 2),
      ‖betaIntegrand b a c w t * (2 * π * I * t)‖ ≤
        2 * π * K * (4 / (2 * π * m)) * Real.exp (-(π * m / 2) * |t|) := fun t w hwb => by
    have h := hK t 0 w (by simp) (by simp) (by simp) _ (hball w hwb).1 (hball w hwb).2
    simp only [ofReal_zero, zero_mul, add_zero] at h
    rw [norm_mul, show ‖2 * (π : ℂ) * I * t‖ = 2 * π * |t| by
      simp [abs_of_pos Real.pi_pos]]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    have hexp := Real.add_one_le_exp (π * m / 2 * |t|)
    have h2 : |t| ≤ 4 / (2 * π * m) * Real.exp (π * m / 2 * |t|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc K * Real.exp (-(2 * π * (m / 2)) * |t|) * (2 * π * |t|)
        = 2 * π * K * (|t| * Real.exp (-(2 * π * (m / 2)) * |t|)) := by ring
      _ ≤ 2 * π * K * (4 / (2 * π * m) * Real.exp (π * m / 2 * |t|) *
          Real.exp (-(2 * π * (m / 2)) * |t|)) := by gcongr
      _ = _ := by
        rw [mul_assoc (4 / (2 * π * m)), ← Real.exp_add]
        ring_nf
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (t : ℝ) => betaIntegrand b a c w t)
    (F' := fun w (t : ℝ) => betaIntegrand b a c w t * (2 * π * I * t))
    (bound := fun t => 2 * π * K * (4 / (2 * π * m)) * Real.exp (-(π * m / 2) * |t|))
    (Metric.ball_mem_nhds w₀ (half_pos hm))
    (Eventually.of_forall fun w => (hcont w).aestronglyMeasurable)
    (integrable_betaIntegrand hb ha hc hw hw')
    ((hcont w₀).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall hbd) ((integrable_exp_neg_mul_abs (by positivity)).const_mul _)
    (Eventually.of_forall fun t w _ => ?_)).2.differentiableAt
  simp only [betaIntegrand]
  refine (((((hasDerivAt_id w).const_mul (2 * (π : ℂ) * I)).mul_const (t : ℂ)).cexp).const_mul
    (faddeevPhi b (t + a) / faddeevPhi b (t + c))).congr_deriv ?_
  simp [mul_assoc]

end StateIntegral
