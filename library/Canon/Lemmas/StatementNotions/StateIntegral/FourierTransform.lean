/-
The Fourier transform of the quantum dilogarithm for a complex parameter.
-/
import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.StateIntegral.BetaKappa

/-!
# The Fourier transform of the quantum dilogarithm for a complex parameter

For a positive parameter the Fourier transform of `1 / Φ_b` is known.  Both sides of the formula are
holomorphic in `b`, so it holds for every `b` with positive real part.

## Main results

* `StatementNotions.StateIntegral.integral_exp_div_faddeevPhiC`
-/

open MeasureTheory Filter Topology Metric AndersenKashaev
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

/-- The point `c = i (b + b⁻¹) / 2`. -/
def centre (b : ℂ) : ℂ :=
  Complex.I * (b + b⁻¹) / 2

/-- The imaginary part of the centre is half the width of the strip. -/
theorem centre_im (b : ℂ) : (centre b).im = width b / 2 := by
  simp [centre, width, -Complex.inv_re]

/-- The difference of the two sides of the formula for the Fourier transform. -/
def fourierDefect (e M b : ℂ) : ℂ :=
  (∫ t : ℝ, Complex.exp (-(2 * π * Complex.I * M * t)) /
      Complex.exp (Complex.faddeevPhiLog b (t + e))) -
    Complex.exp (π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹ + 3) / 12) *
      Complex.exp (2 * π * Complex.I * M * (e + centre b)) *
        Complex.exp (Complex.faddeevPhiLog b (-M + centre b))

variable {b e M : ℂ}

/-- The width is continuous. -/
theorem continuousAt_width (hb : 0 < b.re) : ContinuousAt width b := by
  unfold width
  exact Complex.continuous_re.continuousAt.add
    (Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ (ne_zero_of_re_pos hb)))

/-- The centre is differentiable. -/
theorem differentiableAt_centre (hb : 0 < b.re) : DifferentiableAt ℂ centre b := by
  have := ne_zero_of_re_pos hb
  unfold centre
  fun_prop (disch := assumption)

/-- The logarithm of the quantum dilogarithm is continuous along a line. -/
theorem continuous_faddeevPhiLog_line (hb : 0 < b.re) (he : |e.im| < width b / 2) :
    Continuous fun t : ℝ => Complex.faddeevPhiLog b (t + e) := by
  obtain ⟨-, hd⟩ := isHeight_default hb
  refine continuous_iff_continuousAt.2 fun t => ?_
  simp only [faddeevPhiLog_eq_logPhi]
  exact ContinuousAt.comp (g := logPhi b _) (f := fun t : ℝ => (t : ℂ) + e)
    (hasDerivAt_logPhi hb hd (by simpa using he)).continuousAt (by fun_prop)

/-- The two sides are holomorphic in the parameter. -/
theorem differentiableAt_fourierDefect (hb : 0 < b.re) (he : |e.im| < width b / 2)
    (hM : 0 < M.im) (hM' : M.im < -e.im) : DifferentiableAt ℂ (fourierDefect e M) b := by
  have hb0 := ne_zero_of_re_pos hb
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb0
  unfold fourierDefect
  refine DifferentiableAt.sub ?_ (((by fun_prop (disch := assumption) :
    DifferentiableAt ℂ (fun b : ℂ => Complex.exp (π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹ + 3) / 12))
      b).mul ?_).mul ?_)
  · have hw := width_pos hb
    obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, |e.im| < s * (width b / 2) ∧ s < 1 := by
      refine ⟨(|e.im| / (width b / 2) + 1) / 2, ?_, ?_⟩
      · have : |e.im| / (width b / 2) * (width b / 2) = |e.im| :=
          div_mul_cancel₀ _ (by positivity)
        nlinarith
      · have : |e.im| / (width b / 2) < 1 := (div_lt_one (by positivity)).2 he
        linarith
    obtain ⟨ε, C, hε, hC⟩ := exists_abs_re_faddeevPhiLog_le_nhds hb hs1
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((continuous_const.continuousAt.eventually_lt
        ((continuousAt_width hb).div_const 2 |>.const_mul s) hs).and
          (closedBall_mem_nhds b hε))
    set m := min M.im (-(M.im + e.im)) with hm
    have hm0 : 0 < m := lt_min hM (by linarith)
    refine differentiableAt_integral_of_dominated hρ
      (bound := fun t : ℝ => Real.exp (C + 2 * π * |e.re| * |e.im|) * Real.exp (-(2 * π * m) * |t|))
      (fun a ha => ?_)
      ((_root_.StateIntegral.integrable_exp_neg_mul_abs (by positivity)).const_mul _)
      fun t a ha => ⟨?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hball a ha
      obtain ⟨hre, -⟩ := hC a h2
      exact Continuous.aestronglyMeasurable (Continuous.div (by fun_prop)
        (continuous_faddeevPhiLog_line hre (h1.trans (by nlinarith [width_pos hre]))).cexp
        fun t => Complex.exp_ne_zero _)
    · obtain ⟨h1, h2⟩ := hball a ha
      obtain ⟨hre, -⟩ := hC a h2
      exact (differentiableAt_const _).div (differentiableAt_faddeevPhiLog (ζ := fun _ => t + e) hre
        (by fun_prop) (by simpa using h1.trans (by nlinarith [width_pos hre]))).cexp
        (Complex.exp_ne_zero _)
    · obtain ⟨h1, h2⟩ := hball a ha
      obtain ⟨hre, hb'⟩ := hC a h2
      have h3 := (abs_le.1 (hb' (t + e) (by simpa using h1.le))).1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
        at h3
      rw [norm_div, Complex.norm_exp, Complex.norm_exp, ← Real.exp_sub, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : (-(2 * π * Complex.I * M * t)).re = 2 * π * M.im * t := by
        simp
      rw [h4]
      have e1 : |(max (t + e.re) 0 - max t 0) * e.im| ≤ |e.re| * |e.im| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (_root_.StateIntegral.abs_max_add_zero_sub_le t e.re)
          (abs_nonneg _)
      obtain ⟨-, e1⟩ := abs_le.1 e1
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht] at e1
        rw [abs_of_nonpos ht]
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (min_le_left M.im (-(M.im + e.im)))
          (neg_nonneg.2 ht)]
      · rw [max_eq_left ht] at e1
        rw [abs_of_nonneg ht]
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right
          (min_le_right M.im (-(M.im + e.im))) ht]
  · have := differentiableAt_centre hb
    fun_prop
  · refine (differentiableAt_faddeevPhiLog (ζ := fun b => -M + centre b) hb
      (fun b hb => (differentiableAt_const _).add (differentiableAt_centre hb)) ?_).cexp
    rw [Complex.add_im, Complex.neg_im, centre_im, abs_lt]
    constructor <;> linarith [(abs_lt.1 he).1]

/-- The formula does not change when the parameter is inverted. -/
theorem fourierDefect_inv (e M b : ℂ) : fourierDefect e M b⁻¹ = fourierDefect e M b := by
  simp only [fourierDefect, faddeevPhiLog_inv, centre, inv_inv, inv_pow, add_comm b⁻¹,
    add_comm (b ^ 2)⁻¹]

/-- For a positive parameter the formula is known. -/
theorem fourierDefect_ofReal {r : ℝ} (hr : 0 < r) (he : |e.im| < width r / 2) (hM : 0 < M.im)
    (hM' : M.im < -e.im) : fourierDefect e M r = 0 := by
  wlog hr1 : r ≤ 1 generalizing r
  · rw [← fourierDefect_inv, ← Complex.ofReal_inv]
    exact this (inv_pos.2 hr) (by simpa [width, add_comm] using he)
      (inv_le_one_of_one_le₀ (le_of_not_ge hr1))
  have hw : width r = r + r⁻¹ := by
    rw [width, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re]
  have hc : centre r = (_root_.StateIntegral.phiHalfWidth r : ℂ) * Complex.I := by
    simp only [centre, _root_.StateIntegral.phiHalfWidth]
    push_cast
    ring
  have hlog : ∀ z : ℂ, |z.im| < width r / 2 →
      Complex.exp (Complex.faddeevPhiLog r z) = Complex.faddeevPhi r z := fun z hz => by
    rw [hw] at hz
    rw [faddeevPhiLog_ofReal hr hz, _root_.StateIntegral.faddeevPhi_eq hr hz,
      _root_.StateIntegral.phiLog]
  have h := _root_.StateIntegral.integral_exp_div_faddeevPhi hr hr1 (e := e) (M := M)
    (by rwa [_root_.StateIntegral.phiHalfWidth, ← hw]) hM hM'
  have hk : (starRingEnd ℂ) (_root_.StateIntegral.betaKappa r) =
      Complex.exp (π * Complex.I * ((r : ℂ) ^ 2 + ((r : ℂ) ^ 2)⁻¹ + 3) / 12) := by
    rw [_root_.StateIntegral.betaKappa_eq hr hr1, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [fourierDefect, sub_eq_zero, hlog _ (by
    rw [Complex.add_im, Complex.neg_im, centre_im, abs_lt]
    constructor <;> linarith [(abs_lt.1 he).1]), ← hk, hc, ← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [hlog _ (by simpa using he)]

/-- **The Fourier transform of `1 / Φ_b`** for a parameter with positive real part. -/
theorem integral_exp_div_faddeevPhiC (hb : 0 < b.re) (he : |e.im| < width b / 2) (hM : 0 < M.im)
    (hM' : M.im < -e.im) :
    ∫ t : ℝ, Complex.exp (-(2 * π * Complex.I * M * t)) / Complex.faddeevPhiC b (t + e) =
      Complex.exp (π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹ + 3) / 12) *
        Complex.exp (2 * π * Complex.I * M * (e + centre b)) *
          Complex.faddeevPhiC b (-M + centre b) := by
  have hb0 := ne_zero_of_re_pos hb
  suffices h : fourierDefect e M b = 0 by
    rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (z := -M + centre b) (by
      rw [Complex.add_im, Complex.neg_im, centre_im, abs_lt]
      constructor <;> linarith [(abs_lt.1 he).1]), ← sub_eq_zero, ← h, fourierDefect]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using he)]
  -- the parameter runs along an arc from the positive real line
  obtain ⟨w, hw, hwi⟩ : ∃ w : ℂ, Complex.exp w = b ∧ |w.im| < π / 2 :=
    ⟨Complex.log b, Complex.exp_log hb0, by
      rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)⟩
  have hwidth : ∀ u : ℂ, width (Complex.exp u) / 2 = Real.cosh u.re * Real.cos u.im := fun u => by
    rw [width, ← Complex.exp_neg, Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Real.cos_neg, Real.cosh_eq]
    ring
  set V : Set ℂ := {u | 0 < (Complex.exp u).re ∧ |e.im| < Real.cosh u.re * Real.cos u.im} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const
    (by fun_prop : Continuous fun u : ℂ => (Complex.exp u).re)).inter (isOpen_lt continuous_const
      (by fun_prop : Continuous fun u : ℂ => Real.cosh u.re * Real.cos u.im))
  have hwV : |e.im| < Real.cosh w.re * Real.cos w.im := by rwa [← hwidth, hw]
  have hseg : segment ℝ ((w.re : ℝ) : ℂ) w ⊆ V := by
    rintro u ⟨s, t, hs, ht, hst, rfl⟩
    have hre : (s • ((w.re : ℝ) : ℂ) + t • w).re = w.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
      rw [← add_mul, hst, one_mul]
    have him : (s • ((w.re : ℝ) : ℂ) + t • w).im = t * w.im := by simp
    have hle : |t * w.im| ≤ |w.im| := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have hcos : Real.cos w.im ≤ Real.cos (t * w.im) := by
      rw [← Real.cos_abs w.im, ← Real.cos_abs (t * w.im)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle
    refine ⟨?_, ?_⟩
    · rw [Complex.exp_re, him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 (hle.trans_lt hwi)))
    · rw [hre, him]
      exact hwV.trans_le (mul_le_mul_of_nonneg_left hcos (Real.cosh_pos _).le)
  have han : AnalyticOnNhd ℂ (fun u => fourierDefect e M (Complex.exp u)) V := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => DifferentiableAt.differentiableWithinAt ?_)
      hVo
    exact (differentiableAt_fourierDefect hu.1 (by rw [hwidth]; exact hu.2) hM hM').comp u
      Complex.differentiableAt_exp
  have h := (han.mono hseg).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ _ _) ?_ (right_mem_segment ℝ _ _)
  · simpa [hw] using h
  · refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => ((w.re + r : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝[≠] ((w.re : ℝ) : ℂ))).frequently ?_
    · exact ((by fun_prop : Continuous fun r : ℝ => ((w.re + r : ℝ) : ℂ)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
    · have hmem := hVo.mem_nhds (hseg (left_mem_segment ℝ _ _))
      refine (((by fun_prop : Continuous fun r : ℝ => ((w.re + r : ℝ) : ℂ)).tendsto' 0
        ((w.re : ℝ) : ℂ) (by simp)).mono_left nhdsWithin_le_nhds |>.eventually hmem).frequently.mono
        fun r hr => ?_
      rw [← Complex.ofReal_exp]
      refine fourierDefect_ofReal (Real.exp_pos _) ?_ hM hM'
      rw [Complex.ofReal_exp, hwidth]
      exact hr.2

end StatementNotions.StateIntegral

end
