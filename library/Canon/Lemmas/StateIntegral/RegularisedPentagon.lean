import Canon.Lemmas.StateIntegral.BetaIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The pentagon relation of the regularised quantum dilogarithm

`Φ_b(x + iε) exp (τx)` is integrable for `0 < τ < 2πε` and its Fourier transform is known in closed
form. The product of two of these transforms which occurs in the product of the operators
`g₁(P + X) g₁(P)` is, by the beta integral, the Fourier transform of an elementary expression in
Faddeev's function. This is the scalar content of the pentagon relation.

## Main results

* `StateIntegral.integral_regPhi_mul_exp`
* `StateIntegral.integral_regPhiFourier_mul_exp`
* `StateIntegral.regularised_pentagon`
-/

open MeasureTheory Filter Topology Complex Set
open scoped Real FourierTransform

noncomputable section

namespace StateIntegral

/-- The regularised quantum dilogarithm `Φ_b(x + iε) exp (τx)`. -/
def regPhi (b ε τ x : ℝ) : ℂ :=
  faddeevPhi b (x + ε * I) * exp (τ * x)

/-- The closed form of the Fourier transform of the regularised quantum dilogarithm. -/
def regPhiFourier (b ε τ s : ℝ) : ℂ :=
  betaKappa b / (2 * π) * exp ((phiHalfWidth b - ε) * (s + τ * I)) /
    faddeevPhi b ((s + τ * I) / (2 * π) - phiHalfWidth b * I)

/-- The left factor `exp (εx) / Φ_b(x - iε/2π)` of the regularised pentagon. -/
def pentagonLeft (b ε x : ℝ) : ℂ :=
  exp (ε * x) / faddeevPhi b (x - (ε / (2 * π) : ℝ) * I)

/-- The right factor `Φ_b(x + iε/2π)` of the regularised pentagon. -/
def pentagonRight (b ε x : ℝ) : ℂ :=
  faddeevPhi b (x + (ε / (2 * π) : ℝ) * I)

/-- A continuous integrable function with integrable Fourier transform is recovered from it. -/
theorem integral_exp_mul_of_integral_eq {f F : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable F) (h : ∀ s : ℝ, ∫ x : ℝ, f x * exp (-I * s * x) = 2 * π * F s) (x : ℝ) :
    ∫ s : ℝ, F s * exp (I * s * x) = f x := by
  have e : 𝓕 f = fun w : ℝ => 2 * (π : ℂ) * F (2 * π * w) := funext fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← h]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm (f v)]
    congr 2
    push_cast; ring
  have hint : Integrable (𝓕 f) := by
    rw [e]
    exact (hF.comp_mul_left' Real.two_pi_pos.ne').const_mul _
  have h2 := congrFun (hc.fourierInv_fourier_eq hf hint) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, e] at h2
  rw [← h2]
  set g : ℝ → ℂ := fun s => F s * exp (I * s * x)
  have h3 := Measure.integral_comp_mul_left g (2 * π)
  rw [abs_inv, abs_of_pos Real.two_pi_pos, real_smul] at h3
  calc ∫ s : ℝ, g s = 2 * π * ((((2 * π)⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, g s) := by
        push_cast
        rw [mul_inv_cancel_left₀ (by simp [Real.pi_ne_zero])]
    _ = ∫ w : ℝ, 2 * π * g (2 * π * w) := by rw [← h3, integral_const_mul]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [g, smul_eq_mul]
        push_cast
        ring_nf

variable {b ε τ : ℝ}

/-- Bounds of the regularised function. -/
theorem exists_bound_regPhi (hb : 0 < b) {Y : ℝ} (hY : Y < phiHalfWidth b) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε τ x : ℝ, |ε| ≤ Y → 0 ≤ τ → τ ≤ 2 * π * ε →
      ‖regPhi b ε τ x‖ ≤ K * Real.exp (-(min τ (2 * π * ε - τ)) * |x|) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_strip hb hY
  refine ⟨K, hK0, fun ε τ x hε hτ hτ' => ?_⟩
  have h := (hK (x + ε * I) (by simpa using hε)).1
  rw [show ((x : ℂ) + ε * I).re = x by simp, show ((x : ℂ) + ε * I).im = ε by simp] at h
  rw [regPhi, norm_mul, show ‖exp ((τ : ℂ) * x)‖ = Real.exp (τ * x) by rw [norm_exp]; simp]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  rcases le_total x 0 with h0 | h0
  · rw [max_eq_right h0, abs_of_nonpos h0]
    nlinarith [min_le_left τ (2 * π * ε - τ)]
  · rw [max_eq_left h0, abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right τ (2 * π * ε - τ)) h0]

/-- The regularised function is continuous. -/
theorem continuous_regPhi (hb : 0 < b) (hε : |ε| < phiHalfWidth b) :
    Continuous (regPhi b ε τ) :=
  (continuous_faddeevPhi_line hb hε).mul (by fun_prop)

/-- The regularised function is integrable. -/
theorem integrable_regPhi (hb : 0 < b) (hε : |ε| < phiHalfWidth b) (hτ : 0 < τ)
    (hτ' : τ < 2 * π * ε) : Integrable (regPhi b ε τ) := by
  obtain ⟨K, -, hK⟩ := exists_bound_regPhi hb hε
  exact ((integrable_exp_neg_mul_abs (a := min τ (2 * π * ε - τ))
    (lt_min hτ (sub_pos.2 hτ'))).const_mul K).mono'
    (continuous_regPhi hb hε).aestronglyMeasurable
    (Eventually.of_forall fun x => hK ε τ x le_rfl hτ.le hτ'.le)

/-- The Fourier integral of Faddeev's function, as the limit `c → -∞` of the beta integral. -/
theorem integral_faddeevPhi_mul_exp (hb : 0 < b) {a w : ℂ} (ha : a.im < phiHalfWidth b)
    (ha' : a.im < b⁻¹) (hw : w.im < 0) (hw' : -a.im < w.im) :
    ∫ t : ℝ, faddeevPhi b (t + a) * exp (2 * π * I * w * t) =
      betaKappa b * exp (-2 * π * I * w * (a - phiHalfWidth b * I)) /
        faddeevPhi b (-w - phiHalfWidth b * I) := by
  set h := phiHalfWidth b with hh
  have haa : |a.im| < h := by rw [abs_of_pos (by linarith)]; exact ha
  have h0 : |(0 : ℂ).im| < h := by simpa [hh] using phiHalfWidth_pos hb
  obtain ⟨K₁, -, hK₁⟩ := exists_bound_faddeevPhi_strip hb (phiHalfWidth_pos hb)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_bound_betaIntegrand hb (max_lt haa h0) 0 a 0
  set m := min (-w.im) (a.im + w.im)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  set u := -a + (h : ℂ) * I - w with hu
  set v := -a + (h : ℂ) * I with hv
  have hval : ∀ᶠ L : ℝ in atBot, betaIntegral b a L w =
      betaKappa b * exp (-2 * π * I * w * (a - h * I)) / faddeevPhi b (-w - h * I) *
        (faddeevPhi b (L + u) / faddeevPhi b (L + v)) := Eventually.of_forall fun L => by
    rw [betaIntegral_eq hb (Or.inr (by simpa using ha')) haa (by simpa [hh] using h0) hw
      (by simpa using hw'), betaValue, ← hh,
      show (L : ℂ) - a + h * I - w = L + u by rw [hu]; ring,
      show (L : ℂ) - a + h * I = L + v by rw [hv]; ring]
    ring
  have hR : Tendsto (fun L : ℝ => betaIntegral b a L w) atBot
      (𝓝 (betaKappa b * exp (-2 * π * I * w * (a - h * I)) / faddeevPhi b (-w - h * I))) := by
    rw [tendsto_congr' hval]
    simpa using (tendsto_phiRatio_atBot (a := u) (c := v) hb
      (by
        rw [show u.im = -a.im + h - w.im by simp [hu, hv]]
        rw [abs_lt]; constructor <;> linarith)
      (by
        rw [show v.im = -a.im + h by simp [hv]]
        rw [abs_lt]; constructor <;> linarith)).const_mul
      (betaKappa b * exp (-2 * π * I * w * (a - h * I)) / faddeevPhi b (-w - h * I))
  refine tendsto_nhds_unique ?_ hR
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => K₁ * K₁ * (K₂ * Real.exp (-(2 * π * m) * |t|))) ?_ ?_
    (((integrable_exp_neg_mul_abs (a := 2 * π * m) (by positivity)).const_mul _).const_mul _) ?_
  · refine Eventually.of_forall fun L => ?_
    have := continuous_betaIntegrand_line (y := 0) (a := a) (c := (L : ℂ)) (w := w) hb
      (by simpa using haa) (by simpa [hh] using h0)
    simpa using this.aestronglyMeasurable
  · refine Eventually.of_forall fun L => Eventually.of_forall fun t => ?_
    have e : betaIntegrand b a L w t =
        betaIntegrand b a 0 w t * (faddeevPhi b t / faddeevPhi b (t + L)) := by
      have := faddeevPhi_ne_zero' hb (z := (t : ℂ)) (by simpa using phiHalfWidth_pos hb)
      simp only [betaIntegrand, add_zero]
      field_simp
    rw [e, norm_mul, norm_div, div_eq_mul_inv, ← norm_inv, mul_comm (K₁ * K₁)]
    have b1 := (hK₁ (t : ℂ) (by simp)).1
    have b2 := (hK₁ ((t : ℂ) + L) (by simp)).2
    simp only [ofReal_im, add_im, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at b1 b2
    refine mul_le_mul ?_ (mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1))
      (by positivity) (by positivity)
    simpa using hK₂ t 0 w (by simp) (by simp) (by simp) m (min_le_left _ _)
      ((min_le_right _ _).trans_eq (by simp))
  · refine Eventually.of_forall fun t => ?_
    have hc : Tendsto (fun L : ℝ => faddeevPhi b ((t : ℂ) + L)) atBot (𝓝 1) := by
      have h1 := tendsto_phiRatio_atBot (a := (t : ℂ)) (c := (t : ℂ)) hb
        (by simpa [hh] using h0) (by simpa [hh] using h0)
      have h2 := ((continuous_exp.tendsto _).comp
        (tendsto_phiLog hb (d := (t : ℂ)) (by simpa [phiHalfWidth] using phiHalfWidth_pos hb))).comp
        tendsto_neg_atBot_atTop
      rw [exp_zero] at h2
      refine h2.congr fun L => ?_
      simp only [Function.comp_apply, ofReal_neg, neg_neg]
      rw [add_comm (L : ℂ)]
      exact (faddeevPhi_eq hb (by simpa [phiHalfWidth] using phiHalfWidth_pos hb)).symm
    simpa only [betaIntegrand, div_one, Pi.div_apply] using!
      (((tendsto_const_nhds (x := faddeevPhi b ((t : ℂ) + a))).div hc one_ne_zero).mul_const
        (exp (2 * π * I * w * t)))

/-- The Fourier transform of the regularised quantum dilogarithm. -/
theorem integral_regPhi_mul_exp (hb : 0 < b) (hε : ε < phiHalfWidth b) (hε' : ε < b⁻¹)
    (hτ : 0 < τ) (hτ' : τ < 2 * π * ε) (s : ℝ) :
    ∫ x : ℝ, regPhi b ε τ x * exp (-I * s * x) = 2 * π * regPhiFourier b ε τ s := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set w : ℂ := -(s + τ * I) / (2 * π) with hw
  have hwi : w.im = -τ / (2 * π) := by
    rw [hw, show -((s : ℂ) + τ * I) / (2 * π) = ((-s / (2 * π) : ℝ) : ℂ) +
      ((-τ / (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
      add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  have h := integral_faddeevPhi_mul_exp hb (a := (ε : ℂ) * I) (w := w) (by simpa using hε)
    (by simpa using hε') (by rw [hwi]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hτ) Real.two_pi_pos)
    (by rw [hwi, mul_I_im, ofReal_re, lt_div_iff₀ Real.two_pi_pos]; linarith)
  have e : (fun x : ℝ => regPhi b ε τ x * exp (-I * s * x)) =
      fun x : ℝ => faddeevPhi b (x + ε * I) * exp (2 * π * I * w * x) := funext fun x => by
    rw [regPhi, mul_assoc, ← exp_add]
    congr 2
    rw [hw]; field_simp
    linear_combination ((τ : ℂ) * x) * I_sq
  rw [e, h, regPhiFourier, show -w - phiHalfWidth b * I =
    ((s : ℂ) + τ * I) / (2 * π) - phiHalfWidth b * I by rw [hw]; ring,
    show -2 * (π : ℂ) * I * w * (ε * I - phiHalfWidth b * I) =
      (phiHalfWidth b - ε) * (s + τ * I) by
    rw [hw]; field_simp
    linear_combination (((s : ℂ) + τ * I) * (ε - phiHalfWidth b)) * I_sq]
  field_simp

/-- The imaginary part of the argument in the closed form of the Fourier transform. -/
theorem im_regPhiFourier_arg (b τ s : ℝ) :
    (((s : ℂ) + τ * I) / (2 * π) - phiHalfWidth b * I).im = τ / (2 * π) - phiHalfWidth b := by
  rw [show ((s : ℂ) + τ * I) / (2 * π) = ((s / (2 * π) : ℝ) : ℂ) + ((τ / (2 * π) : ℝ) : ℂ) * I by
    push_cast; ring, sub_im, add_im, ofReal_im, mul_I_im, mul_I_im, ofReal_re, ofReal_re,
    zero_add]

/-- The closed form of the Fourier transform is continuous. -/
theorem continuous_regPhiFourier (hb : 0 < b) (hτ : 0 < τ)
    (hτ' : τ < 2 * π * phiHalfWidth b) : Continuous (regPhiFourier b ε τ) := by
  have him : ∀ s : ℝ, |(((s : ℂ) + τ * I) / (2 * π) - phiHalfWidth b * I).im| < phiHalfWidth b :=
    fun s => by
      have h1 : τ / (2 * π) < phiHalfWidth b := by
        rw [div_lt_iff₀ Real.two_pi_pos]; linarith
      rw [im_regPhiFourier_arg, abs_lt]
      constructor <;> linarith [div_pos hτ Real.two_pi_pos]
  refine Continuous.div (by fun_prop) (continuous_iff_continuousAt.2 fun s => ?_)
    fun s => faddeevPhi_ne_zero' hb (him s)
  exact ContinuousAt.comp
    (f := fun s : ℝ => ((s : ℂ) + τ * I) / (2 * π) - phiHalfWidth b * I)
    (differentiableAt_faddeevPhi' hb (him s)).continuousAt (by fun_prop)

/-- The Fourier transform of the regularised function decays exponentially. -/
theorem exists_bound_regPhiFourier (hb : 0 < b) (hε' : ε < phiHalfWidth b)
    (hτ : 0 < τ) (hτ' : τ < 2 * π * ε) :
    ∃ C m : ℝ, 0 < m ∧ ∀ s : ℝ, ‖regPhiFourier b ε τ s‖ ≤ C * Real.exp (-m * |s|) := by
  set h := phiHalfWidth b with hh
  have h1 : τ / (2 * π) < ε := by rw [div_lt_iff₀ Real.two_pi_pos]; linarith
  have h2 := div_pos hτ Real.two_pi_pos
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_strip hb (Y := h - τ / (2 * π)) (by linarith)
  refine ⟨‖betaKappa b / (2 * π)‖ * K, min (ε - τ / (2 * π)) (h - ε),
    lt_min (by linarith) (by linarith), fun s => ?_⟩
  have hi := im_regPhiFourier_arg b τ s
  rw [← hh] at hi
  have b1 := (hK (((s : ℂ) + τ * I) / (2 * π) - h * I)
    (by rw [hi, abs_of_nonpos (by linarith)]; linarith)).2
  rw [hi, show (((s : ℂ) + τ * I) / (2 * π) - h * I).re = s / (2 * π) by
    rw [show ((s : ℂ) + τ * I) / (2 * π) = ((s / (2 * π) : ℝ) : ℂ) + ((τ / (2 * π) : ℝ) : ℂ) * I by
      push_cast; ring, sub_re, add_re, ofReal_re, mul_I_re, mul_I_re, ofReal_im, ofReal_im]
    ring] at b1
  rw [regPhiFourier, ← hh, div_eq_mul_inv _ (faddeevPhi b _), norm_mul, norm_mul, mul_assoc,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show ‖exp (((h : ℂ) - ε) * (s + τ * I))‖ = Real.exp ((h - ε) * s) by rw [norm_exp]; simp]
  refine (mul_le_mul_of_nonneg_left b1 (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  rcases le_total s 0 with h0 | h0
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h0 Real.two_pi_pos.le), abs_of_nonpos h0]
    nlinarith [min_le_right (ε - τ / (2 * π)) (h - ε)]
  · rw [max_eq_left (div_nonneg h0 Real.two_pi_pos.le), abs_of_nonneg h0,
      mul_div_cancel₀ _ Real.two_pi_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (ε - τ / (2 * π)) (h - ε)) h0]

/-- The Fourier transform of the regularised function is integrable. -/
theorem integrable_regPhiFourier (hb : 0 < b) (hε' : ε < phiHalfWidth b)
    (hτ : 0 < τ) (hτ' : τ < 2 * π * ε) : Integrable (regPhiFourier b ε τ) := by
  obtain ⟨C, m, hm, hC⟩ := exists_bound_regPhiFourier hb hε' hτ hτ'
  exact ((integrable_exp_neg_mul_abs hm).const_mul C).mono'
    (continuous_regPhiFourier hb hτ (hτ'.trans
      (mul_lt_mul_of_pos_left hε' Real.two_pi_pos))).aestronglyMeasurable
    (Eventually.of_forall hC)

/-- The regularised function is the inverse transform of the closed form. -/
theorem integral_regPhiFourier_mul_exp (hb : 0 < b) (hε : 0 < ε) (hε' : ε < phiHalfWidth b)
    (hε'' : ε < b⁻¹) (hτ : 0 < τ) (hτ' : τ < 2 * π * ε) (x : ℝ) :
    ∫ s : ℝ, regPhiFourier b ε τ s * exp (I * s * x) = regPhi b ε τ x :=
  integral_exp_mul_of_integral_eq (continuous_regPhi hb (by rwa [abs_of_pos hε]))
    (integrable_regPhi hb (by rwa [abs_of_pos hε]) hτ hτ')
    (integrable_regPhiFourier hb hε' hτ hτ')
    (integral_regPhi_mul_exp hb hε' hε'' hτ hτ') x

/-- **The regularised pentagon relation**, as an identity of functions: the coefficient of
`U(s)` in `g₁(P + X) g₁(P)` is that of `U(s)` in a multiple of `m(X) g₂(P) p(X)`. -/
theorem regularised_pentagon (hb : 0 < b) (hε : 0 < ε) (hε' : ε < phiHalfWidth b)
    (hε'' : ε < b⁻¹) (s x : ℝ) :
    ∫ c : ℝ, regPhiFourier b ε ε c * regPhiFourier b ε ε (s - c) *
        exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π))) * exp (I * c * x) =
      exp (-(I * ε ^ 2 / (4 * π))) * regPhiFourier b ε (2 * ε) s *
        (pentagonLeft b ε (x - s / (2 * π)) * pentagonRight b ε x) := by
  set h := phiHalfWidth b with hh
  set e := ε / (2 * π) with he
  have hπ2 : (2 : ℝ) < π := by linarith [Real.pi_gt_three]
  have he0 : 0 < e := div_pos hε Real.two_pi_pos
  have he1 : e < ε := by rw [he, div_lt_iff₀ Real.two_pi_pos]; nlinarith
  have he2 : 2 * e < ε := by
    rw [he, mul_div_assoc', div_lt_iff₀ Real.two_pi_pos]; nlinarith
  set a : ℂ := (e : ℂ) * I with ha
  set d : ℂ := ((-s / (2 * π) : ℝ) : ℂ) - (e : ℂ) * I with hd
  have hai : a.im = e := by simp [ha]
  have hdi : d.im = -e := by rw [hd, sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub]
  set C : ℂ := exp (-(I * ε ^ 2 / (4 * π))) * regPhiFourier b ε (2 * ε) s *
    exp (-(ε * s) / (2 * π)) with hC
  set q : ℝ → ℂ := fun y => exp (-(I * ε ^ 2 / (4 * π))) * regPhiFourier b ε (2 * ε) s *
        (pentagonLeft b ε (y - s / (2 * π)) * pentagonRight b ε y) with hq
  set wf : ℝ → ℂ := fun c => -((c : ℂ) + ε * I) / (2 * π) with hwf
  have hwi : ∀ c, (wf c).im = -e := fun c => by
    rw [hwf]; simp only
    rw [show -((c : ℂ) + ε * I) / (2 * π) = ((-c / (2 * π) : ℝ) : ℂ) + ((-e : ℝ) : ℂ) * I by
      rw [he]; push_cast; ring, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hqJ : ∀ c y : ℝ, q y * exp (-I * c * y) = C * betaIntegrand b a d (wf c) y := fun c y => by
    simp only [hq, pentagonLeft, pentagonRight, betaIntegrand, ← he, hC, ← ha]
    rw [show ((y - s / (2 * π) : ℝ) : ℂ) - (e : ℂ) * I = y + d by rw [hd]; push_cast; ring]
    have e1 : exp (ε * ((y - s / (2 * π) : ℝ) : ℂ)) * exp (-I * c * y) =
        exp (-(ε * s) / (2 * π)) * exp (2 * π * I * wf c * y) := by
      rw [← exp_add, ← exp_add]; congr 1
      rw [hwf]; push_cast; field_simp
      linear_combination (2 * (π : ℂ) * ε * y) * I_sq
    linear_combination (exp (-(I * ε ^ 2 / (4 * π))) * regPhiFourier b ε (2 * ε) s *
      faddeevPhi b ((y : ℂ) + a) * (faddeevPhi b ((y : ℂ) + d))⁻¹) * e1
  have hha : |a.im| < h := by rw [hai, abs_of_pos he0]; linarith
  have hhd : |d.im| < h := by rw [hdi, abs_neg, abs_of_pos he0]; linarith
  have hqint : Integrable q := by
    have h1 := (integrable_betaIntegrand hb (w := wf 0) hha hhd (by rw [hwi]; linarith)
      (by rw [hwi, hai, hdi]; linarith)).const_mul C
    refine h1.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [← hqJ 0 y]; simp
  have hqc : Continuous q := by
    have h1 : Continuous fun y : ℝ => C * betaIntegrand b a d (wf 0) y := by
      have h0 := continuous_betaIntegrand_line (y := 0) (a := a) (c := d) (w := wf 0) hb
        (by simpa using hha) (by simpa using hhd)
      simp only [ofReal_zero, zero_mul, add_zero] at h0
      exact continuous_const.mul h0
    refine h1.congr fun y => ?_
    rw [← hqJ 0 y]; simp
  set F : ℝ → ℂ := fun c => regPhiFourier b ε ε c * regPhiFourier b ε ε (s - c) *
      exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π))) with hF
  have hτ : ε < 2 * π * ε := lt_mul_of_one_lt_left hε (by linarith)
  have hFint : Integrable F := by
    obtain ⟨K, m, hm, hK⟩ := exists_bound_regPhiFourier hb hε' hε hτ
    have hc := continuous_regPhiFourier (ε := ε) hb hε
      (hτ.trans (mul_lt_mul_of_pos_left hε' Real.two_pi_pos))
    refine Integrable.mul_bdd (c := 1) ((integrable_regPhiFourier hb hε' hε hτ).mul_bdd
      (c := K) ((hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun c => ?_)) (by fun_prop) (Eventually.of_forall fun c => ?_)
    · have hK0 : 0 ≤ K := by
        have := (norm_nonneg _).trans (hK 0)
        simpa using this
      exact (hK _).trans (mul_le_of_le_one_right hK0
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (s - c)])))
    · rw [show I * ((c : ℂ) ^ 2 / (4 * π) - c * s / (2 * π)) =
        ((c ^ 2 / (4 * π) - c * s / (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
  refine integral_exp_mul_of_integral_eq hqc hqint hFint (fun c => ?_) x
  rw [integral_congr_ae (Eventually.of_forall (hqJ c)), integral_const_mul]
  rw [show (∫ y : ℝ, betaIntegrand b a d (wf c) y) = betaIntegral b a d (wf c) from rfl,
    betaIntegral_eq hb (Or.inr (by rw [hai, hdi]; linarith)) hha hhd (by rw [hwi]; linarith)
      (by rw [hwi, hai, hdi]; linarith)]
  -- the three arguments of the closed forms
  set u₁ := ((c : ℂ) + ε * I) / (2 * π) - h * I with hu₁
  set u₂ := (((s - c : ℝ) : ℂ) + ε * I) / (2 * π) - h * I with hu₂
  set u₃ := ((s : ℂ) + (2 * ε : ℝ) * I) / (2 * π) - h * I with hu₃
  have i₂ : |u₂.im| < h := by
    rw [hu₂, im_regPhiFourier_arg b, ← he, ← hh, abs_lt]; constructor <;> linarith
  have i₃ : |u₃.im| < h := by
    rw [hu₃, im_regPhiFourier_arg b, ← hh, mul_div_assoc, ← he, abs_lt]; constructor <;> linarith
  have i₁ : |u₁.im| < h := by
    rw [hu₁, im_regPhiFourier_arg b, ← he, ← hh, abs_lt]; constructor <;> linarith
  have p1 : -wf c - h * I = u₁ := by rw [hwf, hu₁]; ring
  have p2 : d - a + h * I - wf c = -u₂ := by
    rw [hd, ha, hwf, hu₂, he]; push_cast; ring
  have p3 : d - a + h * I = -u₃ := by rw [hd, ha, hu₃, he]; push_cast; ring
  have q2 := faddeevPhi_mul_neg' hb i₂
  have q3 := faddeevPhi_mul_neg' hb i₃
  have n₁ := faddeevPhi_ne_zero' hb i₁
  have n₂ := faddeevPhi_ne_zero' hb i₂
  have n₃ := faddeevPhi_ne_zero' hb i₃
  have n₀ : faddeevPhi b 0 ≠ 0 := faddeevPhi_ne_zero' hb (by simpa using phiHalfWidth_pos hb)
  simp only [hF, regPhiFourier, betaValue, hC, ← hh, ← hu₁, ← hu₂, ← hu₃]
  rw [p2, p3, p1]
  rw [eq_div_of_mul_eq n₂ ((mul_comm _ _).trans q2), eq_div_of_mul_eq n₃ ((mul_comm _ _).trans q3)]
  have key : exp (-(I * ε ^ 2 / (4 * π))) * exp (((h : ℂ) - ε) * (s + (2 * ε : ℝ) * I)) *
      exp (-(ε * s) / (2 * π)) * exp (-2 * π * I * wf c * (a - h * I)) *
      exp (π * I * u₂ ^ 2) =
      exp (((h : ℂ) - ε) * (c + ε * I)) * exp (((h : ℂ) - ε) * ((s - c : ℝ) + ε * I)) *
      exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π))) * exp (π * I * u₃ ^ 2) := by
    simp only [← exp_add]; congr 1
    rw [hwf, hu₂, hu₃, ha, he]; push_cast; field_simp
    linear_combination (-4 * I * (ε : ℂ) ^ 2 - 8 * ε * s) * I_sq
  have n₄ := exp_ne_zero ((π : ℂ) * I * u₃ ^ 2)
  push_cast at key ⊢
  generalize exp (-(I * ε ^ 2 / (4 * π))) = A₁ at key ⊢
  generalize exp (((h : ℂ) - ε) * (s + 2 * ε * I)) = A₂ at key ⊢
  generalize exp (-(ε * (s : ℂ)) / (2 * π)) = A₃ at key ⊢
  generalize exp (-2 * π * I * wf c * (a - h * I)) = A₄ at key ⊢
  generalize exp (π * I * u₂ ^ 2) = A₅ at key ⊢
  generalize exp (π * I * u₃ ^ 2) = A₆ at key n₄ ⊢
  generalize exp (((h : ℂ) - ε) * (c + ε * I)) = A₇ at key ⊢
  generalize exp (((h : ℂ) - ε) * ((s : ℂ) - c + ε * I)) = A₈ at key ⊢
  generalize exp (I * ((c : ℂ) ^ 2 / (4 * π) - c * s / (2 * π))) = A₉ at key ⊢
  generalize faddeevPhi b u₁ = P₁ at n₁ ⊢
  generalize faddeevPhi b u₂ = P₂ at n₂ ⊢
  generalize faddeevPhi b u₃ = P₃ at n₃ ⊢
  generalize faddeevPhi b 0 = P₀ at n₀ ⊢
  field_simp
  linear_combination (betaKappa b) ^ 2 * key

/-- The three factors of the regularised relation are bounded, uniformly in the regularisation. -/
theorem exists_bound_pentagon_factors (hb : 0 < b) {Y : ℝ} (hY : Y < phiHalfWidth b) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε x : ℝ, 0 ≤ ε → ε ≤ Y →
      ‖regPhi b ε ε x‖ ≤ K ∧ ‖regPhi b ε (2 * ε) x‖ ≤ K ∧
        ‖pentagonLeft b ε x‖ ≤ K ∧ ‖pentagonRight b ε x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_regPhi hb hY
  obtain ⟨K', hK'0, hK'⟩ := exists_bound_faddeevPhi_strip hb hY
  refine ⟨max K K', lt_max_of_lt_left hK0, fun ε x h0 h1 => ?_⟩
  have hπ : (2 : ℝ) ≤ 2 * π := by nlinarith [Real.two_le_pi]
  have hreg : ∀ τ, 0 ≤ τ → τ ≤ 2 * π * ε → ‖regPhi b ε τ x‖ ≤ K := fun τ h2 h3 =>
    (hK ε τ x (by rwa [abs_of_nonneg h0]) h2 h3).trans (mul_le_of_le_one_right hK0.le
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x, le_min h2 (sub_nonneg.2 h3)])))
  have he : 0 ≤ ε / (2 * π) := div_nonneg h0 Real.two_pi_pos.le
  have he' : ε / (2 * π) ≤ Y := (div_le_self h0 (by linarith)).trans h1
  refine ⟨(hreg ε h0 (by nlinarith)).trans (le_max_left _ _),
    (hreg _ (by linarith) (mul_le_mul_of_nonneg_right hπ h0)).trans (le_max_left _ _), ?_, ?_⟩
  · have h := (hK' ((x : ℂ) - (ε / (2 * π) : ℝ) * I)
      (by rw [show ((x : ℂ) - (ε / (2 * π) : ℝ) * I).im = -(ε / (2 * π)) by
          rw [sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub], abs_neg,
        abs_of_nonneg he]; exact he')).2
    rw [show ((x : ℂ) - (ε / (2 * π) : ℝ) * I).im = -(ε / (2 * π)) by
          rw [sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub],
      show ((x : ℂ) - (ε / (2 * π) : ℝ) * I).re = x by
          rw [sub_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, sub_zero]] at h
    rw [pentagonLeft, div_eq_mul_inv, norm_mul, show ‖exp ((ε : ℂ) * x)‖ = Real.exp (ε * x) by
      rw [norm_exp]; simp]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine (mul_le_of_le_one_right hK'0.le (Real.exp_le_one_iff.2 ?_)).trans (le_max_right _ _)
    rw [show 2 * π * max x 0 * -(ε / (2 * π)) = -(ε * max x 0) by field_simp]
    nlinarith [le_max_left x 0]
  · have h := (hK' ((x : ℂ) + (ε / (2 * π) : ℝ) * I)
      (by rw [show ((x : ℂ) + (ε / (2 * π) : ℝ) * I).im = ε / (2 * π) by
          rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add],
        abs_of_nonneg he]; exact he')).1
    rw [show ((x : ℂ) + (ε / (2 * π) : ℝ) * I).im = ε / (2 * π) by
          rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add],
      show ((x : ℂ) + (ε / (2 * π) : ℝ) * I).re = x by
          rw [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]] at h
    rw [pentagonRight]
    refine h.trans ((mul_le_of_le_one_right hK'0.le (Real.exp_le_one_iff.2 ?_)).trans
      (le_max_right _ _))
    nlinarith [mul_nonneg (mul_nonneg Real.two_pi_pos.le (le_max_right x 0)) he]

/-- The regularised function tends to Faddeev's function on the real line. -/
theorem tendsto_regPhi (hb : 0 < b) (k x : ℝ) :
    Tendsto (fun ε : ℝ => regPhi b ε (k * ε) x) (𝓝 0) (𝓝 (faddeevPhi b x)) := by
  have h : ContinuousAt (fun ε : ℝ => regPhi b ε (k * ε) x) 0 := by
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact ContinuousAt.comp (f := fun ε : ℝ => (x : ℂ) + ε * I)
      (differentiableAt_faddeevPhi' hb (by simpa using phiHalfWidth_pos hb)).continuousAt
      (by fun_prop)
  simpa [regPhi] using h.tendsto

/-- The left factor tends to the inverse of Faddeev's function. -/
theorem tendsto_pentagonLeft (hb : 0 < b) (x : ℝ) :
    Tendsto (fun ε : ℝ => pentagonLeft b ε x) (𝓝 0) (𝓝 (faddeevPhi b x)⁻¹) := by
  have h : ContinuousAt (fun ε : ℝ => pentagonLeft b ε x) 0 := by
    refine ContinuousAt.div (by fun_prop) ?_ (faddeevPhi_ne_zero' hb
      (by simpa using phiHalfWidth_pos hb))
    exact ContinuousAt.comp (f := fun ε : ℝ => (x : ℂ) - (ε / (2 * π) : ℝ) * I)
      (differentiableAt_faddeevPhi' hb (by simpa using phiHalfWidth_pos hb)).continuousAt
      (by fun_prop)
  simpa [pentagonLeft] using h.tendsto

/-- The right factor tends to Faddeev's function. -/
theorem tendsto_pentagonRight (hb : 0 < b) (x : ℝ) :
    Tendsto (fun ε : ℝ => pentagonRight b ε x) (𝓝 0) (𝓝 (faddeevPhi b x)) := by
  have h : ContinuousAt (fun ε : ℝ => pentagonRight b ε x) 0 :=
    ContinuousAt.comp (f := fun ε : ℝ => (x : ℂ) + (ε / (2 * π) : ℝ) * I)
      (differentiableAt_faddeevPhi' hb (by simpa using phiHalfWidth_pos hb)).continuousAt
      (by fun_prop)
  simpa [pentagonRight] using h.tendsto

end StateIntegral
