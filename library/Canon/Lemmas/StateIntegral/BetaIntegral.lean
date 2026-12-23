import Canon.Lemmas.StateIntegral.BetaIntegrand
import Canon.Lemmas.StateIntegral.PeriodicLiouville

/-!
# Ramanujan's beta integral for Faddeev's quantum dilogarithm

For `a`, `c` in the strip with `d = Im a - Im c` and `-d < Im w < 0`,

`∫ Φ_b(t + a) / Φ_b(t + c) · exp (2πiwt) dt =
  κ exp (-2πiw(a - ih)) Φ_b(c - a + ih - w) / (Φ_b(c - a + ih) Φ_b(-w - ih))`

where `h = (b + b⁻¹) / 2`. Both sides obey the same first-order difference equation in `w` with
step `ib`, so their ratio is periodic and, growing slowly, constant; the limit `w → 0` fixes it.

## Main results

* `StateIntegral.betaIntegral_eq`
-/

open MeasureTheory Filter Topology Complex Set
open scoped Real

noncomputable section

namespace StateIntegral

/-- The constant `κ` of the beta integral. -/
def betaKappa (b : ℝ) : ℂ :=
  -I * b * faddeevPhi b (((b - b⁻¹) / 2 : ℝ) * I)

/-- The closed form of the beta integral. -/
def betaValue (b : ℝ) (a c w : ℂ) : ℂ :=
  betaKappa b * exp (-2 * π * I * w * (a - phiHalfWidth b * I)) *
    faddeevPhi b (c - a + phiHalfWidth b * I - w) /
      (faddeevPhi b (c - a + phiHalfWidth b * I) * faddeevPhi b (-w - phiHalfWidth b * I))

/-- The reciprocal of the part of the closed form which depends on the frequency. -/
def betaQuotient (b : ℝ) (a c w : ℂ) : ℂ :=
  exp (2 * π * I * w * (a - phiHalfWidth b * I)) * faddeevPhi b (-w - phiHalfWidth b * I) /
    faddeevPhi b (c - a + phiHalfWidth b * I - w)

/-- Shifting the denominator down by `ib`. -/
theorem betaIntegral_shift_den {b : ℝ} (hb : 0 < b) {a c w : ℂ}
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b)
    (hc' : c.im + b < phiHalfWidth b) (hw : w.im < 0) (hw' : 0 < a.im - c.im - b + w.im) :
    betaIntegral b a (c + b * I) w =
      betaIntegral b a c w + exp (2 * π * b * (c + b / 2 * I)) * betaIntegral b a c (w - b * I) := by
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hh : phiHalfWidth b = b / 2 + b⁻¹ / 2 := by unfold phiHalfWidth; ring
  have h1 : (w - b * I).im = w.im - b := by simp
  have i1 := integrable_betaIntegrand hb (w := w) ha hc hw (by linarith)
  have i2 := integrable_betaIntegrand hb (w := w - b * I) ha hc (by linarith) (by linarith)
  simp only [betaIntegral]
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [betaIntegrand]
  have hz : |((t : ℂ) + c + b / 2 * I).im| < b⁻¹ / 2 := by
    simp only [add_im, ofReal_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith
  have fe := faddeevPhi_sub_half_mul hb hz
  rw [show (t : ℂ) + c + b / 2 * I - b / 2 * I = t + c by ring,
    show (t : ℂ) + c + b / 2 * I + b / 2 * I = t + (c + b * I) by ring] at fe
  have n1 := faddeevPhi_ne_zero' hb (z := (t : ℂ) + (c + b * I)) (by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith)
  have n2 := faddeevPhi_ne_zero' hb (z := (t : ℂ) + c) (by simpa using hc)
  have e : exp (2 * π * b * (c + b / 2 * I)) * exp (2 * π * I * (w - b * I) * t) =
      exp (2 * π * b * ((t : ℂ) + c + b / 2 * I)) * exp (2 * π * I * w * t) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination (-(2 * (π : ℂ) * b * t)) * I_sq
  rw [mul_left_comm (exp (2 * π * b * (c + b / 2 * I))), e]
  generalize exp (2 * π * b * ((t : ℂ) + c + b / 2 * I)) = X at fe ⊢
  generalize exp (2 * π * I * w * (t : ℂ)) = E
  field_simp
  linear_combination E * faddeevPhi b (t + a) * fe

/-- Shifting the numerator down by `ib`. -/
theorem betaIntegral_shift_num {b : ℝ} (hb : 0 < b) {a c w : ℂ}
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b)
    (ha' : -phiHalfWidth b < a.im - b) (hw : w.im < 0) (hw' : 0 < a.im - c.im - b + w.im) :
    betaIntegral b (a - b * I) c w =
      betaIntegral b a c w + exp (2 * π * b * (a - b / 2 * I)) * betaIntegral b a c (w - b * I) := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  have hh : phiHalfWidth b = b / 2 + b⁻¹ / 2 := by unfold phiHalfWidth; ring
  have h1 : (w - b * I).im = w.im - b := by simp
  have i1 := integrable_betaIntegrand hb (w := w) ha hc hw (by linarith)
  have i2 := integrable_betaIntegrand hb (w := w - b * I) ha hc (by linarith) (by linarith)
  simp only [betaIntegral]
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [betaIntegrand]
  have hz : |((t : ℂ) + a - b / 2 * I).im| < b⁻¹ / 2 := by
    simp only [sub_im, add_im, ofReal_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, I_re,
      I_im]
    rw [abs_lt]; constructor <;> linarith
  have fe := faddeevPhi_sub_half_mul hb hz
  rw [show (t : ℂ) + a - b / 2 * I - b / 2 * I = t + (a - b * I) by ring,
    show (t : ℂ) + a - b / 2 * I + b / 2 * I = t + a by ring] at fe
  have n2 := faddeevPhi_ne_zero' hb (z := (t : ℂ) + c) (by simpa using hc)
  have e : exp (2 * π * b * (a - b / 2 * I)) * exp (2 * π * I * (w - b * I) * t) =
      exp (2 * π * b * ((t : ℂ) + a - b / 2 * I)) * exp (2 * π * I * w * t) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination (-(2 * (π : ℂ) * b * t)) * I_sq
  rw [mul_left_comm (exp (2 * π * b * (a - b / 2 * I))), e, fe]
  ring

/-- Moving the line by any real amount inside the strip. -/
theorem betaIntegral_translate' {b : ℝ} (hb : 0 < b) {a c w : ℂ} (s : ℝ)
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b)
    (ha' : |a.im + s| < phiHalfWidth b) (hc' : |c.im + s| < phiHalfWidth b)
    (hw : w.im < 0) (hw' : 0 < a.im - c.im + w.im) :
    betaIntegral b (a + s * I) (c + s * I) w = exp (2 * π * w * s) * betaIntegral b a c w := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h := betaIntegral_translate hb (a := a + s * I) (c := c + s * I) (w := w) (s := -s)
      (neg_pos.2 hs) (by simpa using ha') (by simpa using hc') (by simpa using ha)
      (by simpa using hc) hw (by simpa using hw')
    rw [show a + s * I + (-s : ℝ) * I = a by push_cast; ring,
      show c + s * I + (-s : ℝ) * I = c by push_cast; ring] at h
    rw [h, ← mul_assoc, ← exp_add]
    push_cast
    simp
  · simp
  · exact betaIntegral_translate hb hs ha hc ha' hc' hw hw'

/-- The closed form transforms in the same way under translations. -/
theorem betaValue_translate (b : ℝ) (a c w : ℂ) (s : ℂ) :
    betaValue b (a + s * I) (c + s * I) w = exp (2 * π * w * s) * betaValue b a c w := by
  simp only [betaValue, add_sub_add_right_eq_sub]
  rw [show -2 * (π : ℂ) * I * w * (a + s * I - phiHalfWidth b * I) =
      2 * π * w * s + -2 * π * I * w * (a - phiHalfWidth b * I) by
    linear_combination (-(2 * (π : ℂ) * w * s)) * I_sq, exp_add]
  ring

section Centred

variable {b : ℝ} {a c w : ℂ}

/-- The difference equation of the quotient: it is unchanged by `w ↦ w - ib`. -/
theorem betaRatio_periodic (hb : 0 < b)
    (hd' : a.im - c.im < 2 * phiHalfWidth b) (hac : a.im + c.im = 0) (hw : w.im < 0)
    (hw' : -(a.im - c.im) < w.im - b) :
    betaIntegral b a c (w - b * I) * betaQuotient b a c (w - b * I) =
      betaIntegral b a c w * betaQuotient b a c w := by
  have hh : phiHalfWidth b = b / 2 + b⁻¹ / 2 := by unfold phiHalfWidth; ring
  have hinv := inv_pos.2 hb
  have ha : |a.im| < phiHalfWidth b := by rw [abs_lt]; constructor <;> linarith
  have hc : |c.im| < phiHalfWidth b := by rw [abs_lt]; constructor <;> linarith
  have hA := betaIntegral_shift_num hb (w := w) ha hc (by linarith) hw (by linarith)
  have hC := betaIntegral_shift_den hb (w := w) ha hc (by linarith) hw (by linarith)
  have hT := betaIntegral_translate' hb (a := a) (c := c + b * I) (w := w) (-b) ha
    (by simp; rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (by simpa using hc) hw (by simp; linarith)
  rw [show a + (-b : ℝ) * I = a - b * I by push_cast; ring,
    show c + b * I + (-b : ℝ) * I = c by push_cast; ring, hA, hC] at hT
  set J := betaIntegral b a c w
  set J' := betaIntegral b a c (w - b * I)
  set h := phiHalfWidth b
  set z₁ := c - a + (h : ℂ) * I - w + b / 2 * I with hz₁
  set z₂ := -w - (h : ℂ) * I + b / 2 * I with hz₂
  have him₁ : |z₁.im| < b⁻¹ / 2 := by
    simp only [hz₁, sub_im, add_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im,
      I_re, I_im]
    rw [abs_lt]; constructor <;> linarith
  have him₂ : |z₂.im| < b⁻¹ / 2 := by
    simp only [hz₂, sub_im, add_im, neg_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re,
      ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith
  have fe₁ := faddeevPhi_sub_half_mul hb him₁
  have fe₂ := faddeevPhi_sub_half_mul hb him₂
  have n₁ : faddeevPhi b (z₁ + b / 2 * I) ≠ 0 := faddeevPhi_ne_zero' hb (by
    simp only [hz₁, sub_im, add_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im,
      I_re, I_im]
    rw [abs_lt]; constructor <;> linarith)
  have n₁' : faddeevPhi b (z₁ - b / 2 * I) ≠ 0 := faddeevPhi_ne_zero' hb (by
    simp only [hz₁, sub_im, add_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im,
      I_re, I_im]
    rw [abs_lt]; constructor <;> linarith)
  simp only [betaQuotient]
  rw [show c - a + (h : ℂ) * I - (w - b * I) = z₁ + b / 2 * I by rw [hz₁]; ring,
    show c - a + (h : ℂ) * I - w = z₁ - b / 2 * I by rw [hz₁]; ring,
    show -(w - b * I) - (h : ℂ) * I = z₂ + b / 2 * I by rw [hz₂]; ring,
    show -w - (h : ℂ) * I = z₂ - b / 2 * I by rw [hz₂]; ring, fe₂]
  have hbb : (b : ℂ) * (b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')
  have hbh : (b : ℂ) * h = b ^ 2 / 2 + 1 / 2 := by
    rw [hh]; push_cast; linear_combination (1 / 2 : ℂ) * hbb
  have e₂ : exp (2 * π * b * z₂) = -exp (-(2 * π * b * w)) := by
    rw [show 2 * (π : ℂ) * b * z₂ = -(2 * π * b * w) + -(π * I) by
      rw [hz₂]; linear_combination (-(2 * (π : ℂ) * I)) * hbh, exp_add, exp_neg (π * I),
      exp_pi_mul_I, inv_neg, inv_one]
    ring
  have e₀ : exp (2 * π * I * (w - b * I) * (a - h * I)) =
      exp (2 * π * I * w * (a - h * I)) * -exp (2 * π * b * (a - b / 2 * I)) := by
    rw [show 2 * (π : ℂ) * I * (w - b * I) * (a - h * I) =
        2 * π * I * w * (a - h * I) + (2 * π * b * (a - b / 2 * I) + -(π * I)) by
      linear_combination (-(2 * (π : ℂ) * I)) * hbh +
        (-(2 * (π : ℂ) * b * a) + 2 * π * b * h * I) * I_sq, exp_add, exp_add,
      exp_neg (π * I), exp_pi_mul_I, inv_neg, inv_one]
    ring
  have e₁ : exp (2 * π * b * (a - b / 2 * I)) * exp (2 * π * b * z₁) =
      -(exp (2 * π * b * (c + b / 2 * I)) * exp (-(2 * π * b * w))) := by
    rw [← exp_add, ← exp_add, show 2 * (π : ℂ) * b * (a - b / 2 * I) + 2 * π * b * z₁ =
        2 * π * b * (c + b / 2 * I) + -(2 * π * b * w) + π * I by
      rw [hz₁]; linear_combination (2 * (π : ℂ) * I) * hbh, exp_add, exp_pi_mul_I]
    ring
  rw [e₀, fe₁]
  have hne : 1 + exp (2 * π * b * z₁) ≠ 0 := by
    intro h0; rw [fe₁, h0, zero_mul] at n₁'; exact n₁' rfl
  rw [e₂]
  push_cast at hT
  rw [show 2 * (π : ℂ) * w * -(b : ℂ) = -(2 * π * b * w) by ring] at hT
  generalize exp (2 * π * b * (a - b / 2 * I)) = Ea at hT e₁ ⊢
  generalize exp (2 * π * b * (c + b / 2 * I)) = Ec at hT e₁ ⊢
  generalize exp (-(2 * π * b * w)) = W at hT e₁ ⊢
  generalize exp (2 * π * b * z₁) = X at e₁ hne ⊢
  generalize exp (2 * π * I * w * (a - h * I)) = E
  generalize faddeevPhi b (z₁ + b / 2 * I) = P₁ at n₁ ⊢
  generalize faddeevPhi b (z₂ + b / 2 * I) = P₂
  field_simp
  linear_combination (-(E * P₂)) * (hT + J' * e₁)

/-- The quotient is holomorphic in the frequency. -/
theorem differentiableAt_betaQuotient (hb : 0 < b) (hd' : a.im - c.im < 2 * phiHalfWidth b)
    (hw : w.im < 0) (hw' : -(a.im - c.im) < w.im) :
    DifferentiableAt ℂ (betaQuotient b a c) w := by
  unfold betaQuotient
  refine DifferentiableAt.div (DifferentiableAt.mul (by fun_prop) ?_) ?_
    (faddeevPhi_ne_zero' hb ?_)
  · refine (differentiableAt_faddeevPhi' hb ?_).comp w
      ((differentiableAt_id.neg).sub_const _)
    simp only [sub_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith
  · refine (differentiableAt_faddeevPhi' hb ?_).comp w (differentiableAt_id.const_sub _)
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith
  · simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith

/-- On closed substrips the product grows at most exponentially in the real part. -/
theorem exists_bound_betaRatio (hb : 0 < b) (hd' : a.im - c.im < 2 * phiHalfWidth b)
    (hac : a.im + c.im = 0) {l u : ℝ} (hl : -(a.im - c.im) < l) (hu : u < 0) :
    ∃ K : ℝ, ∀ w : ℂ, l ≤ w.im → w.im ≤ u →
      ‖betaIntegral b a c w * betaQuotient b a c w‖ ≤
        K * Real.exp (2 * π * (phiHalfWidth b - (a.im - c.im) / 2) * |w.re|) := by
  rcases lt_or_ge u l with h | h
  · exact ⟨0, fun w h1 h2 => absurd (h1.trans h2) (not_le.2 h)⟩
  set hw₀ := phiHalfWidth b with hh
  have ha : |a.im| < hw₀ := by rw [abs_lt]; constructor <;> linarith
  have hc : |c.im| < hw₀ := by rw [abs_lt]; constructor <;> linarith
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_bound_betaIntegrand hb (max_lt ha hc) 0 a c
  set m := min (-u) (a.im - c.im + l)
  have hm : 0 < m := lt_min (neg_pos.2 hu) (by linarith)
  set J₀ := ∫ t : ℝ, K₁ * Real.exp (-(2 * π * m) * |t|)
  have hJ : ∀ w : ℂ, l ≤ w.im → w.im ≤ u → ‖betaIntegral b a c w‖ ≤ J₀ := fun w h1 h2 => by
    refine norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_abs (a := 2 * π * m) (by positivity)).const_mul _)
      (Eventually.of_forall fun t => ?_)
    simpa using hK₁ t 0 w (by simp) (by simp) (by simp) m
      ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  set Y := max (max |hw₀ + l| |hw₀ + u|)
    (max |hw₀ - (a.im - c.im) - l| |hw₀ - (a.im - c.im) - u|) with hY
  have hYlt : Y < hw₀ := by
    simp only [hY, max_lt_iff, abs_lt]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> linarith
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_bound_phiRatio hb hYlt |(c - a).re|
  refine ⟨J₀ * (Real.exp (2 * π * (|l| + |u|) * |a.re|) * K₂), fun w h1 h2 => ?_⟩
  rw [norm_mul, mul_assoc J₀]
  refine mul_le_mul (hJ w h1 h2) ?_ (norm_nonneg _)
    (integral_nonneg fun t => mul_nonneg hK₁0.le (Real.exp_pos _).le)
  have hu₀ : |(-(w.im : ℂ) * I - hw₀ * I).im| ≤ Y := by
    simp only [sub_im, neg_mul, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    refine le_trans ?_ (le_max_left _ _)
    rw [show -(w.im * 1 + 0 * 0) - (hw₀ * 1 + 0 * 0) = -(hw₀ + w.im) by ring, abs_neg]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  have hv₀ : |(c - a + hw₀ * I - (w.im : ℂ) * I).im| ≤ Y := by
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    refine le_trans ?_ (le_max_right _ _)
    rw [show c.im - a.im + (hw₀ * 1 + 0 * 0) - (w.im * 1 + 0 * 0) =
      hw₀ - (a.im - c.im) - w.im by ring, max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  have hR := hK₂ (-w.re) _ _ hu₀ hv₀ (by simp) (by simp)
  rw [show ((-w.re : ℝ) : ℂ) + (-(w.im : ℂ) * I - hw₀ * I) = -w - hw₀ * I by
      conv_rhs => rw [← re_add_im w]
      push_cast; ring,
    show ((-w.re : ℝ) : ℂ) + (c - a + hw₀ * I - (w.im : ℂ) * I) = c - a + hw₀ * I - w by
      conv_rhs => rw [← re_add_im w]
      push_cast; ring,
    show (-(w.im : ℂ) * I - hw₀ * I).im - (c - a + hw₀ * I - (w.im : ℂ) * I).im =
      (a.im - c.im) - 2 * hw₀ by simp; ring] at hR
  rw [betaQuotient, mul_div_assoc, norm_mul, ← hh]
  have he : ‖exp (2 * π * I * w * (a - hw₀ * I))‖ ≤
      Real.exp (2 * π * (|l| + |u|) * |a.re|) *
        Real.exp (2 * π * (hw₀ - a.im) * w.re) := by
    rw [norm_exp_two_pi_I_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : -(w.im * a.re) ≤ (|l| + |u|) * |a.re| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_le_max_abs_abs h1 h2).trans
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))))
        (abs_nonneg _)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le]
  refine (mul_le_mul he hR (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  rcases le_total w.re 0 with h0 | h0
  · rw [max_eq_left (neg_nonneg.2 h0), abs_of_nonpos h0]
    linear_combination (-(π * w.re)) * hac
  · rw [max_eq_right (neg_nonpos.2 h0), abs_of_nonneg h0]
    linear_combination (-(π * w.re)) * hac

/-- Far to the left the ratio of two values tends to one. -/
theorem tendsto_phiRatio_atBot (hb : 0 < b) (ha : |a.im| < phiHalfWidth b)
    (hc : |c.im| < phiHalfWidth b) :
    Tendsto (fun t : ℝ => faddeevPhi b (t + a) / faddeevPhi b (t + c)) atBot (𝓝 1) := by
  have key : ∀ d : ℂ, |d.im| < phiHalfWidth b →
      Tendsto (fun t : ℝ => faddeevPhi b (t + d)) atBot (𝓝 1) := fun d hd => by
    have h := ((continuous_exp.tendsto _).comp (tendsto_phiLog hb hd)).comp
      tendsto_neg_atBot_atTop
    rw [exp_zero] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, ofReal_neg, neg_neg]
    exact (faddeevPhi_eq hb (by simpa [phiHalfWidth] using hd)).symm
  simpa only [div_one, Pi.div_apply] using! (key a ha).div (key c hc) one_ne_zero

/-- The singularity of the beta integral at zero frequency. -/
theorem tendsto_mul_betaIntegral_zero (hb : 0 < b) (ha : |a.im| < phiHalfWidth b)
    (hc : |c.im| < phiHalfWidth b) (hd : 0 < a.im - c.im) :
    Tendsto (fun σ : ℝ => (σ : ℂ) * betaIntegral b a c (-σ * I)) (𝓝[>] 0)
      (𝓝 (2 * π : ℂ)⁻¹) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_phiRatio hb (max_lt ha hc) (max |a.re| |c.re|)
  set g : ℝ → ℂ := fun t => faddeevPhi b (t + a) / faddeevPhi b (t + c) with hg
  have hgb : ∀ t : ℝ, ‖g t‖ ≤ K * Real.exp (-(2 * π * max t 0 * (a.im - c.im))) := fun t =>
    hK t a c (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
  have hgc : Continuous g := by
    have := continuous_betaIntegrand_line (y := 0) (a := a) (c := c) (w := 0) hb
      (by simpa using ha) (by simpa using hc)
    simpa [betaIntegrand] using this
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < σ ∧ σ < (a.im - c.im) / 2 :=
    Filter.eventually_and.2 ⟨self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))⟩
  have hsub : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), (σ : ℂ) * betaIntegral b a c (-σ * I) =
      ∫ u : ℝ, g (u / σ) * exp (2 * π * u) := by
    filter_upwards [hev] with σ hσ
    have h := Measure.integral_comp_div (fun u : ℝ => g u * exp (2 * π * (σ * u : ℝ))) σ
    rw [abs_of_pos hσ.1] at h
    rw [show (fun u : ℝ => g (u / σ) * exp (2 * π * u)) =
        fun u : ℝ => g (u / σ) * exp (2 * π * (σ * (u / σ) : ℝ)) from funext fun u => by
      rw [mul_div_cancel₀ _ hσ.1.ne'], h, real_smul, betaIntegral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [betaIntegrand, hg]
    congr 2
    push_cast
    linear_combination (-(2 * (π : ℂ) * σ * t)) * I_sq
  refine Tendsto.congr' (EventuallyEq.symm hsub) ?_
  have hval : ∫ u : ℝ, Set.indicator (Iio (0 : ℝ)) (fun u : ℝ => exp (2 * π * u)) u =
      (2 * π : ℂ)⁻¹ := by
    rw [integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_exp_mul_complex_Iic (by simp [Real.pi_pos]) 0]
    simp
  rw [← hval]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => K * Real.exp (-(2 * π) * |u|))
    (Eventually.of_forall fun σ =>
      ((hgc.comp (continuous_id.div_const σ)).mul (by fun_prop)).aestronglyMeasurable) ?_
    ((integrable_exp_neg_mul_abs Real.two_pi_pos).const_mul K) ?_
  · filter_upwards [hev] with σ hσ
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, show ‖exp (2 * π * (u : ℂ))‖ = Real.exp (2 * π * u) by
      rw [norm_exp]; simp]
    refine (mul_le_mul_of_nonneg_right (hgb _) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
    rcases le_total u 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hσ.1.le), abs_of_nonpos h]
      linarith
    · rw [max_eq_left (div_nonneg h hσ.1.le), abs_of_nonneg h]
      have h2 : 2 * u ≤ u / σ * (a.im - c.im) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ.1]
        nlinarith [hσ.2]
      nlinarith [mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le]
  · filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with u hu
    have hinv : Tendsto (fun σ : ℝ => σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    rcases hu.lt_or_gt with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 h)]
      have h1 : Tendsto (fun σ : ℝ => u / σ) (𝓝[>] 0) atBot := by
        simpa [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg h
      simpa [hg] using (((tendsto_phiRatio_atBot hb ha hc).comp h1).mul_const (exp (2 * π * (u : ℂ))))
    · rw [Set.indicator_of_notMem (by simpa using h.le)]
      have h1 : Tendsto (fun σ : ℝ => u / σ) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using hinv.const_mul_atTop h
      have h2 : Tendsto (fun t : ℝ => g t) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (a := fun t : ℝ => K * Real.exp (-(2 * π * (a.im - c.im)) * t))
          (by simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
            (by nlinarith [Real.pi_pos] : -(2 * π * (a.im - c.im)) < 0))).const_mul K))
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        refine (hgb t).trans (le_of_eq ?_)
        rw [max_eq_left ht]; ring_nf
      simpa using (h2.comp h1).mul_const (exp (2 * π * (u : ℂ)))

/-- The behaviour of the quotient at zero frequency. -/
theorem tendsto_betaQuotient_div_zero (hb : 0 < b) (hd : 0 < a.im - c.im)
    (hd' : a.im - c.im < 2 * phiHalfWidth b) :
    Tendsto (fun σ : ℝ => betaQuotient b a c (-σ * I) / σ) (𝓝[>] 0)
      (𝓝 (2 * π * betaKappa b / faddeevPhi b (c - a + phiHalfWidth b * I))) := by
  set h := phiHalfWidth b with hh
  have hhe : h = b / 2 + b⁻¹ / 2 := by rw [hh]; unfold phiHalfWidth; ring
  have hinv := inv_pos.2 hb
  have hbb : (b : ℂ) * (b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')
  have hv : |(c - a + (h : ℂ) * I).im| < h := by
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith
  have hu : |((((b - b⁻¹) / 2 : ℝ) : ℂ) * I).im| < h := by
    rw [mul_I_im, ofReal_re, abs_lt]; constructor <;> linarith
  set A : ℝ → ℂ := fun σ => exp (2 * π * I * (-σ * I) * (a - h * I)) *
    faddeevPhi b ((σ + (b - b⁻¹) / 2 : ℝ) * I) / faddeevPhi b (c - a + h * I - -σ * I)
  set D : ℂ → ℂ := fun s => 1 - exp (2 * π * I * b * s) with hD
  have hA : Tendsto A (𝓝[>] 0)
      (𝓝 (faddeevPhi b (((b - b⁻¹) / 2 : ℝ) * I) / faddeevPhi b (c - a + h * I))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have c1 : ContinuousAt A 0 := by
      refine ContinuousAt.div (ContinuousAt.mul (by fun_prop) ?_) ?_ (faddeevPhi_ne_zero' hb ?_)
      · exact ContinuousAt.comp (f := fun σ : ℝ => ((σ + (b - b⁻¹) / 2 : ℝ) : ℂ) * I)
          (differentiableAt_faddeevPhi' hb (by simpa only [zero_add] using hu)).continuousAt
          (by fun_prop)
      · exact ContinuousAt.comp (f := fun σ : ℝ => c - a + (h : ℂ) * I - -σ * I)
          (differentiableAt_faddeevPhi' hb (by simpa using hv)).continuousAt (by fun_prop)
      · simpa using hv
    convert c1.tendsto using 2
    simp [A]
  have hDd : HasDerivAt D (-(2 * π * I * b)) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).const_mul (2 * (π : ℂ) * I * b)).cexp).const_sub 1
    simpa [hD] using this
  have hD' : Tendsto (fun σ : ℝ => D σ / σ) (𝓝[>] 0) (𝓝 (-(2 * π * I * b))) := by
    have h0 := hasDerivAt_iff_tendsto_slope.1 hDd
    have h1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact ofReal_ne_zero.2 (ne_of_gt (Set.mem_Ioi.1 hσ))
    refine (h0.comp h1).congr fun σ => ?_
    simp [slope_def_field, hD]
  have := hA.mul hD'
  rw [show faddeevPhi b (((b - b⁻¹) / 2 : ℝ) * I) / faddeevPhi b (c - a + h * I) *
      -(2 * π * I * b) = 2 * π * betaKappa b / faddeevPhi b (c - a + h * I) by
    rw [betaKappa]; ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hinv),
    self_mem_nhdsWithin] with σ hσ hσ0
  rw [Set.mem_Ioi] at hσ0
  set z := ((σ - b⁻¹ / 2 : ℝ) : ℂ) * I with hz
  have fe := faddeevPhi_sub_half_mul hb (z := z) (by
    rw [hz, mul_I_im, ofReal_re, abs_lt]; constructor <;> linarith)
  rw [show exp (2 * π * b * z) = -exp (2 * π * I * b * σ) by
    rw [show 2 * (π : ℂ) * b * z = 2 * π * I * b * σ + -(π * I) by
      rw [hz]; push_cast; linear_combination (-((π : ℂ) * I)) * hbb,
      exp_add, exp_neg (π * I), exp_pi_mul_I, inv_neg, inv_one]
    ring,
    show z - b / 2 * I = -(-σ * I) - h * I by rw [hz, hhe]; push_cast; ring,
    show z + b / 2 * I = ((σ + (b - b⁻¹) / 2 : ℝ) : ℂ) * I by rw [hz]; push_cast; ring] at fe
  simp only [A, hD, betaQuotient, ← hh]
  rw [fe]
  ring

/-- The beta integral for parameters placed symmetrically about the axis. -/
theorem betaIntegral_eq_centred (hb : 0 < b) (hd : b < a.im - c.im)
    (hd' : a.im - c.im < 2 * phiHalfWidth b) (hac : a.im + c.im = 0) (hw : w.im < 0)
    (hw' : -(a.im - c.im) < w.im) : betaIntegral b a c w = betaValue b a c w := by
  set d := a.im - c.im with hdd
  set h := phiHalfWidth b with hh
  have hhe : h = b / 2 + b⁻¹ / 2 := by rw [hh]; unfold phiHalfWidth; ring
  have ha : |a.im| < h := by rw [abs_lt]; constructor <;> linarith
  have hc : |c.im| < h := by rw [abs_lt]; constructor <;> linarith
  set R : ℂ → ℂ := fun v => betaIntegral b a c v * betaQuotient b a c v with hR
  have hτ0 : 0 ≤ 2 * π * (h - d / 2) := by
    have := Real.pi_pos
    have : 0 ≤ h - d / 2 := by linarith
    positivity
  have hτ : 2 * π * (h - d / 2) < 2 * π / b := by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left (by linarith [inv_pos.2 hb]) Real.two_pi_pos
  have hconst := eqOn_strip_of_periodic_of_growth (f := R) (b := b) (lo := -d) (hi := 0)
    (l := -(d + b) / 2) hb (by linarith) (by linarith) hτ0 hτ
    (fun v h1 h2 => (differentiableAt_betaIntegral hb ha hc h2 (by linarith)).mul
      (differentiableAt_betaQuotient hb hd' h2 h1))
    (fun v h1 h2 => betaRatio_periodic hb hd' hac h1 h2)
    (exists_bound_betaRatio hb hd' hac (by linarith) (by linarith))
  have hlim : Tendsto (fun σ : ℝ => R (-σ * I)) (𝓝[>] 0)
      (𝓝 ((2 * π : ℂ)⁻¹ * (2 * π * betaKappa b / faddeevPhi b (c - a + h * I)))) := by
    refine ((tendsto_mul_betaIntegral_zero hb ha hc (by linarith)).mul
      (tendsto_betaQuotient_div_zero hb (by linarith) hd')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt (Set.mem_Ioi.1 hσ))
    simp only [hR]
    field_simp
  have hRw : R w = betaKappa b / faddeevPhi b (c - a + h * I) := by
    have hev : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), R (-σ * I) = R w := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by linarith : (0 : ℝ) < d)), self_mem_nhdsWithin] with σ h1 h2
      rw [Set.mem_Ioi] at h2
      exact hconst _ _ (by simp; linarith) (by simp; linarith) hw' hw
    have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun σ h => h.symm)) hlim,
      mul_div_assoc, inv_mul_cancel_left₀ hπ]
  have n1 : faddeevPhi b (-w - h * I) ≠ 0 := faddeevPhi_ne_zero' hb (by
    simp only [sub_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith)
  have n2 : faddeevPhi b (c - a + h * I - w) ≠ 0 := faddeevPhi_ne_zero' hb (by
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith)
  have n3 : faddeevPhi b (c - a + h * I) ≠ 0 := faddeevPhi_ne_zero' hb (by
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [abs_lt]; constructor <;> linarith)
  simp only [hR, betaQuotient, ← hh] at hRw
  rw [betaValue, show -2 * (π : ℂ) * I * w * (a - h * I) = -(2 * π * I * w * (a - h * I)) by
    ring, exp_neg, ← hh]
  have n4 := exp_ne_zero (2 * π * I * w * (a - h * I))
  generalize exp (2 * π * I * w * (a - h * I)) = E at hRw n4 ⊢
  field_simp at hRw ⊢
  linear_combination hRw

end Centred

/-- **Ramanujan's beta integral** for `b < Im a - Im c` or `Im a - Im c < b⁻¹`. -/
theorem betaIntegral_eq {b : ℝ} (hb : 0 < b) {a c w : ℂ}
    (hd : b < a.im - c.im ∨ a.im - c.im < b⁻¹) (ha : |a.im| < phiHalfWidth b)
    (hc : |c.im| < phiHalfWidth b) (hw : w.im < 0) (hw' : -(a.im - c.im) < w.im) :
    betaIntegral b a c w = betaValue b a c w := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  set h := phiHalfWidth b with hh
  have hhe : h = b / 2 + b⁻¹ / 2 := by rw [hh]; unfold phiHalfWidth; ring
  rcases hd with hd | hd
  · set s : ℝ := -(a.im + c.im) / 2 with hs
    have h1 : |a.im + s| < h := by rw [abs_lt]; constructor <;> simp only [hs] <;> linarith
    have h2 : |c.im + s| < h := by rw [abs_lt]; constructor <;> simp only [hs] <;> linarith
    have e := betaIntegral_eq_centred hb (a := a + s * I) (c := c + s * I) (w := w)
      (by simpa using hd) (by simp; linarith) (by simp [hs]; ring) hw (by simp; linarith)
    rw [betaIntegral_translate' hb s ha hc h1 h2 hw (by linarith), betaValue_translate] at e
    exact mul_left_cancel₀ (exp_ne_zero _) e
  · set s : ℝ := (b - a.im - c.im) / 2 with hs
    have h1 : |a.im + s| < h := by rw [abs_lt]; constructor <;> simp only [hs] <;> linarith
    have h2 : |c.im + s| < h := by rw [abs_lt]; constructor <;> simp only [hs] <;> linarith
    suffices e : betaIntegral b (a + s * I) (c + s * I) w =
        betaValue b (a + s * I) (c + s * I) w by
      rw [betaIntegral_translate' hb s ha hc h1 h2 hw (by linarith), betaValue_translate] at e
      exact mul_left_cancel₀ (exp_ne_zero _) e
    set a' := a + s * I with ha'
    set c' := c + s * I - b * I with hc'
    have iA : a'.im = a.im + s := by simp [ha']
    have iC : c'.im = c.im + s - b := by simp [hc']
    have hb' := betaIntegral_shift_den hb (a := a') (c := c') (w := w) (by rwa [iA])
      (by rw [iC, abs_lt]; constructor <;> simp only [hs] <;> linarith)
      (by rw [iC]; simp only [hs]; linarith) hw (by rw [iA, iC]; linarith)
    have k : ∀ v : ℂ, v.im < 0 → -(a.im - c.im + b) < v.im →
        betaIntegral b a' c' v = betaValue b a' c' v := fun v h3 h4 =>
      betaIntegral_eq_centred hb (by rw [iA, iC]; linarith) (by rw [iA, iC]; linarith)
        (by rw [iA, iC]; simp only [hs]; ring) h3 (by rw [iA, iC]; linarith)
    have iv : (w - b * I).im = w.im - b := by simp
    rw [show c + s * I = c' + b * I by rw [hc']; ring, hb', k w hw (by linarith),
      k (w - b * I) (by linarith) (by linarith)]
    set δ := c' + b * I - a' + h * I with hδ
    have iδ : δ.im = h - (a.im - c.im) := by simp [hδ, hc', ha']; ring
    simp only [betaValue, ← hh]
    set z₃ := -w - (h : ℂ) * I + b / 2 * I with hz₃
    rw [← hδ, show c' - a' + (h : ℂ) * I - w = δ - w - b / 2 * I - b / 2 * I by rw [hδ]; ring,
      show c' - a' + (h : ℂ) * I - (w - b * I) = δ - w - b / 2 * I + b / 2 * I by rw [hδ]; ring,
      show c' - a' + (h : ℂ) * I = δ - b / 2 * I - b / 2 * I by rw [hδ]; ring,
      show -(w - b * I) - (h : ℂ) * I = z₃ + b / 2 * I by rw [hz₃]; ring,
      show -w - (h : ℂ) * I = z₃ - b / 2 * I by rw [hz₃]; ring]
    have f1 := faddeevPhi_sub_half_mul hb (z := δ - w - b / 2 * I) (by
      simp [iδ]; rw [abs_lt]; constructor <;> linarith)
    have f2 := faddeevPhi_sub_half_mul hb (z := δ - b / 2 * I) (by
      simp [iδ]; rw [abs_lt]; constructor <;> linarith)
    have i₃ : z₃.im = -w.im - h + b / 2 := by simp [hz₃]
    have f3 := faddeevPhi_sub_half_mul hb (z := z₃) (by
      rw [i₃, abs_lt]; constructor <;> linarith)
    rw [f1, f2, f3, show δ - w - b / 2 * I + b / 2 * I = δ - w by ring,
      show δ - b / 2 * I + b / 2 * I = δ by ring]
    have n1 := faddeevPhi_ne_zero' hb (z := δ) (by rw [iδ, abs_lt]; constructor <;> linarith)
    have n2 := faddeevPhi_ne_zero' hb (z := z₃ + b / 2 * I) (by
      simp [i₃]; rw [abs_lt]; constructor <;> linarith)
    have n3 : 1 + exp (2 * π * b * (δ - b / 2 * I)) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at f2
      exact faddeevPhi_ne_zero' hb (z := δ - b / 2 * I - b / 2 * I)
        (by simp [iδ]; rw [abs_lt]; constructor <;> linarith) f2
    have n4 : 1 + exp (2 * π * b * z₃) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at f3
      exact faddeevPhi_ne_zero' hb (z := z₃ - b / 2 * I)
        (by simp [i₃]; rw [abs_lt]; constructor <;> linarith) f3
    have hbb : (b : ℂ) * (b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')
    have hbh : (b : ℂ) * h = b ^ 2 / 2 + 1 / 2 := by
      rw [hhe]; push_cast; linear_combination (1 / 2 : ℂ) * hbb
    have e3 : exp (2 * π * b * z₃) = -exp (-(2 * π * b * w)) := by
      rw [show 2 * (π : ℂ) * b * z₃ = -(2 * π * b * w) + -(π * I) by
        rw [hz₃]; linear_combination (-(2 * (π : ℂ) * I)) * hbh, exp_add, exp_neg (π * I),
        exp_pi_mul_I, inv_neg, inv_one]
      ring
    have e1 : exp (2 * π * b * (δ - w - b / 2 * I)) =
        exp (2 * π * b * (δ - b / 2 * I)) * exp (-(2 * π * b * w)) := by
      rw [← exp_add]; congr 1; ring
    have e0 : exp (2 * π * b * (c' + b / 2 * I)) *
        exp (-2 * π * I * (w - b * I) * (a' - h * I)) =
        exp (2 * π * b * (δ - b / 2 * I)) * exp (-2 * π * I * w * (a' - h * I)) := by
      rw [← exp_add, ← exp_add]; congr 1
      rw [hδ]; linear_combination (2 * (π : ℂ) * b * (a' - h * I)) * I_sq
    rw [e1, e3]
    rw [e3] at n4
    generalize exp (2 * π * b * (δ - b / 2 * I)) = Q at n3 e0 ⊢
    generalize exp (2 * π * b * (c' + b / 2 * I)) = Ec at e0 ⊢
    generalize exp (-(2 * π * b * w)) = W at n4 ⊢
    generalize exp (-2 * π * I * w * (a' - h * I)) = E at e0 ⊢
    generalize exp (-2 * π * I * (w - b * I) * (a' - h * I)) = E' at e0 ⊢
    generalize faddeevPhi b (z₃ + b / 2 * I) = P₃ at n2 ⊢
    generalize faddeevPhi b (δ - w) = P₂
    generalize faddeevPhi b δ = P₁ at n1 ⊢
    field_simp
    linear_combination (betaKappa b * P₂ * (1 + -W)) * e0

end StateIntegral
