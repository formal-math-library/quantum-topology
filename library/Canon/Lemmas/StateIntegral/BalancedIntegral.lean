/-
The balanced integral of three quantum dilogarithms.
-/
import Canon.Lemmas.AndersenKashaev.VolumeLimit
import Canon.Lemmas.StateIntegral.RegularisedPentagon

/-!
# The balanced integral of three quantum dilogarithms

For `0 < b ≤ 1`, `h = (b + b⁻¹) / 2`, `p₁ = c - a₁ + ih`, `p₂ = c - a₂ + ih` and arguments in
the strip with `2h < Im a₁ + Im a₂ - Im c`,

`∫ Φ_b(t + a₁) Φ_b(t + a₂) / Φ_b(t + c) · exp (4πht) dt =
  κ² κ̄ Φ_b(0)² exp (πi((p₁ - p₂)² - 2ih(p₁ + p₂) + 4ihc - h²)) / (Φ_b(p₁) Φ_b(p₂))`.

This is the five-term relation behind the shaped 3-2 move.  It follows from Parseval's formula:
the first factor has one quantum dilogarithm as Fourier transform, the other two a ratio of three
by the beta integral, and the inversion formula leaves a single one to integrate.  The same
inversion of one Fourier transform shows that `κ` has modulus one.

## Main results

* `StateIntegral.integral_exp_div_faddeevPhi`: the Fourier transform of `1 / Φ_b`.
* `StateIntegral.norm_betaKappa`: `‖κ‖ = 1`.
* `StateIntegral.integral_balanced`: the balanced integral.
-/

open MeasureTheory Filter Topology Complex Set
open scoped Real ComplexConjugate FourierTransform

noncomputable section

namespace StateIntegral

variable {b : ℝ}

/-- The half width is at most `b⁻¹` for `b ≤ 1`. -/
theorem phiHalfWidth_le_inv (hb : 0 < b) (hb1 : b ≤ 1) : phiHalfWidth b ≤ b⁻¹ := by
  have := (one_le_inv₀ hb).2 hb1
  unfold phiHalfWidth
  linarith

/-- The beta integrand with trivial denominator is integrable. -/
theorem integrable_faddeevPhi_mul_exp (hb : 0 < b) {a w : ℂ} (ha : |a.im| < phiHalfWidth b)
    (hw : w.im < 0) (hw' : -a.im < w.im) :
    Integrable fun t : ℝ => faddeevPhi b (t + a) * exp (2 * π * I * w * t) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_strip hb ha
  set m := min (-w.im) (a.im + w.im)
  have hm : 0 < m := lt_min (neg_pos.2 hw) (by linarith)
  have hc : Continuous fun t : ℝ => faddeevPhi b (t + a) * exp (2 * π * I * w * t) :=
    continuous_iff_continuousAt.2 fun t => ContinuousAt.mul
      (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + a)
        (differentiableAt_faddeevPhi' hb (by simpa using ha)).continuousAt (by fun_prop))
      (by fun_prop)
  refine ((integrable_exp_neg_mul_abs (a := 2 * π * m) (by positivity)).const_mul
    (K * Real.exp (2 * π * |a.re| * |a.im|))).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h := (hK (t + a) (by simp)).1
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add] at h
  rw [norm_mul, norm_exp_two_pi_I_mul]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  have e1 : |(max (t + a.re) 0 - max t 0) * a.im| ≤ |a.re| * |a.im| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_max_add_zero_sub_le t a.re) (abs_nonneg _)
  obtain ⟨e1, -⟩ := abs_le.1 e1
  simp only [ofReal_re, ofReal_im, mul_zero, zero_add]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht] at e1
    rw [abs_of_nonpos ht]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (min_le_left (-w.im) (a.im + w.im))
      (neg_nonneg.2 ht)]
  · rw [max_eq_left ht] at e1
    rw [abs_of_nonneg ht]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (min_le_right (-w.im) (a.im + w.im)) ht]

/-- The conjugate of the integrand of `integral_faddeevPhi_mul_exp`. -/
theorem conj_faddeevPhi_mul_exp (hb : 0 < b) {e M : ℂ} (he : |e.im| < phiHalfWidth b) (t : ℝ) :
    conj (faddeevPhi b (t + conj e) * exp (2 * π * I * conj M * t)) =
      exp (-(2 * π * I * M * t)) / faddeevPhi b (t + e) := by
  rw [map_mul, AndersenKashaev.conj_faddeevPhi hb (by simpa [phiHalfWidth] using he), ← exp_conj]
  simp only [map_add, map_mul, map_ofNat, conj_ofReal, conj_I, conj_conj]
  rw [mul_comm, div_eq_mul_inv]
  congr 2
  ring

/-- The Fourier integrand of `1 / Φ_b` is integrable. -/
theorem integrable_exp_div_faddeevPhi (hb : 0 < b) {e M : ℂ} (he : |e.im| < phiHalfWidth b)
    (hM : 0 < M.im) (hM' : M.im < -e.im) :
    Integrable fun t : ℝ => exp (-(2 * π * I * M * t)) / faddeevPhi b (t + e) := by
  refine (integrable_congr (Eventually.of_forall (conj_faddeevPhi_mul_exp hb he))).1 ?_
  exact (LinearIsometryEquiv.integrable_comp_iff conjLIE).2
    (integrable_faddeevPhi_mul_exp hb (by simpa using he) (by simpa using hM)
      (by simp; linarith))

/-- The Fourier transform of `1 / Φ_b`. -/
theorem integral_exp_div_faddeevPhi (hb : 0 < b) (hb1 : b ≤ 1) {e M : ℂ}
    (he : |e.im| < phiHalfWidth b) (hM : 0 < M.im) (hM' : M.im < -e.im) :
    ∫ t : ℝ, exp (-(2 * π * I * M * t)) / faddeevPhi b (t + e) =
      conj (betaKappa b) * exp (2 * π * I * M * (e + phiHalfWidth b * I)) *
        faddeevPhi b (-M + phiHalfWidth b * I) := by
  have hh := (abs_lt.1 he).1
  rw [← integral_congr_ae (Eventually.of_forall (conj_faddeevPhi_mul_exp hb he)), integral_conj,
    integral_faddeevPhi_mul_exp hb (by simp; linarith)
      (by simp; linarith [phiHalfWidth_le_inv hb hb1]) (by simpa using hM) (by simp; linarith),
    map_div₀, map_mul, ← exp_conj,
    AndersenKashaev.conj_faddeevPhi hb (by
      simp [phiHalfWidth] at hh ⊢; rw [abs_lt]; constructor <;> linarith), div_inv_eq_mul]
  simp only [map_sub, map_neg, map_mul, map_ofNat, conj_ofReal, conj_I, conj_conj]
  ring_nf

/-- A continuous integrable function is the inverse transform of its transform. -/
theorem integral_fourierCoeff_mul_exp {f F : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable F) (h : ∀ s : ℝ, ∫ t : ℝ, f t * exp (2 * π * I * s * t) = F s) (t : ℝ) :
    ∫ s : ℝ, F s * exp (-(2 * π * I * s * t)) = f t := by
  have e : 𝓕 f = fun w : ℝ => F (-w) := funext fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← h]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm (f v)]
    congr 2
    push_cast; ring
  have hint : Integrable (𝓕 f) := by rw [e]; exact hF.comp_neg
  have h2 := congrFun (hc.fourierInv_fourier_eq hf hint) t
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, e] at h2
  rw [← h2, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm (F (-v))]
  congr 2
  push_cast; ring

/-- The regularised dilogarithm on a line: `Φ_b(t + a) exp (-2πτt)`. -/
def tiltedPhi (b : ℝ) (a : ℂ) (τ t : ℝ) : ℂ :=
  faddeevPhi b (t + a) * exp (2 * π * I * (τ * I) * t)

/-- The closed form of the transform of `tiltedPhi` at `s`, with `k = s + iτ`. -/
def tiltedPhiHat (b : ℝ) (a : ℂ) (τ s : ℝ) : ℂ :=
  betaKappa b * exp (-2 * π * I * (s + τ * I) * (a - phiHalfWidth b * I)) /
    faddeevPhi b (-(s + τ * I) - phiHalfWidth b * I)

variable {a : ℂ} {τ : ℝ}

/-- The transform of the regularised dilogarithm. -/
theorem integral_tiltedPhi_mul_exp (hb : 0 < b) (hb1 : b ≤ 1) (ha : |a.im| < phiHalfWidth b)
    (hτ : τ < 0) (hτ' : -a.im < τ) (s : ℝ) :
    ∫ t : ℝ, tiltedPhi b a τ t * exp (2 * π * I * s * t) = tiltedPhiHat b a τ s := by
  have := (abs_lt.1 ha).2
  rw [tiltedPhiHat, ← integral_faddeevPhi_mul_exp hb (abs_lt.1 ha).2
    (by linarith [phiHalfWidth_le_inv hb hb1]) (by simpa using hτ) (by simpa using hτ')]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [tiltedPhi]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- The regularised dilogarithm is continuous. -/
theorem continuous_tiltedPhi (hb : 0 < b) (ha : |a.im| < phiHalfWidth b) :
    Continuous (tiltedPhi b a τ) :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.mul
    (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + a)
      (differentiableAt_faddeevPhi' hb (by simpa using ha)).continuousAt (by fun_prop))
    (by fun_prop)

/-- The transform of the regularised dilogarithm is integrable. -/
theorem integrable_tiltedPhiHat (hb : 0 < b) (ha : |a.im| < phiHalfWidth b) (hτ : τ < 0)
    (hτ' : -a.im < τ) : Integrable (tiltedPhiHat b a τ) := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  set h := phiHalfWidth b with hh
  set e : ℂ := -(τ * I) - h * I
  set M : ℂ := -(a - h * I)
  have hi := ((integrable_exp_div_faddeevPhi hb (e := e) (M := M)
    (by simp [e, ← hh]; rw [abs_lt]; constructor <;> linarith)
    (by simp [M]; linarith) (by simp [e, M]; linarith)).comp_neg).const_mul
    (betaKappa b * exp (-2 * π * I * (τ * I) * (a - h * I)))
  refine hi.congr (Eventually.of_forall fun s => ?_)
  simp only [tiltedPhiHat, ← hh, e, M]
  rw [mul_div, mul_assoc (betaKappa b), ← exp_add]
  push_cast
  ring_nf

/-- The inverse transform gives back the regularised dilogarithm. -/
theorem integral_tiltedPhiHat_mul_exp (hb : 0 < b) (hb1 : b ≤ 1) (ha : |a.im| < phiHalfWidth b)
    (hτ : τ < 0) (hτ' : -a.im < τ) (t : ℝ) :
    ∫ s : ℝ, tiltedPhiHat b a τ s * exp (-(2 * π * I * s * t)) = tiltedPhi b a τ t :=
  integral_fourierCoeff_mul_exp (continuous_tiltedPhi hb ha)
    (integrable_faddeevPhi_mul_exp hb ha (by simpa using hτ) (by simpa using hτ'))
    (integrable_tiltedPhiHat hb ha hτ hτ') (integral_tiltedPhi_mul_exp hb hb1 ha hτ hτ') t

/-- The constant of the beta integral for `b ≤ 1` has modulus one. -/
theorem norm_betaKappa (hb : 0 < b) (hb1 : b ≤ 1) : ‖betaKappa b‖ = 1 := by
  set h := phiHalfWidth b with hh
  have hh0 : 0 < h := phiHalfWidth_pos hb
  set a : ℂ := (h / 2 : ℝ) * I
  set τ : ℝ := -h / 4
  have hai : a.im = h / 2 := by simp [a]
  have ha : |a.im| < h := by rw [hai, abs_of_pos (by linarith)]; linarith
  set e : ℂ := -(τ * I) - h * I
  set M : ℂ := -(a - h * I)
  have h0 := integral_tiltedPhiHat_mul_exp hb hb1 ha (τ := τ) (by simp [τ]; linarith)
    (by rw [hai]; simp [τ]; linarith) 0
  have hfun : ∀ s : ℝ, tiltedPhiHat b a τ s =
      betaKappa b * exp (-2 * π * I * (τ * I) * (a - h * I)) *
        (exp (-(2 * π * I * M * (-s : ℝ))) / faddeevPhi b ((-s : ℝ) + e)) := fun s => by
    simp only [tiltedPhiHat, ← hh, e, M]
    rw [mul_div, mul_assoc (betaKappa b), ← exp_add]
    push_cast
    ring_nf
  simp only [tiltedPhi, ofReal_zero, zero_add, mul_zero, exp_zero, neg_zero, mul_one] at h0
  rw [integral_congr_ae (Eventually.of_forall hfun), integral_const_mul,
    integral_neg_eq_self (fun s : ℝ => exp (-(2 * π * I * M * s)) / faddeevPhi b (s + e)),
    integral_exp_div_faddeevPhi hb hb1 (by simp [e, τ, ← hh]; rw [abs_lt]; constructor <;> linarith)
      (by simp [M, hai]; linarith) (by simp [e, M, τ, hai]; linarith),
    show -M + (phiHalfWidth b : ℂ) * I = a by simp only [M, ← hh]; ring] at h0
  have hexp : exp (-2 * π * I * (τ * I) * (a - h * I)) * exp (2 * π * I * M * (e + h * I)) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    simp only [M, e]
    ring
  have hne := faddeevPhi_ne_zero' hb ha
  have h1 : betaKappa b * conj (betaKappa b) = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [← hh] at h0
    linear_combination h0 - betaKappa b * conj (betaKappa b) * faddeevPhi b a * hexp
  have h2 := congrArg norm h1
  rw [norm_mul, norm_conj, norm_one] at h2
  nlinarith [norm_nonneg (betaKappa b), sq_nonneg (‖betaKappa b‖ - 1)]

/-- **The balanced integral of three quantum dilogarithms.** -/
theorem integral_balanced (hb : 0 < b) (hb1 : b ≤ 1) {a₁ a₂ c : ℂ}
    (h₁ : |a₁.im| < phiHalfWidth b) (h₂ : |a₂.im| < phiHalfWidth b)
    (hc : |c.im| < phiHalfWidth b) (hbal : 2 * phiHalfWidth b < a₁.im + a₂.im - c.im) :
    let h : ℂ := phiHalfWidth b
    ∫ t : ℝ, faddeevPhi b (t + a₁) * faddeevPhi b (t + a₂) / faddeevPhi b (t + c) *
        exp (4 * π * h * t) =
      betaKappa b ^ 2 * conj (betaKappa b) * faddeevPhi b 0 ^ 2 *
        exp (π * I * (((c - a₁ + h * I) - (c - a₂ + h * I)) ^ 2 -
          2 * I * h * ((c - a₁ + h * I) + (c - a₂ + h * I)) + 4 * I * h * c - h ^ 2)) /
        (faddeevPhi b (c - a₁ + h * I) * faddeevPhi b (c - a₂ + h * I)) := by
  intro h
  obtain ⟨u1, v1⟩ := abs_lt.1 h₁
  obtain ⟨u2, v2⟩ := abs_lt.1 h₂
  obtain ⟨uc, vc⟩ := abs_lt.1 hc
  set H := phiHalfWidth b with hH
  have hH0 : 0 < H := phiHalfWidth_pos hb
  set τ : ℝ := (max (-2 * H) (-a₁.im) + (a₂.im - c.im - 2 * H)) / 2 with hτdef
  have t1 : -2 * H < τ := by
    have := le_max_left (-2 * H) (-a₁.im); simp only [hτdef]; linarith
  have t2 : -a₁.im < τ := by
    have := le_max_right (-2 * H) (-a₁.im); simp only [hτdef]; linarith
  have t3 : τ < a₂.im - c.im - 2 * H := by
    have : max (-2 * H) (-a₁.im) < a₂.im - c.im - 2 * H := max_lt (by linarith) (by linarith)
    simp only [hτdef]; linarith
  have t4 : τ < 0 := by linarith
  have hd : b < a₂.im - c.im := by
    have : b ≤ H := by
      have := (one_le_inv₀ hb).2 hb1
      simp only [hH, phiHalfWidth]; linarith
    linarith
  -- the second and third factor, with the frequency `w = -2ih - k`
  set w : ℝ → ℂ := fun s => -2 * I * h - (s + τ * I) with hw
  have hwi : ∀ s, (w s).im = -2 * H - τ := fun s => by simp [hw, h, ← hH]
  have hwim : ∀ s, (w s).im < 0 ∧ -(a₂.im - c.im) < (w s).im := fun s => by
    rw [hwi]; constructor <;> linarith
  set G : ℝ → ℂ := fun t => betaIntegrand b a₂ c (-2 * I * h - τ * I) t with hG
  have hGint : Integrable G := integrable_betaIntegrand hb h₂ hc (by simp [h, ← hH]; linarith)
    (by simp [h, ← hH]; linarith)
  have hGw : ∀ s t : ℝ, G t * exp (-(2 * π * I * s * t)) = betaIntegrand b a₂ c (w s) t := by
    intro s t
    simp only [hG, betaIntegrand, hw]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hFG : ∀ t : ℝ, faddeevPhi b (t + a₁) * faddeevPhi b (t + a₂) / faddeevPhi b (t + c) *
      exp (4 * π * h * t) = tiltedPhi b a₁ τ t * G t := fun t => by
    simp only [hG, tiltedPhi, betaIntegrand]
    rw [show exp (4 * π * h * (t : ℂ)) =
      exp (2 * π * I * (τ * I) * t) * exp (2 * π * I * (-2 * I * h - τ * I) * t) by
        rw [← exp_add]; congr 1; linear_combination (-(4 * (π : ℂ) * h * t)) * I_sq.symm]
    ring
  rw [integral_congr_ae (Eventually.of_forall hFG)]
  have hF := integrable_tiltedPhiHat hb h₁ t4 t2
  have hprod : Integrable (fun p : ℝ × ℝ =>
      tiltedPhiHat b a₁ τ p.2 * exp (-(2 * π * I * p.2 * p.1)) * G p.1)
      (volume.prod volume) := by
    refine ((hGint.mul_prod hF).norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hF.1.comp_snd).mul (by fun_prop)).mul hGint.1.comp_fst
    · rw [norm_mul, norm_mul, show -(2 * π * I * (p.2 : ℂ) * p.1) =
        ((-(2 * π * p.2 * p.1) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
        norm_mul]
      rw [mul_one, mul_comm]
  calc ∫ t : ℝ, tiltedPhi b a₁ τ t * G t
      = ∫ t : ℝ, ∫ s : ℝ, tiltedPhiHat b a₁ τ s * exp (-(2 * π * I * s * t)) * G t := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [integral_mul_const, integral_tiltedPhiHat_mul_exp hb hb1 h₁ t4 t2]
    _ = ∫ s : ℝ, ∫ t : ℝ, tiltedPhiHat b a₁ τ s * exp (-(2 * π * I * s * t)) * G t :=
        integral_integral_swap hprod
    _ = ∫ s : ℝ, tiltedPhiHat b a₁ τ s * betaValue b a₂ c (w s) := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only
        rw [← betaIntegral_eq hb (Or.inl hd) h₂ hc (hwim s).1 (hwim s).2, betaIntegral,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [← hGw]; ring
    _ = _ := ?_
  set p₁ := c - a₁ + h * I with hp₁
  set p₂ := c - a₂ + h * I with hp₂
  set D := p₂ + h * I with hD
  set M := p₁ + h * I with hM
  set e : ℂ := -(τ * I) - h * I - D with he
  set C : ℂ := betaKappa b ^ 2 * exp (-4 * π * h * (a₂ - h * I)) / faddeevPhi b p₂ *
    exp (π * I * (D ^ 2 + 2 * I * h * D)) * exp (-2 * π * τ * M) with hC
  have eim : e.im = -τ - 3 * H + a₂.im - c.im := by
    simp [he, hD, hp₂, h, ← hH]; ring
  have Mim : M.im = c.im - a₁.im + 2 * H := by
    simp [hM, hp₁, h, ← hH]; ring
  have p1im : p₁.im = c.im - a₁.im + H := by simp [hp₁, h, ← hH]
  have p2im : p₂.im = c.im - a₂.im + H := by simp [hp₂, h, ← hH]
  have heb : |e.im| < H := by rw [eim, abs_lt]; constructor <;> linarith
  have key : ∀ s : ℝ, tiltedPhiHat b a₁ τ s * betaValue b a₂ c (w s) =
      C * (exp (-(2 * π * I * M * (-s : ℝ))) / faddeevPhi b ((-s : ℝ) + e)) := by
    intro s
    set k : ℂ := s + τ * I with hk
    set z := k + h * I with hz
    have zim : z.im = τ + H := by simp [hz, hk, h, ← hH]
    have zb : |z.im| < H := by rw [zim, abs_lt]; constructor <;> linarith
    have zDb : |(z + D).im| < H := by
      rw [add_im, zim, show D.im = c.im - a₂.im + 2 * H by simp [hD, p2im, h, ← hH]; ring,
        abs_lt]
      constructor <;> linarith
    have q1 := faddeevPhi_mul_neg' hb (z := z) zb
    have q2 := faddeevPhi_mul_neg' hb (z := z + D) zDb
    have n1 := faddeevPhi_ne_zero' hb zb
    have n2 := faddeevPhi_ne_zero' hb (z := -z) (by rwa [neg_im, abs_neg])
    have n3 := faddeevPhi_ne_zero' hb (z := -(z + D)) (by rwa [neg_im, abs_neg])
    have n4 : faddeevPhi b p₂ ≠ 0 := faddeevPhi_ne_zero' hb (by
      rw [p2im, abs_lt]; constructor <;> linarith)
    simp only [tiltedPhiHat, betaValue, hC, ← hH, hw]
    rw [show (H : ℂ) = h from rfl, ← hk, show -k - (h : ℂ) * I = -z by rw [hz]; ring,
      show -(-2 * I * h - k) - h * I = z by rw [hz]; ring,
      show c - a₂ + h * I - (-2 * I * h - k) = z + D by rw [hz, hD, hp₂]; ring,
      show ((-s : ℝ) : ℂ) + e = -(z + D) by rw [he, hz, hk]; push_cast; ring, ← hp₂]
    have q : exp (π * I * z ^ 2) * exp (-2 * π * I * k * (a₁ - h * I)) *
        exp (-2 * π * I * (-2 * I * h - k) * (a₂ - h * I)) *
        exp (π * I * (z + D) ^ 2) =
        exp (π * I * z ^ 2) * exp (π * I * z ^ 2) * exp (-4 * π * h * (a₂ - h * I)) *
          exp (π * I * (D ^ 2 + 2 * I * h * D)) * exp (-2 * π * τ * M) *
          exp (-(2 * π * I * M * (-s : ℝ))) := by
      simp only [← exp_add]; congr 1
      rw [hz, hk, hM, hp₁, hD, hp₂]; push_cast
      linear_combination (4 * (π : ℂ) * h * (a₂ - h * I) +
        2 * π * τ * (c - a₁ + 2 * h * I)) * I_sq
    have e1 := exp_ne_zero ((π : ℂ) * I * z ^ 2)
    generalize exp (π * I * z ^ 2) = E1 at q q1 e1 ⊢
    generalize exp (π * I * (z + D) ^ 2) = E2 at q q2 ⊢
    generalize faddeevPhi b z = P at q1 n1 ⊢
    generalize faddeevPhi b (-z) = P' at q1 n2 ⊢
    generalize faddeevPhi b (z + D) = R at q2 ⊢
    generalize faddeevPhi b (-(z + D)) = R' at q2 n3 ⊢
    generalize faddeevPhi b 0 ^ 2 = γ at q1 q2
    generalize exp (-2 * π * I * k * (a₁ - h * I)) = X1 at q ⊢
    generalize exp (-2 * π * I * (-2 * I * h - k) * (a₂ - h * I)) = X2 at q ⊢
    generalize exp (-4 * π * h * (a₂ - h * I)) = X3 at q ⊢
    generalize exp (π * I * (D ^ 2 + 2 * I * h * D)) = X4 at q ⊢
    generalize exp (-2 * π * τ * M) = X5 at q ⊢
    generalize exp (-(2 * π * I * M * ((-s : ℝ) : ℂ))) = X6 at q ⊢
    field_simp
    refine mul_left_cancel₀ e1 ?_
    linear_combination betaKappa b ^ 2 * E1 * X1 * X2 * q2 +
      betaKappa b ^ 2 * γ * q - betaKappa b ^ 2 * E1 * X3 * X4 * X5 * X6 * q1
  have p1b : |p₁.im| < H := by rw [p1im, abs_lt]; constructor <;> linarith
  have q0 := faddeevPhi_mul_neg' hb (z := p₁) p1b
  have n5 := faddeevPhi_ne_zero' hb p1b
  rw [integral_congr_ae (Eventually.of_forall key), integral_const_mul,
    integral_neg_eq_self (fun s : ℝ => exp (-(2 * π * I * M * s)) / faddeevPhi b (s + e)),
    integral_exp_div_faddeevPhi hb hb1 heb (by rw [Mim]; linarith) (by rw [Mim, eim]; linarith)]
  rw [← hH, show (H : ℂ) = h from rfl, show -M + h * I = -p₁ by rw [hM]; ring,
    eq_div_of_mul_eq n5 ((mul_comm _ _).trans q0), hC]
  have q : exp (-4 * π * h * (a₂ - h * I)) * exp (π * I * (D ^ 2 + 2 * I * h * D)) *
      exp (-2 * π * τ * M) * exp (2 * π * I * M * (e + h * I)) * exp (π * I * p₁ ^ 2) =
      exp (π * I * ((p₁ - p₂) ^ 2 - 2 * I * h * (p₁ + p₂) + 4 * I * h * c - h ^ 2)) := by
    simp only [← exp_add]; congr 1
    rw [hM, he, hD, hp₂, hp₁]
    linear_combination (-(2 * (π : ℂ) * τ * (c - a₁ + 2 * h * I)) -
      π * h * (4 * a₂ - 5 * h * I)) * I_sq
  rw [← q]
  field_simp

end StateIntegral
