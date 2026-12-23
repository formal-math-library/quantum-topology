import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The profile of the capped first piece

Near the new core the height of the exterior, one less than the squared radius, is replaced by an
increasing profile that is positive and agrees with it from one half on. A circle point `z` and a
height `h` with `|z - 1|² h = ε` give a point of the edge of the first piece; the sign of its
suture function `2 |z - 1|² - h Im z` is read from the angle.

## Main definitions

* `Canon.Sutured.capInverse`, `Canon.Sutured.capProfile`, `Canon.Sutured.edgeAngle`

## Main results

* `Canon.Sutured.cos_edgeAngle`
* `Canon.Sutured.pos_iff_im_neg_of_half_le`
* `Canon.Sutured.suture_bounds`, `Canon.Sutured.pos_iff_angle_lt`
-/

noncomputable section

open Set Real
open scoped Real ContDiff

namespace Canon.Sutured

/-- The inverse of the profile: a function on the positive half line that is the identity from one
half on and falls below minus one before one quarter. -/
def capInverse (y : ℝ) : ℝ := y - 20 * (expNegInvGlue (1 / 2 - y) / y)

theorem capInverse_le {y : ℝ} (hy : 0 < y) : capInverse y ≤ y :=
  sub_le_self _ (mul_nonneg (by norm_num) (div_nonneg (expNegInvGlue.nonneg _) hy.le))

theorem capInverse_of_half_le {y : ℝ} (hy : 1 / 2 ≤ y) : capInverse y = y := by
  rw [capInverse, expNegInvGlue.zero_of_nonpos (by linarith), zero_div, mul_zero, sub_zero]

theorem capInverse_lt {y : ℝ} (hy : 0 < y) (h : y < 1 / 2) : capInverse y < y :=
  sub_lt_self _ (mul_pos (by norm_num) (div_pos (expNegInvGlue.pos_of_pos (by linarith)) hy))

theorem contDiffAt_capInverse {y : ℝ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ capInverse y :=
  contDiffAt_id.sub (contDiffAt_const.mul
    ((expNegInvGlue.contDiff.contDiffAt.comp y (contDiffAt_const.sub contDiffAt_id)).div
      contDiffAt_id hy))

theorem one_le_deriv_capInverse {y : ℝ} (hy : 0 < y) : 1 ≤ deriv capInverse y := by
  have hg := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) (1 / 2 - y)).hasDerivAt
  have hd : HasDerivAt capInverse _ y :=
    (hasDerivAt_id' y).sub (((hg.comp y ((hasDerivAt_id' y).const_sub (1 / 2))).div
      (hasDerivAt_id' y) hy.ne').const_mul 20)
  rw [hd.deriv]
  have h0 : 0 ≤ deriv expNegInvGlue (1 / 2 - y) := expNegInvGlue.monotone.deriv_nonneg
  refine le_sub_self_iff _ |>.2 (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg y)))
  simp only [Function.comp_apply]
  nlinarith [expNegInvGlue.nonneg (1 / 2 - y), mul_nonneg h0 hy.le]

theorem strictMonoOn_capInverse : StrictMonoOn capInverse (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hy => (contDiffAt_capInverse (ne_of_gt hy)).continuousAt.continuousWithinAt)
    fun _ hy => zero_lt_one.trans_le (one_le_deriv_capInverse (interior_subset hy))

theorem capInverse_quarter_le : capInverse (1 / 4) ≤ -1 := by
  have h4 : exp 4 ≤ 64 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have h : exp (-4) * 64 ≥ 1 := by
    rw [exp_neg, inv_mul_eq_div, ge_iff_le, le_div_iff₀ (exp_pos 4), one_mul]
    exact h4
  rw [capInverse, expNegInvGlue, if_neg (by norm_num)]
  norm_num
  linarith

theorem exists_capProfile :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ ∀ h, 0 < η h ∧ capInverse (η h) = h := by
  set Z : ℝ → ℝ := fun x => capInverse (exp x)
  have hZd : ContDiff ℝ ∞ Z := contDiff_iff_contDiffAt.2 fun x =>
    (contDiffAt_capInverse (exp_pos x).ne').comp x contDiff_exp.contDiffAt
  have hZ' : ∀ x, HasDerivAt Z (deriv capInverse (exp x) * exp x) x := fun x =>
    (((contDiffAt_capInverse (exp_pos x).ne').differentiableAt (by simp)).hasDerivAt).comp x
      (Real.hasDerivAt_exp x)
  have hm : StrictMono Z := fun a b h =>
    strictMonoOn_capInverse (exp_pos a) (exp_pos b) (exp_lt_exp.2 h)
  have htop : Filter.Tendsto Z Filter.atTop Filter.atTop := tendsto_exp_atTop.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact (capInverse_of_half_le (by linarith [one_le_exp hx])).symm
  have hbot : Filter.Tendsto Z Filter.atBot Filter.atBot := by
    refine Filter.tendsto_atBot_mono' Filter.atBot ?_
      (Filter.tendsto_id.atBot_div_const (show (0 : ℝ) < 4 by norm_num))
    filter_upwards [Filter.eventually_le_atBot (-2 : ℝ)] with x hx
    have hy : exp x ≤ 1 / 4 := by
      have := add_one_le_exp (2 : ℝ)
      have h2 : exp x * exp 2 ≤ 1 := by rw [← exp_add]; exact exp_le_one_iff.2 (by linarith)
      have h4 : (4 : ℝ) ≤ exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
        nlinarith [add_one_le_exp (1 : ℝ)]
      nlinarith [exp_pos x]
    have hg : 1 / 64 ≤ expNegInvGlue (1 / 2 - exp x) := by
      refine le_trans ?_ (expNegInvGlue.monotone (show 1 / 4 ≤ 1 / 2 - exp x by linarith))
      have := capInverse_quarter_le
      rw [capInverse, show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at this
      linarith
    show capInverse (exp x) ≤ x / 4
    have hinv : 1 - x ≤ (exp x)⁻¹ := by
      rw [← exp_neg]
      linarith [add_one_le_exp (-x)]
    rw [capInverse, div_eq_mul_inv]
    nlinarith [mul_le_mul hg hinv (by linarith) (expNegInvGlue.nonneg _)]
  let e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective Z (hZd.continuous.surjective htop hbot)).toHomeomorph
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv
    (fun x => (mul_pos (zero_lt_one.trans_le (one_le_deriv_capInverse (exp_pos x)))
      (exp_pos x)).ne') hZ' hZd
  exact ⟨fun h => exp (e.symm h), contDiff_exp.comp he,
    fun h => ⟨exp_pos _, e.apply_symm_apply h⟩⟩

/-- A positive height that is the identity from one half on, greater before, and at least one
quarter from minus one on. -/
def capProfile : ℝ → ℝ := exists_capProfile.choose

theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile := exists_capProfile.choose_spec.1

theorem capProfile_pos (h : ℝ) : 0 < capProfile h := (exists_capProfile.choose_spec.2 h).1

theorem capInverse_capProfile (h : ℝ) : capInverse (capProfile h) = h :=
  (exists_capProfile.choose_spec.2 h).2

theorem capInverse_le_iff {y h : ℝ} (hy : 0 < y) : capInverse y ≤ h ↔ y ≤ capProfile h := by
  conv_lhs => rw [← capInverse_capProfile h]
  exact strictMonoOn_capInverse.le_iff_le hy (capProfile_pos h)

theorem capInverse_eq_iff {y h : ℝ} (hy : 0 < y) : capInverse y = h ↔ y = capProfile h := by
  conv_lhs => rw [← capInverse_capProfile h]
  exact strictMonoOn_capInverse.injOn.eq_iff hy (capProfile_pos h)

theorem le_capProfile (h : ℝ) : h ≤ capProfile h := by
  conv_lhs => rw [← capInverse_capProfile h]
  exact capInverse_le (capProfile_pos h)

theorem capProfile_of_half_le {h : ℝ} (hh : 1 / 2 ≤ h) : capProfile h = h :=
  ((capInverse_eq_iff (by linarith)).1 (capInverse_of_half_le hh)).symm

theorem lt_capProfile {h : ℝ} (hh : h < 1 / 2) : h < capProfile h := by
  rcases le_or_gt (1 / 2) (capProfile h) with hp | hp
  · exact hh.trans_le hp
  · conv_lhs => rw [← capInverse_capProfile h]
    exact capInverse_lt (capProfile_pos h) hp

theorem quarter_le_capProfile {h : ℝ} (hh : -1 ≤ h) : 1 / 4 ≤ capProfile h :=
  (capInverse_le_iff (by norm_num)).1 (capInverse_quarter_le.trans hh)

/-- The squared distance from one of the point with angle `θ`. -/
theorem normSq_exp_sub_one (θ : ℝ) :
    Complex.normSq ((Circle.exp θ : ℂ) - 1) = 2 - 2 * cos θ := by
  rw [normSq_sub_one (Circle.norm_coe _), Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The angle in the upper half at which the squared distance from one is `ε / x`. -/
def edgeAngle (ε x : ℝ) : ℝ := arccos (1 - ε / (2 * x))

theorem edgeAngle_mem_Icc {ε x : ℝ} : edgeAngle ε x ∈ Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem edgeAngle_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) : 0 < edgeAngle ε x :=
  arccos_pos.2 (sub_lt_self _ (by positivity))

theorem cos_edgeAngle {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (h : ε ≤ 4 * x) :
    (2 - 2 * cos (edgeAngle ε x)) * x = ε := by
  have h2 : ε / (2 * x) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  rw [edgeAngle, cos_arccos (by linarith) (sub_le_self _ (by positivity))]
  field_simp
  ring

/-! ### The sign of the suture function -/

theorem im_sq_eq {z : ℂ} (hz : ‖z‖ = 1) :
    z.im ^ 2 = Complex.normSq (z - 1) * (1 - Complex.normSq (z - 1) / 4) := by
  have h := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz, one_pow] at h
  rw [normSq_sub_one hz]
  linear_combination -h

/-- On the edge above height one half the suture function is the opposite of the imaginary part
in sign. -/
theorem pos_iff_im_neg_of_half_le {z : ℂ} (hz : ‖z‖ = 1) {ε h : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 300) (hh : 1 / 2 ≤ h) (he : Complex.normSq (z - 1) * h = ε) :
    z.im ≠ 0 ∧ 2 * Complex.normSq (z - 1) - h * z.im ≠ 0 ∧
      (0 < 2 * Complex.normSq (z - 1) - h * z.im ↔ z.im < 0) := by
  set G := Complex.normSq (z - 1)
  have hG : 0 < G := by nlinarith
  have hG2 : G ≤ 2 * ε := by nlinarith
  have him := im_sq_eq hz
  have hbig : 4 * G ^ 2 < h ^ 2 * z.im ^ 2 := by
    rw [him]
    have : G < 1 / 150 := by linarith
    nlinarith [mul_le_mul hh hh (by norm_num) (by linarith : (0 : ℝ) ≤ h)]
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have : 0 < 2 * G - h * z.im := by nlinarith
    exact ⟨hi.ne, this.ne', iff_of_true this hi⟩
  · rw [hi] at hbig
    nlinarith
  · have : 2 * G - h * z.im < 0 := by nlinarith
    exact ⟨hi.ne', this.ne, iff_of_false this.not_gt hi.not_gt⟩

/-- The suture of the first piece lies in the upper half, below height one quarter, at distance
more than four times the width. -/
theorem suture_bounds {z : ℂ} (hz : ‖z‖ = 1) {ε h : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 300)
    (hh : 0 < h) (he : Complex.normSq (z - 1) * h = ε)
    (hs : 2 * Complex.normSq (z - 1) - h * z.im = 0) :
    0 < z.im ∧ 4 * ε < Complex.normSq (z - 1) ∧ h < 1 / 4 := by
  set G := Complex.normSq (z - 1)
  have hG : 0 < G := (Complex.normSq_nonneg _).lt_of_ne' fun h0 => by
    rw [show G = 0 from h0, zero_mul] at he
    exact hε.ne he
  have hhi : h * z.im = 2 * G := by linarith
  have hi : 0 < z.im := pos_of_mul_pos_right (hhi ▸ by positivity) hh.le
  have hbound : 4 * ε < G := by
    by_contra! hcon
    have h1 : 2 * G ^ 2 = ε * z.im := by linear_combination -G * hhi + z.im * he
    have h2 : 4 * G ^ 3 = ε ^ 2 * (1 - G / 4) := mul_left_cancel₀ hG.ne' (by
      linear_combination (2 * G ^ 2 + ε * z.im) * h1 + ε ^ 2 * im_sq_eq hz)
    have hG3 : G ^ 3 ≤ (4 * ε) ^ 3 := pow_le_pow_left₀ hG.le hcon 3
    have : G ≤ 1 := by linarith
    nlinarith [mul_pos hε hε]
  exact ⟨hi, hbound, by nlinarith⟩

/-- Along one turn of the edge the suture function changes its sign only at the suture. -/
theorem pos_iff_angle_lt {θ θ₀ ε h h₀ : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 300)
    (hθ : θ ∈ Ioo 0 (2 * π)) (hθ₀ : θ₀ ∈ Ioo 0 (2 * π))
    (hh₀ : 0 < h₀) (he : (2 - 2 * cos θ) * h = ε) (he₀ : (2 - 2 * cos θ₀) * h₀ = ε)
    (hs₀ : 2 * (2 - 2 * cos θ₀) - h₀ * sin θ₀ = 0) :
    (0 < 2 * (2 - 2 * cos θ) - h * sin θ ↔ θ₀ < θ) ∧
      (2 * (2 - 2 * cos θ) - h * sin θ = 0 ↔ θ = θ₀) := by
  have hup : ∀ t ∈ Ioo (0 : ℝ) (2 * π), 0 < sin t → t < π := fun t ht hst => by
    by_contra! hc
    have h0 := sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith) (by linarith [ht.2])
    rw [sin_sub_pi] at h0
    linarith
  have hbound := suture_bounds (z := Circle.exp θ₀) (Circle.norm_coe _) hε hε' hh₀
    (by rw [normSq_exp_sub_one]; exact he₀)
    (by rw [normSq_exp_sub_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; exact hs₀)
  have hsin₀ : 0 < sin θ₀ := by
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hbound.1
  have hθ₀π := hup _ hθ₀ hsin₀
  set G := 2 - 2 * cos θ with hGdef
  set G₀ := 2 - 2 * cos θ₀ with hG₀def
  have hG₀ : 0 < G₀ := by nlinarith [mul_pos hh₀ hsin₀]
  have hG : 0 < G := (sub_nonneg.2 (by linarith [cos_le_one θ])).lt_of_ne' fun h0 => by
    rw [show G = 0 from h0, zero_mul] at he
    exact hε.ne he
  have hh : 0 < h := pos_of_mul_pos_right (he ▸ hε) hG.le
  rcases le_or_gt (sin θ) 0 with hs | hs
  · have hpos : 0 < 2 * G - h * sin θ := by nlinarith
    have hlt : θ₀ < θ := by
      by_contra! hc
      exact hs.not_gt (sin_pos_of_pos_of_lt_pi hθ.1 (hc.trans_lt hθ₀π))
    exact ⟨iff_of_true hpos hlt, iff_of_false hpos.ne' hlt.ne'⟩
  have hθπ := hup _ hθ hs
  set p : ℝ → ℝ := fun x => 4 * x ^ 3 + ε ^ 2 * x / 4 - ε ^ 2
  have hp : StrictMono p := fun x y hxy => by
    have : x ^ 3 < y ^ 3 := Odd.strictMono_pow (by decide) hxy
    show 4 * x ^ 3 + ε ^ 2 * x / 4 - ε ^ 2 < 4 * y ^ 3 + ε ^ 2 * y / 4 - ε ^ 2
    nlinarith [mul_pos hε hε]
  have hkey : ∀ {t k : ℝ}, (2 - 2 * cos t) * k = ε →
      (2 * (2 - 2 * cos t) - k * sin t) * (2 * (2 - 2 * cos t) + k * sin t) *
        (2 - 2 * cos t) = p (2 - 2 * cos t) := fun {t k} hk => by
    have hsq := sin_sq_add_cos_sq t
    simp only [p]
    linear_combination (-(k ^ 2) * (2 - 2 * cos t)) * hsq -
      ((2 - 2 * cos t) * k + ε) * (1 + cos t) / 2 * hk
  have hp₀ : p G₀ = 0 := by rw [← hkey he₀]; simp [← hG₀def, hs₀]
  have hfac : 0 < (2 * G + h * sin θ) * G := by positivity
  have hpG : p G = (2 * G - h * sin θ) * ((2 * G + h * sin θ) * G) := by
    rw [← hkey he, mul_assoc]
  have hmono : StrictMonoOn (fun t => 2 - 2 * cos t) (Icc 0 π) := fun a ha b hb hab => by
    show 2 - 2 * cos a < 2 - 2 * cos b
    linarith [strictAntiOn_cos ha hb hab]
  constructor
  · rw [← mul_pos_iff_of_pos_right hfac, ← hpG, ← hp₀, hp.lt_iff_lt]
    exact hmono.lt_iff_lt ⟨hθ₀.1.le, hθ₀π.le⟩ ⟨hθ.1.le, hθπ.le⟩
  · rw [← mul_eq_zero_iff_right hfac.ne', ← hpG, ← hp₀, hp.injective.eq_iff]
    exact hmono.injOn.eq_iff ⟨hθ.1.le, hθπ.le⟩ ⟨hθ₀.1.le, hθ₀π.le⟩

end Canon.Sutured

end
