import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Critical values of the twist functions

The twist function of `k` sends `z + z⁻¹` to `v = -(z - 1)(W - 1) / ((z + 1)(W + 1))`, where
`W = ± z ^ k`; the Riley curve of a double twist knot equates two of them. At a critical point
`W - W⁻¹ = -k (z - z⁻¹)`. A critical value has negative real part and belongs to one `k` only:
for fixed value the difference `log ‖W‖ - k log ‖z‖`, continued to real `k`, is strictly
decreasing, as its derivative is `-log ‖z‖`.

## Main results

* `Canon.CharacterVariety.IsTwistCritical.re_twistValue_neg`
* `Canon.CharacterVariety.IsTwistCritical.eq_of_twistValue_eq`
-/

noncomputable section

open Complex

namespace Canon.CharacterVariety

/-- The value of a twist function at the parameters `z` and `W`. -/
def twistValue (z W : ℂ) : ℂ :=
  -((z - 1) * (W - 1) / ((z + 1) * (W + 1)))

/-- The parameters `z` and `W = ± z ^ k` are a critical point of the twist function of `k`. -/
structure IsTwistCritical (k : ℕ) (z W : ℂ) : Prop where
  ne_zero : z ≠ 0
  sq_ne_one : z ^ 2 ≠ 1
  eq_pow_or : W = z ^ k ∨ W = -z ^ k
  sub_inv : W - W⁻¹ = -k * (z - z⁻¹)

/-- The imaginary part of a power on the unit circle. -/
theorem abs_im_pow_lt {z : ℂ} (hz : ‖z‖ = 1) (him : z.im ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    |(z ^ k).im| < k * |z.im| := by
  have hre : |z.re| < 1 := by
    rw [← hz]
    exact abs_re_lt_norm.2 him
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_two, mul_im, show z.re * z.im + z.im * z.re = 2 * (z.re * z.im) by ring, abs_mul,
      abs_mul, abs_two, Nat.cast_two]
    gcongr
    exact mul_lt_of_lt_one_left (abs_pos.2 him) hre
  | succ k hk ih =>
    have hk1 : |(z ^ k).re| ≤ 1 := (abs_re_le_norm _).trans (by rw [norm_pow, hz, one_pow])
    rw [pow_succ, mul_im, Nat.cast_succ, add_mul, one_mul]
    calc |(z ^ k).re * z.im + (z ^ k).im * z.re|
        ≤ |(z ^ k).re| * |z.im| + |(z ^ k).im| * |z.re| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * |z.im| + |(z ^ k).im| * 1 := by
          gcongr
      _ < k * |z.im| + |z.im| := by linarith

/-- The hyperbolic sine of a proper multiple. -/
theorem mul_sinh_lt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 2 ≤ k) :
    k * Real.sinh s < Real.sinh (k * s) := by
  have hs0 := Real.sinh_pos_iff.2 hs
  have hc : 1 < Real.cosh s := Real.one_lt_cosh.2 hs.ne'
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_two, Real.sinh_two_mul]
    nlinarith
  | succ k hk ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, Real.sinh_add]
    have h1 := Real.one_le_cosh (k * s)
    have h2 : 0 ≤ Real.sinh (k * s) := Real.sinh_nonneg_iff.2 (by positivity)
    nlinarith

namespace IsTwistCritical

variable {k l : ℕ} {z W : ℂ}

theorem norm_eq (h : IsTwistCritical k z W) : ‖W‖ = ‖z‖ ^ k := by
  rcases h.eq_pow_or with hW | hW <;> simp [hW]

theorem ne_zero' (h : IsTwistCritical k z W) : W ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_eq]
  exact pow_ne_zero _ (norm_ne_zero_iff.2 h.ne_zero)

/-- Inverting both parameters gives a critical point. -/
theorem inv (h : IsTwistCritical k z W) : IsTwistCritical k z⁻¹ W⁻¹ where
  ne_zero := inv_ne_zero h.ne_zero
  sq_ne_one := by simpa [inv_pow] using h.sq_ne_one
  eq_pow_or := h.eq_pow_or.imp (fun hW => by rw [hW, inv_pow]) fun hW => by
    rw [hW, inv_pow, inv_neg]
  sub_inv := by rw [inv_inv, inv_inv]; linear_combination -h.sub_inv

theorem twistValue_inv (h : IsTwistCritical k z W) : twistValue z⁻¹ W⁻¹ = twistValue z W := by
  have hz := h.ne_zero
  have hW := h.ne_zero'
  rw [twistValue, twistValue, neg_inj,
    show (z⁻¹ - 1) * (W⁻¹ - 1) = (z - 1) * (W - 1) * (z⁻¹ * W⁻¹) by field_simp; ring,
    show (z⁻¹ + 1) * (W⁻¹ + 1) = (z + 1) * (W + 1) * (z⁻¹ * W⁻¹) by field_simp; ring,
    mul_div_mul_right _ _ (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hW))]

/-- The imaginary and the real part of the equation of a critical point. -/
theorem im_re_sub_inv (h : IsTwistCritical k z W) :
    W.im * (1 + (normSq W)⁻¹) = -k * (z.im * (1 + (normSq z)⁻¹)) ∧
      W.re * (1 - (normSq W)⁻¹) = -k * (z.re * (1 - (normSq z)⁻¹)) := by
  have e := h.sub_inv
  constructor
  · have := congrArg Complex.im e
    simp only [sub_im, inv_im, mul_im, neg_re, natCast_re, neg_im, natCast_im, sub_re, inv_re,
      div_eq_mul_inv] at this
    linear_combination this
  · have := congrArg Complex.re e
    simp only [sub_im, inv_im, mul_re, neg_re, natCast_re, neg_im, natCast_im, sub_re, inv_re,
      div_eq_mul_inv] at this
    linear_combination this

/-- A critical point lies off the unit circle. -/
theorem norm_ne_one (h : IsTwistCritical k z W) (hk : 2 ≤ k) : ‖z‖ ≠ 1 := by
  intro h1
  have hW1 : ‖W‖ = 1 := by rw [h.norm_eq, h1, one_pow]
  obtain ⟨hi, -⟩ := h.im_re_sub_inv
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, h1, hW1, one_pow, inv_one] at hi
  have him : z.im ≠ 0 := fun h0 => h.sq_ne_one <| by
    have hre : z.re ^ 2 = 1 := by
      have := normSq_eq_norm_sq z
      rw [h1, normSq_apply, h0] at this
      linarith
    refine Complex.ext ?_ ?_
    · rw [pow_two, mul_re, h0, mul_zero, sub_zero, one_re, ← pow_two, hre]
    · rw [pow_two, mul_im, h0, one_im]; ring
  have habs : |W.im| = |(z ^ k).im| := by
    rcases h.eq_pow_or with hW | hW <;> simp [hW]
  have h2 := abs_im_pow_lt h1 him hk
  rw [← habs, show W.im = -(k * z.im) by linarith, abs_neg, abs_mul, Nat.abs_cast] at h2
  exact lt_irrefl _ h2

/-- Outside the unit circle a critical point is not real, and its two imaginary parts have
opposite signs. -/
theorem im_mul_im_neg (h : IsTwistCritical k z W) (hk : 2 ≤ k) (h1 : 1 < ‖z‖) :
    z.im * W.im < 0 := by
  obtain ⟨hi, hr⟩ := h.im_re_sub_inv
  have hzN : 0 < (normSq z)⁻¹ := inv_pos.2 (normSq_pos.2 h.ne_zero)
  have hWN : 0 < (normSq W)⁻¹ := inv_pos.2 (normSq_pos.2 h.ne_zero')
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  by_cases hz0 : z.im = 0
  · exfalso
    rw [hz0, zero_mul, mul_zero, mul_eq_zero] at hi
    have hW0 : W.im = 0 := hi.resolve_right (by positivity)
    have hzr : |z.re| = ‖z‖ := abs_re_eq_norm.2 hz0
    have hWr : |W.re| = ‖z‖ ^ k := by rw [abs_re_eq_norm.2 hW0, h.norm_eq]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, h.norm_eq] at hr
    have hzpos : 0 < ‖z‖ := one_pos.trans h1
    set s := Real.log ‖z‖
    have hs : 0 < s := Real.log_pos h1
    have hexp : ∀ n : ℕ, ‖z‖ ^ n - (‖z‖ ^ n)⁻¹ = 2 * Real.sinh (n * s) := fun n => by
      rw [Real.sinh_eq, Real.exp_nat_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hzpos]
      ring
    have hfac : ∀ {x y : ℝ}, |x| = y → 0 < y → |x * (1 - (y ^ 2)⁻¹)| = |y - y⁻¹| := by
      intro x y hx hy
      rw [abs_mul, hx, ← abs_of_pos hy, ← abs_mul, abs_of_pos hy]
      congr 1
      field_simp
    have habs := congrArg abs hr
    rw [hfac hWr (by positivity), abs_mul, abs_neg, Nat.abs_cast, hfac hzr hzpos, hexp,
      show ‖z‖ - ‖z‖⁻¹ = 2 * Real.sinh s by simpa using hexp 1,
      abs_of_pos (mul_pos two_pos (Real.sinh_pos_iff.2 (by positivity))),
      abs_of_pos (mul_pos two_pos (Real.sinh_pos_iff.2 hs))] at habs
    linarith [mul_sinh_lt hs hk]
  · have e := congrArg (z.im * ·) hi
    have : z.im * W.im * (1 + (normSq W)⁻¹) = -(k * (z.im ^ 2 * (1 + (normSq z)⁻¹))) := by
      linear_combination e
    have : 0 < (k : ℝ) * (z.im ^ 2 * (1 + (normSq z)⁻¹)) := by positivity
    by_contra hc
    nlinarith [mul_nonneg (not_lt.1 hc) (add_nonneg zero_le_one hWN.le)]

/-- A critical value has negative real part. -/
theorem re_twistValue_neg (h : IsTwistCritical k z W) (hk : 2 ≤ k) : (twistValue z W).re < 0 := by
  wlog h1 : 1 < ‖z‖ generalizing z W
  · rw [← h.twistValue_inv]
    refine this h.inv ?_
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 h.ne_zero)]
    exact lt_of_le_of_ne (not_lt.1 h1) (h.norm_ne_one hk)
  have him := h.im_mul_im_neg hk h1
  have hW1 : 1 < ‖W‖ := h.norm_eq ▸ one_lt_pow₀ h1 (by omega)
  have hzp : z + 1 ≠ 0 := fun h0 => by simp [eq_neg_of_add_eq_zero_left h0] at h1
  have hWp : W + 1 ≠ 0 := fun h0 => by simp [eq_neg_of_add_eq_zero_left h0] at hW1
  have hz2 : 1 < normSq z := by rw [normSq_eq_norm_sq]; nlinarith
  have hW2 : 1 < normSq W := by rw [normSq_eq_norm_sq]; nlinarith
  have key : (twistValue z W).re * (normSq (z + 1) * normSq (W + 1)) =
      -((normSq z - 1) * (normSq W - 1) - 4 * (z.im * W.im)) := by
    have hne : normSq (z + 1) * normSq (W + 1) ≠ 0 :=
      mul_ne_zero (normSq_eq_zero.not.2 hzp) (normSq_eq_zero.not.2 hWp)
    rw [twistValue, neg_re, div_re, map_mul, ← add_div, neg_mul, div_mul_cancel₀ _ hne]
    simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, one_re, one_im, normSq_apply]
    ring
  have hpos : 0 < normSq (z + 1) * normSq (W + 1) :=
    mul_pos (normSq_pos.2 hzp) (normSq_pos.2 hWp)
  by_contra hc
  nlinarith [mul_nonneg (not_lt.1 hc) hpos.le, mul_pos (sub_pos.2 hz2) (sub_pos.2 hW2)]

/-- The half traces of `z` and `W` are affine in `1 / k` and `k`, with coefficients that depend
only on the value. -/
theorem halfTrace_eq (h : IsTwistCritical k z W) (hk : 2 ≤ k) :
    (z + z⁻¹) / 2 = (1 + twistValue z W ^ 2) / (1 - twistValue z W ^ 2) +
        2 * twistValue z W / (1 - twistValue z W ^ 2) / k ∧
      (W + W⁻¹) / 2 = (1 + twistValue z W ^ 2) / (1 - twistValue z W ^ 2) +
        k * (2 * twistValue z W / (1 - twistValue z W ^ 2)) := by
  have hn := h.norm_ne_one hk
  have hWn : ‖W‖ ≠ 1 := by
    rw [h.norm_eq, Ne, pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)]
    exact hn
  have hzp : z + 1 ≠ 0 := fun h0 => by simp [eq_neg_of_add_eq_zero_left h0] at hn
  have hWp : W + 1 ≠ 0 := fun h0 => by simp [eq_neg_of_add_eq_zero_left h0] at hWn
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hzW := mul_ne_zero h.ne_zero h.ne_zero'
  set v := twistValue z W
  set d := (z + 1) * (W + 1)
  have hd : d ≠ 0 := mul_ne_zero hzp hWp
  have hv : v * d = -((z - 1) * (W - 1)) := by
    simp only [v, d, twistValue, neg_mul, div_mul_cancel₀ _ hd]
  have hsub : (W ^ 2 - 1) * z = -k * (z ^ 2 - 1) * W := by
    have e := h.sub_inv
    have h1 := h.ne_zero
    have h2 := h.ne_zero'
    field_simp at e
    linear_combination e
  have hv1 : 1 - v ^ 2 ≠ 0 := by
    intro h0
    have : (1 - v ^ 2) * d ^ 2 = 4 * (z + W) * (z * W + 1) := by
      linear_combination (-(v * d) + (z - 1) * (W - 1)) * hv
    rw [h0, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at this
    rcases this with (h4 | hsum) | hprod
    · norm_num at h4
    · have e := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hsum)
      simp only [norm_neg, h.norm_eq] at e
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [eq_comm, pow_succ, mul_left_eq_self₀, pow_eq_one_iff_of_nonneg (norm_nonneg z)
        (by omega)] at e
      exact hn (e.resolve_right (norm_ne_zero_iff.2 h.ne_zero))
    · have e := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hprod)
      simp only [norm_neg, norm_mul, h.norm_eq, norm_one, ← pow_succ'] at e
      exact hn ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 e)
  have hvd : (1 - v ^ 2) * d ^ 2 = 4 * (z + W) * (z * W + 1) := by
    linear_combination (-(v * d) + (z - 1) * (W - 1)) * hv
  have hpd : (1 + v ^ 2) * d ^ 2 = 2 * ((z ^ 2 + 1) * (W ^ 2 + 1) + 4 * (z * W)) := by
    linear_combination (v * d - (z - 1) * (W - 1)) * hv
  have hqd : 2 * v * d ^ 2 = -2 * ((z ^ 2 - 1) * (W ^ 2 - 1)) := by linear_combination (2 * d) * hv
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  rw [← mul_div_mul_right (1 + v ^ 2) _ hd2, ← mul_div_mul_right (2 * v) _ hd2, hvd, hpd, hqd]
  have hD : 4 * (z + W) * (z * W + 1) ≠ 0 := hvd ▸ mul_ne_zero hv1 hd2
  have := h.ne_zero
  have := h.ne_zero'
  generalize hD' : 4 * (z + W) * (z * W + 1) = D at hD
  constructor
  · field_simp
    rw [← hD']
    linear_combination (4 * (z ^ 2 - 1)) * hsub
  · field_simp
    rw [← hD']
    linear_combination (4 * (W ^ 2 - 1)) * hsub

end IsTwistCritical

/-- The derivative of the logarithm of the absolute value. -/
theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x ≠ 0) : HasDerivAt (fun y => Real.log ‖f y‖) (f' / f x).re x := by
  have h := (reCLM.hasFDerivAt.comp_hasDerivAt x
    ((hf.div_const (f x)).clog_real (by simp [hx]))).add_const (Real.log ‖f x‖)
  simp only [reCLM_apply, div_self hx, div_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_ne hx] with y hy
  simp [log_re, Real.log_div (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 hx)]

variable {k l : ℕ}

/-- Two critical points outside the unit circle with the same half traces, as functions of the
parameter, have the same parameter. -/
private theorem false_of_lt (hk : 2 ≤ k) (hkl : k < l) {p q z₁ W₁ z₂ W₂ : ℂ}
    (h₁ : IsTwistCritical k z₁ W₁) (n₁ : 1 < ‖z₁‖) (a₁ : (z₁ + z₁⁻¹) / 2 = p + q / k)
    (b₁ : (W₁ + W₁⁻¹) / 2 = p + k * q)
    (h₂ : IsTwistCritical l z₂ W₂) (n₂ : 1 < ‖z₂‖) (a₂ : (z₂ + z₂⁻¹) / 2 = p + q / l)
    (b₂ : (W₂ + W₂⁻¹) / 2 = p + l * q) : False := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1 : (1 : ℝ) < k := Nat.one_lt_cast.2 (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hz1 := h₁.ne_zero
  have hW1 := h₁.ne_zero'
  -- the two half traces at `k` have imaginary parts of opposite signs
  have him : (p + q / k).im * (p + k * q).im < 0 := by
    have hN : ∀ {w : ℂ}, 1 < ‖w‖ → 0 < 1 - (normSq w)⁻¹ := fun {w} hw =>
      sub_pos.2 (inv_lt_one_of_one_lt₀ (by rw [normSq_eq_norm_sq]; nlinarith))
    have hW : 1 < ‖W₁‖ := h₁.norm_eq ▸ one_lt_pow₀ n₁ (by omega)
    rw [← a₁, ← b₁]
    have e : (z₁.im + -z₁.im * (normSq z₁)⁻¹) / 2 * ((W₁.im + -W₁.im * (normSq W₁)⁻¹) / 2) =
        z₁.im * W₁.im * ((1 - (normSq z₁)⁻¹) * (1 - (normSq W₁)⁻¹) / 4) := by ring
    rw [div_ofNat_im, div_ofNat_im, add_im, add_im, inv_im, inv_im]
    simp only [div_eq_mul_inv] at e ⊢
    rw [e]
    exact mul_neg_of_neg_of_pos (h₁.im_mul_im_neg hk n₁)
      (by have := hN n₁; have := hN hW; positivity)
  have hpq : p ^ 2 - q ^ 2 = 1 := by
    have e := h₁.sub_inv
    have hq : ((k : ℂ) ^ 2 - 1) ≠ 0 := by
      intro h0
      have : ((k ^ 2 : ℕ) : ℂ) = (1 : ℕ) := by push_cast; linear_combination h0
      have := Nat.cast_injective this
      nlinarith
    refine mul_left_cancel₀ hq ?_
    have e1 : (p + q / k) ^ 2 - 1 = ((z₁ - z₁⁻¹) / 2) ^ 2 := by rw [← a₁]; field_simp; ring
    have e2 : (p + k * q) ^ 2 - 1 = (-k * (z₁ - z₁⁻¹) / 2) ^ 2 := by
      rw [← b₁, ← e]; field_simp; ring
    have e3 : (p + k * q) ^ 2 - 1 = k ^ 2 * ((p + q / k) ^ 2 - 1) := by rw [e1, e2]; ring
    field_simp at e3
    linear_combination -e3
  have hroot : ∀ w : ℂ, (w ^ (2⁻¹ : ℂ)) ^ 2 = w := fun w => cpow_ofNat_inv_pow w 2
  set c : ℝ → ℂ := fun j => p + q / j
  have hline : ∀ j : ℝ, (k : ℝ) ≤ j → (c j).im ≠ 0 := by
    intro j hj h0
    have e1 : (p + q / k).im = p.im + q.im / k := by simp [div_natCast_im]
    have e2 : (p + k * q).im = p.im + k * q.im := by simp
    have e0 : p.im + q.im / j = 0 := by simpa [c, div_ofReal_im] using h0
    rw [e1, e2] at him
    have hj0 : 0 < j := hk0.trans_le hj
    have hle : j⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk0 hj
    have hlt : (k : ℝ)⁻¹ < k := (inv_lt_one_of_one_lt₀ hk1).trans hk1
    have e : (p.im + q.im / k) * (p.im + k * q.im) =
        q.im ^ 2 * (((k : ℝ)⁻¹ - j⁻¹) * (k - j⁻¹)) := by
      rw [show p.im = -(q.im / j) by linarith]
      ring
    nlinarith [mul_nonneg (sq_nonneg q.im) (mul_nonneg (sub_nonneg.2 hle)
      (sub_nonneg.2 (hle.trans hlt.le)))]
  -- continue the square root of `c ^ 2 - 1` from its value at `k`
  obtain ⟨σ, hσ, hσk⟩ : ∃ σ : ℂ, σ ^ 2 = -1 ∧
      σ * (1 - c k ^ 2) ^ (2⁻¹ : ℂ) = (z₁ - z₁⁻¹) / 2 := by
    have hck : c k = (z₁ + z₁⁻¹) / 2 := by simp [c, a₁]
    have hsq : ((1 - c k ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 = 1 - c k ^ 2 := hroot _
    have : (I * (1 - c k ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 = ((z₁ - z₁⁻¹) / 2) ^ 2 := by
      rw [mul_pow, hsq, I_sq, hck]; field_simp; ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ this with h | h
    · exact ⟨I, I_sq, h⟩
    · exact ⟨-I, by rw [neg_sq, I_sq], by rw [neg_mul, h, neg_neg]⟩
  set s : ℝ → ℂ := fun j => σ * (1 - c j ^ 2) ^ (2⁻¹ : ℂ)
  have hs2 : ∀ j, s j ^ 2 = c j ^ 2 - 1 := fun j => by
    simp only [s, mul_pow, hσ, hroot]; ring
  have hslit : ∀ j : ℝ, (k : ℝ) ≤ j → 1 - c j ^ 2 ∈ slitPlane := fun j hj => by
    rw [mem_slitPlane_iff]
    by_cases hre : (c j).re = 0
    · left
      simp only [sub_re, one_re, pow_two, mul_re, hre]
      nlinarith [sq_nonneg (c j).im]
    · right
      simp only [sub_im, one_im, pow_two, mul_im]
      intro h0
      have : (c j).re * (c j).im = 0 := by linarith
      exact (mul_ne_zero hre (hline j hj)) this
  have hs0 : ∀ j : ℝ, (k : ℝ) ≤ j → s j ≠ 0 := fun j hj h0 => by
    have := hs2 j
    rw [h0, zero_pow two_ne_zero] at this
    exact slitPlane_ne_zero (hslit j hj) (by linear_combination this)
  set Z : ℝ → ℂ := fun j => c j + s j
  set V : ℝ → ℂ := fun j => p + j * q - j * s j
  have hZmul : ∀ j, Z j * (c j - s j) = 1 := fun j => by
    simp only [Z]; linear_combination -hs2 j
  have hZ0 : ∀ j, Z j ≠ 0 := fun j h0 => by simpa [h0] using hZmul j
  have hV0 : ∀ j : ℝ, (k : ℝ) ≤ j → V j ≠ 0 := fun j hj h0 => by
    have hjC : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 (hk0.trans_le hj).ne'
    have e : V j * (p + j * q + j * s j) = 1 := by
      simp only [V]
      have := hs2 j
      simp only [c] at this
      field_simp at this
      linear_combination (-1 : ℂ) * this + (1 - (j : ℂ) ^ 2) * hpq
    simp [h0] at e
  have hder : ∀ j : ℝ, (k : ℝ) ≤ j →
      HasDerivAt Z ((-q / (j : ℂ) ^ 2) / s j * Z j) j ∧
        HasDerivAt V ((-q / (j : ℂ)) / s j * V j) j := by
    intro j hj
    have hjC : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 (hk0.trans_le hj).ne'
    have hc : HasDerivAt c (-q / (j : ℂ) ^ 2) j := by
      have := (((hasDerivAt_id (j : ℂ)).inv hjC).const_mul q).const_add p |>.comp_ofReal
      simp only [id_eq] at this
      refine this.congr_deriv ?_
      ring
    have hsd : HasDerivAt s (c j * (-q / (j : ℂ) ^ 2) / s j) j := by
      have h1 := (hc.pow 2).const_sub 1
      have h2 := (HasStrictDerivAt.cpow_const (hasStrictDerivAt_id (1 - c j ^ 2))
        (hslit j hj) (c := (2⁻¹ : ℂ))).hasDerivAt
      have h3 := ((h2.comp j h1).const_mul σ)
      refine h3.congr_deriv ?_
      have hne : (1 - c j ^ 2) ≠ 0 := slitPlane_ne_zero (hslit j hj)
      have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
      have hsq : ((1 - c j ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 = 1 - c j ^ 2 := hroot _
      have hr : (1 - c j ^ 2) ^ (2⁻¹ : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero
        (by norm_num)).2 hne
      simp only [id_eq, s]
      rw [cpow_sub _ _ hne, cpow_one]
      generalize (1 - c j ^ 2) ^ (2⁻¹ : ℂ) = r at hr hsq ⊢
      generalize c j = u at hne hsq ⊢
      field_simp
      push_cast
      rw [pow_one]
      linear_combination (2 * u * q * r ^ 2) * hσ - (2 * u * q) * hsq
    refine ⟨(hc.add hsd).congr_deriv ?_, ?_⟩
    · have := hs0 j hj
      simp only [Z]
      field_simp
      ring
    · have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 j := by
        simpa using (hasDerivAt_id j).ofReal_comp
      refine ((((h1.mul_const q).const_add p)).sub (h1.mul hsd)).congr_deriv ?_
      have := hs0 j hj
      have e := hs2 j
      simp only [V, c] at e ⊢
      field_simp at e ⊢
      linear_combination (-1 : ℂ) * e - (j : ℂ) ^ 2 * hpq
  set lam : ℝ → ℝ := fun j => Real.log ‖Z j‖
  have hcont : ContinuousOn lam (Set.Icc k l) := fun j hj =>
    (hasDerivAt_log_norm (hder j hj.1).1 (hZ0 j)).continuousAt.continuousWithinAt
  have hlamk : 0 < lam k := by
    refine Real.log_pos ?_
    have : Z k = z₁ := by
      simp only [Z, s, hσk]
      simp only [c, ofReal_natCast, ← a₁]
      ring
    rwa [this]
  have hlam : ∀ j ∈ Set.Icc (k : ℝ) l, 0 < lam j := by
    intro j hj
    by_contra hle
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hj.1
      (hcont.mono (Set.Icc_subset_Icc_right hj.2)) ⟨not_lt.1 hle, hlamk.le⟩
    refine hline x hx.1 ?_
    have h1 : ‖Z x‖ = 1 := by
      have := Real.exp_log (norm_pos_iff.2 (hZ0 x))
      rwa [show Real.log ‖Z x‖ = 0 from hx0, Real.exp_zero, eq_comm] at this
    have hinv : c x - s x = (starRingEnd ℂ) (Z x) := by
      rw [← inv_eq_conj h1]
      exact eq_inv_of_mul_eq_one_right (hZmul x)
    have : 2 * c x = Z x + (starRingEnd ℂ) (Z x) := by rw [← hinv]; simp only [Z]; ring
    have := congrArg Complex.im this
    simpa using this
  set g : ℝ → ℝ := fun j => Real.log ‖V j‖ - j * lam j
  have hg : ∀ j : ℝ, (k : ℝ) ≤ j → HasDerivAt g (-lam j) j := by
    intro j hj
    have hjC : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 (hk0.trans_le hj).ne'
    refine ((hasDerivAt_log_norm (hder j hj).2 (hV0 j hj)).sub
      ((hasDerivAt_id j).mul (hasDerivAt_log_norm (hder j hj).1 (hZ0 j)))).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ (hV0 j hj), mul_div_cancel_right₀ _ (hZ0 j), one_mul, id_eq,
      show -q / (j : ℂ) / s j = (j : ℂ) * (-q / (j : ℂ) ^ 2 / s j) by field_simp, re_ofReal_mul]
    simp only [lam]
    ring
  have hanti : StrictAntiOn g (Set.Icc k l) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun j hj => (hg j hj.1).continuousAt.continuousWithinAt) fun j hj => by
      rw [interior_Icc] at hj
      rw [(hg j hj.1.le).deriv, neg_lt_zero]
      exact hlam j (Set.Ioo_subset_Icc_self hj)
  have hgk : g k = 0 := by
    have hV : V k = W₁ := by
      simp only [V, s, hσk, ofReal_natCast]
      linear_combination -b₁ - (1 / 2 : ℂ) * h₁.sub_inv
    have hZ : Z k = z₁ := by
      simp only [Z, s, hσk]
      simp only [c, ofReal_natCast, ← a₁]
      ring
    simp [g, lam, hV, hZ, h₁.norm_eq, Real.log_pow]
  have hgl : g l = 0 := by
    have hz2 := h₂.ne_zero
    have hl' : ((k : ℝ)) ≤ l := Nat.cast_le.2 hkl.le
    have hcl : c l = (z₂ + z₂⁻¹) / 2 := by simp [c, a₂]
    have : s l ^ 2 = ((z₂ - z₂⁻¹) / 2) ^ 2 := by rw [hs2, hcl]; field_simp; ring
    have hS : s l = (z₂ - z₂⁻¹) / 2 := (eq_or_eq_neg_of_sq_eq_sq _ _ this).resolve_right fun h => by
      have : Z l = z₂⁻¹ := by simp only [Z, h, hcl]; ring
      have hpos := hlam l ⟨hl', le_rfl⟩
      simp only [lam, this, norm_inv, Real.log_inv] at hpos
      linarith [Real.log_pos n₂]
    have hZ : Z l = z₂ := by simp only [Z, hS, hcl]; ring
    have hV : V l = W₂ := by
      simp only [V, hS, ofReal_natCast]
      linear_combination -b₂ - (1 / 2 : ℂ) * h₂.sub_inv
    simp [g, lam, hV, hZ, h₂.norm_eq, Real.log_pow]
  have := hanti (Set.left_mem_Icc.2 (Nat.cast_le.2 hkl.le))
    (Set.right_mem_Icc.2 (Nat.cast_le.2 hkl.le)) (Nat.cast_lt.2 hkl)
  linarith

/-- A value is critical for at most one parameter. -/
theorem IsTwistCritical.eq_of_twistValue_eq {z₁ W₁ z₂ W₂ : ℂ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h₁ : IsTwistCritical k z₁ W₁) (h₂ : IsTwistCritical l z₂ W₂)
    (h : twistValue z₁ W₁ = twistValue z₂ W₂) : k = l := by
  wlog n₁ : 1 < ‖z₁‖ generalizing z₁ W₁
  · refine this h₁.inv (h₁.twistValue_inv.trans h) ?_
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 h₁.ne_zero)]
    exact lt_of_le_of_ne (not_lt.1 n₁) (h₁.norm_ne_one hk)
  wlog n₂ : 1 < ‖z₂‖ generalizing z₂ W₂
  · refine this h₂.inv (h.trans h₂.twistValue_inv.symm) ?_
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 h₂.ne_zero)]
    exact lt_of_le_of_ne (not_lt.1 n₂) (h₂.norm_ne_one hl)
  obtain ⟨a₁, b₁⟩ := h₁.halfTrace_eq hk
  obtain ⟨a₂, b₂⟩ := h₂.halfTrace_eq hl
  rw [← h] at a₂ b₂
  rcases lt_trichotomy k l with hlt | heq | hgt
  · exact (false_of_lt hk hlt h₁ n₁ a₁ b₁ h₂ n₂ a₂ b₂).elim
  · exact heq
  · exact (false_of_lt hl hgt h₂ n₂ a₂ b₂ h₁ n₁ a₁ b₁).elim

end Canon.CharacterVariety

end
