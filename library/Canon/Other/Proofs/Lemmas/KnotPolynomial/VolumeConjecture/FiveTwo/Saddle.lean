import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Potential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The saddle of the potential of `5₂`

With `r` the real root of `r ^ 3 - r + 1` and `w = -r/2 + i √(3 r²/4 - 1)`, a root of
`w ^ 3 - w + 1`, the potential is critical at `t = log w / (π i)`,
`u = 1 + log (1 - w) / (2 π i)`, inside the region where its real part is convex along imaginary
and concave along real directions.

## Main results

* `Canon.FiveTwo.exists_saddle`
-/

noncomputable section

open Complex Set

namespace Canon.FiveTwo

/-- A critical point of the potential near the middle of the region where the real part is convex
along imaginary and concave along real directions. -/
structure IsSaddle (t₀ u₀ : ℂ) : Prop where
  fst : potentialFst t₀ u₀ = 0
  snd : potentialSnd t₀ u₀ = 0
  re_fst : t₀.re ∈ Ioo (1 / 6 : ℝ) (1 / 4)
  re_snd : u₀.re ∈ Ioo (5 / 6 : ℝ) (7 / 8)
  im_fst : t₀.im ∈ Icc (0 : ℝ) (7 / 100)
  im_snd : u₀.im ∈ Icc (0 : ℝ) (7 / 100)

/-- A real root of the cubic near `-1.3247`. -/
theorem exists_cubic_root : ∃ r : ℝ, -133 / 100 < r ∧ r < -132 / 100 ∧ r ^ 3 - r + 1 = 0 := by
  obtain ⟨r, hr, h⟩ := intermediate_value_Ioo (show (-133 / 100 : ℝ) ≤ -132 / 100 by norm_num)
    (f := fun r => r ^ 3 - r + 1) (by fun_prop)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by norm_num, by norm_num⟩)
  exact ⟨r, hr.1, hr.2, h⟩

/-- The argument of a number in the right half plane. -/
theorem arg_eq_arctan_div {w : ℂ} (hw : 0 < w.re) : arg w = Real.arctan (w.im / w.re) := by
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

/-- The arguments at the saddle lie between simple multiples of `π`. -/
theorem arctan_bounds {r b : ℝ} (hr : -133 / 100 < r) (hr' : r < -132 / 100)
    (hb : b ^ 2 = 3 * r ^ 2 / 4 - 1) (hbpos : 0 < b) :
    Real.pi / 6 < Real.arctan (b / (-r / 2)) ∧ Real.arctan (b / (-r / 2)) < Real.pi / 4 ∧
      Real.pi / 4 < Real.arctan (b / (1 + r / 2)) ∧
      Real.arctan (b / (1 + r / 2)) < Real.pi / 3 := by
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3' : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < -r / 2 := by linarith
  have hr1 : 0 < 1 + r / 2 := by linarith
  have a6 : Real.pi / 6 < Real.arctan (b / (-r / 2)) := by
    have : Real.arctan (1 / √3) = Real.pi / 6 := by
      rw [← Real.tan_pi_div_six, Real.arctan_tan (by linarith) (by linarith)]
    rw [← this, Real.arctan_lt_arctan_iff, div_lt_div_iff₀ h3 hr0, one_mul]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, h3', hb]
    nlinarith
  have a4 : Real.arctan (b / (-r / 2)) < Real.pi / 4 := by
    rw [← Real.arctan_one, Real.arctan_lt_arctan_iff, div_lt_one hr0]
    refine lt_of_pow_lt_pow_left₀ 2 hr0.le ?_
    rw [hb]
    nlinarith
  have c4 : Real.pi / 4 < Real.arctan (b / (1 + r / 2)) := by
    rw [← Real.arctan_one, Real.arctan_lt_arctan_iff, one_lt_div hr1]
    refine lt_of_pow_lt_pow_left₀ 2 hbpos.le ?_
    rw [hb]
    nlinarith
  have c3 : Real.arctan (b / (1 + r / 2)) < Real.pi / 3 := by
    have : Real.arctan (√3) = Real.pi / 3 := by
      rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith) (by linarith)]
    rw [← this, Real.arctan_lt_arctan_iff, div_lt_iff₀ hr1]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, h3', hb]
    nlinarith
  exact ⟨a6, a4, c4, c3⟩

/-- The logarithms of the moduli at the saddle are small. -/
theorem log_bounds {r : ℝ} (hr : -133 / 100 < r) (hr' : r < -132 / 100) :
    -(7 / 100 * (2 * Real.pi)) ≤ Real.log (r ^ 2 - 1) ∧ Real.log (r ^ 2 - 1) ≤ 0 ∧
      -(7 / 100 * (4 * Real.pi)) ≤ Real.log (r ^ 2 + r) ∧ Real.log (r ^ 2 + r) ≤ 0 := by
  have e₁ : (74 / 100 : ℝ) ≤ r ^ 2 - 1 := by nlinarith
  have e₁' : r ^ 2 - 1 ≤ 1 := by nlinarith
  have e₂ : (4224 / 10000 : ℝ) ≤ r ^ 2 + r := by nlinarith
  have e₂' : r ^ 2 + r ≤ 1 := by nlinarith
  refine ⟨?_, Real.log_nonpos (by linarith) e₁', ?_, Real.log_nonpos (by linarith) e₂'⟩
  · have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < r ^ 2 - 1 by linarith)
    have h' := inv_anti₀ (by norm_num) e₁
    norm_num at h'
    linarith [Real.pi_gt_three]
  · have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 * (r ^ 2 + r) by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at h
    have h' := inv_anti₀ (show (0 : ℝ) < 2 * (4224 / 10000) by norm_num)
      (mul_le_mul_of_nonneg_left e₂ zero_le_two)
    norm_num1 at h'
    linarith [Real.pi_gt_d4, Real.log_two_lt_d9]

/-- The potential has a saddle with real part in `(1/6, 1/4) × (5/6, 7/8)` and imaginary part in
`[0, 7/100]²`. -/
theorem exists_saddle : ∃ t₀ u₀ : ℂ, IsSaddle t₀ u₀ := by
  obtain ⟨r, hr, hr', hcub⟩ := exists_cubic_root
  have hb0 : 0 < 3 * r ^ 2 / 4 - 1 := by nlinarith
  set b := Real.sqrt (3 * r ^ 2 / 4 - 1) with hbdef
  have hb : b ^ 2 = 3 * r ^ 2 / 4 - 1 := Real.sq_sqrt hb0.le
  have hbpos : 0 < b := Real.sqrt_pos.2 hb0
  set w : ℂ := (-r / 2 : ℝ) + (b : ℂ) * I with hwdef
  set z : ℂ := 1 - w with hzdef
  have hwre : w.re = -r / 2 := by simp [hwdef]
  have hwim : w.im = b := by simp [hwdef]
  have hzre : z.re = 1 + r / 2 := by simp [hzdef, hwre]; ring
  have hzim : z.im = -b := by simp [hzdef, hwim]
  have hw3 : w ^ 3 = w - 1 := by
    apply Complex.ext <;>
      simp [pow_succ, pow_zero, hwre, hwim]
    · linear_combination hcub + (3 * r / 2) * hb
    · linear_combination (-b) * hb
  have hwpos : 0 < w.re := by rw [hwre]; linarith
  have hzpos : 0 < z.re := by rw [hzre]; linarith
  have hw0 : w ≠ 0 := fun h => by simp [h] at hwpos
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzpos
  have hzarg : z.arg ≠ Real.pi := fun h => by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl hzpos)
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  have hpiI : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  set t₀ : ℂ := log w / (Real.pi * I) with ht₀
  set u₀ : ℂ := 1 + log z / (2 * Real.pi * I) with hu₀
  have hpi := Real.pi_pos
  have hetu : exp (2 * Real.pi * I * u₀) = z := by
    rw [hu₀, mul_add, mul_one, exp_add, exp_two_pi_mul_I, one_mul, mul_div_cancel₀ _
      two_pi_I_ne_zero, exp_log hz0]
  have hett : exp (2 * Real.pi * I * (1 - t₀)) = (w * w)⁻¹ := by
    rw [mul_sub, mul_one, exp_sub, exp_two_pi_mul_I, ht₀,
      show 2 * (Real.pi : ℂ) * I * (log w / (Real.pi * I)) = log w + log w by
        field_simp; ring,
      exp_add, exp_log hw0, one_div]
  have h₂ : potentialSnd t₀ u₀ = 0 := by
    rw [potentialSnd, logTerm, hetu, hzdef, sub_sub_cancel, ht₀]
    field_simp
    ring
  have h₁ : potentialFst t₀ u₀ = 0 := by
    have e : 1 - exp (2 * Real.pi * I * (1 - t₀)) = z⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [hett, hzdef]
      field_simp
      linear_combination -hw3
    rw [potentialFst, logTerm, e, log_inv z hzarg, hu₀, add_sub_cancel_left,
      mul_div_cancel₀ _ two_pi_I_ne_zero]
    ring
  have hdiv : ∀ (v : ℂ) (c : ℝ), (v / ((c : ℂ) * I)).re = v.im / c ∧
      (v / ((c : ℂ) * I)).im = -(v.re / c) := fun v c => by
    rw [div_mul_eq_div_div, div_I]
    simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  have ht0re : t₀.re = Real.arctan (b / (-r / 2)) / Real.pi := by
    rw [← hwre, ← hwim, ← arg_eq_arctan_div hwpos, ht₀, (hdiv _ _).1, log_im]
  have h2pi : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; rfl
  have hu0re : u₀.re = 1 - Real.arctan (b / (1 + r / 2)) / (2 * Real.pi) := by
    rw [hu₀, h2pi, add_re, (hdiv _ _).1, log_im, arg_eq_arctan_div hzpos, hzre, hzim, neg_div,
      Real.arctan_neg, one_re]
    ring
  have ht0im : t₀.im = -(Real.log (r ^ 2 - 1) / (2 * Real.pi)) := by
    rw [ht₀, (hdiv _ _).2, log_re, show r ^ 2 - 1 = ‖w‖ ^ 2 by
      rw [Complex.sq_norm, normSq_apply, hwre, hwim, ← sq b, hb]; ring, Real.log_pow]
    field_simp
    ring
  have hu0im : u₀.im = -(Real.log (r ^ 2 + r) / (4 * Real.pi)) := by
    rw [hu₀, h2pi, add_im, (hdiv _ _).2, log_re, show r ^ 2 + r = ‖z‖ ^ 2 by
      rw [Complex.sq_norm, normSq_apply, hzre, hzim, neg_mul_neg, ← sq b, hb]; ring, Real.log_pow]
    simp
    field_simp
    ring
  obtain ⟨a6, a4, c4, c3⟩ := arctan_bounds hr hr' hb hbpos
  obtain ⟨l₁, l₁', l₂, l₂'⟩ := log_bounds hr hr'
  refine ⟨t₀, u₀, h₁, h₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ht0re, lt_div_iff₀ hpi]; linarith
  · rw [ht0re, div_lt_iff₀ hpi]; linarith
  · rw [hu0re, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]; linarith
  · rw [hu0re, sub_lt_comm, lt_div_iff₀ (by positivity)]; linarith
  · rw [ht0im, ← neg_div]
    exact div_nonneg (neg_nonneg.2 l₁') (by positivity)
  · rw [ht0im, neg_le, le_div_iff₀ (by positivity)]
    linarith
  · rw [hu0im, ← neg_div]
    exact div_nonneg (neg_nonneg.2 l₂') (by positivity)
  · rw [hu0im, neg_le, le_div_iff₀ (by positivity)]
    linarith

end Canon.FiveTwo

end
