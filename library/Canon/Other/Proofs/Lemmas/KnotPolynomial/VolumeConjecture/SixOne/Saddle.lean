import Canon.Other.Proofs.Lemmas.Analysis.PolynomialRootNear
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Saddle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Potential
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.LobachevskyBounds

/-!
# The saddle of the potential of `6₁`

With `r` the root near `0.895 - 1.552 i` of `P² + (1 - X) P - X²`, `P = X² - (1 - X)³`, and
`z = P(r) / r`, the potential is critical at `x = 1 + log r / (2π i)`,
`y = 1/2 + log (-z) / (2π i)`.

## Main results

* `Canon.SixOne.exists_saddle`
-/

noncomputable section

open Complex Set Polynomial

namespace Canon.SixOne

/-- A critical point of the potential with real part near `(5/6, 0.536)`. -/
structure IsSaddle (x₀ y₀ : ℂ) : Prop where
  fst : potentialFst x₀ y₀ = 0
  snd : potentialSnd x₀ y₀ = 0
  re_fst : x₀.re ∈ Icc (104 / 125 : ℝ) (417 / 500)
  re_snd : y₀.re ∈ Icc (1 / 2 : ℝ) (5372 / 10000)
  im_fst : x₀.im ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000)
  im_snd : y₀.im ∈ Icc (576 / 10000 : ℝ) (577 / 10000)

/-- The cubic whose quotient by `X` is `exp (2π i y)` at the saddle. -/
def saddleCubic : ℂ[X] := X ^ 2 - (1 - X) ^ 3

/-- The polynomial satisfied by `exp (2π i x)` at the saddle. -/
def saddlePoly : ℂ[X] := saddleCubic ^ 2 + (1 - X) * saddleCubic - X ^ 2

/-- Arctangent is `1`-Lipschitz. -/
theorem abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
    (f' := fun t => 1 / (1 + t ^ 2)) (s := univ) (C := 1) (x := b) (y := a)
    (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg t]) convex_univ (mem_univ b) (mem_univ a)
  simpa using h

/-- A logarithm of `1` with imaginary part below `2π` in absolute value is `0`. -/
theorem eq_zero_of_exp_eq_one {S : ℂ} (h : exp S = 1) (h₁ : -(2 * Real.pi) < S.im)
    (h₂ : S.im < 2 * Real.pi) : S = 0 := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  rw [hk] at h₁ h₂
  simp at h₁ h₂
  have e1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have e2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  have : k = 0 := by
    have a : k < 1 := by exact_mod_cast e1
    have b : -1 < k := by exact_mod_cast e2
    omega
  simp [hk, this]

/-- The root of the saddle polynomial near `0.895 - 1.552 i`. -/
theorem exists_saddle_root : ∃ r : ℂ, saddlePoly.IsRoot r ∧
    r.re ∈ Icc (8951231 / 10000000 : ℝ) (8951236 / 10000000) ∧
    r.im ∈ Icc (-15524921 / 10000000 : ℝ) (-15524915 / 10000000) := by
  set c : ℂ := ⟨89512338 / 100000000, -155249182 / 100000000⟩
  have hdeg : saddlePoly.natDegree ≤ 6 := by
    rw [saddlePoly, saddleCubic]
    compute_degree
  have hv : ‖saddlePoly.eval c‖ ^ 2 ≤ (1 / 10000000) ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp [saddlePoly, saddleCubic, c, normSq_apply, pow_succ, mul_re, mul_im]
    norm_num
  have hd : (19 : ℝ) ^ 2 ≤ ‖saddlePoly.derivative.eval c‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp [saddlePoly, saddleCubic, c, normSq_apply, pow_succ, mul_re, mul_im]
    norm_num
  have hv' : ‖saddlePoly.eval c‖ ≤ 1 / 10000000 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hv
  have hd' : 19 ≤ ‖saddlePoly.derivative.eval c‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hd
  obtain ⟨r, hr, hdist⟩ := exists_root_norm_sub_le hdeg
    (z := c) (fun h => by rw [h, norm_zero] at hd'; linarith)
  have hdist' : ‖c - r‖ ≤ 1 / 25000000 := by
    refine hdist.trans ?_
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have h1 := abs_le.1 ((abs_re_le_norm _).trans hdist')
  have h2 := abs_le.1 ((abs_im_le_norm _).trans hdist')
  simp only [sub_re, sub_im, c] at h1 h2
  exact ⟨r, hr, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The values of `exp (2π i x)` and `exp (2π i y)` at the saddle. -/
theorem exists_saddle_exps : ∃ r z : ℂ, z * r = r ^ 2 - (1 - r) ^ 3 ∧
    z * (1 - r) = r * (1 - z ^ 2) ∧
    r.re ∈ Icc (8951231 / 10000000 : ℝ) (8951236 / 10000000) ∧
    r.im ∈ Icc (-15524921 / 10000000 : ℝ) (-15524915 / 10000000) ∧
    z.re ∈ Icc (-677963 / 1000000 : ℝ) (-677953 / 1000000) ∧
    z.im ∈ Icc (-157785 / 1000000 : ℝ) (-157775 / 1000000) := by
  obtain ⟨r, hroot, ⟨hr1, hr2⟩, hr3, hr4⟩ := exists_saddle_root
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr1; norm_num at hr1
  obtain ⟨z, hz⟩ : ∃ z, z = r ^ 2 - 2 * r + 3 - r⁻¹ := ⟨_, rfl⟩
  have hzr : z * r = r ^ 2 - (1 - r) ^ 3 := by
    rw [hz]
    field_simp
    ring
  have heq : z * (1 - r) = r * (1 - z ^ 2) := by
    have h : (z * r) ^ 2 + (1 - r) * (z * r) - r ^ 2 = 0 := by
      rw [hzr]
      simpa [saddlePoly, saddleCubic] using hroot
    refine mul_left_cancel₀ hr0 ?_
    linear_combination h
  have hn1 : (32114751 / 10000000 : ℝ) ≤ normSq r := by
    rw [normSq_apply]; nlinarith
  have hn2 : normSq r ≤ 32114781 / 10000000 := by
    rw [normSq_apply]; nlinarith
  obtain ⟨hzre, hzim⟩ : z.re ∈ Icc (-677963 / 1000000 : ℝ) (-677953 / 1000000) ∧
      z.im ∈ Icc (-157785 / 1000000 : ℝ) (-157775 / 1000000) := by
    have e1 : z.re = r.re ^ 2 - r.im ^ 2 - 2 * r.re + 3 - r.re / normSq r := by
      simp [hz, pow_two, inv_re]
    have e2 : z.im = 2 * r.re * r.im - 2 * r.im + r.im / normSq r := by
      simp [hz, pow_two, inv_im]
      ring
    have a1 : r.re / normSq r ≤ 27873 / 100000 := by rw [div_le_iff₀ (by linarith)]; linarith
    have a2 : 278725 / 1000000 ≤ r.re / normSq r := by rw [le_div_iff₀ (by linarith)]; linarith
    have a3 : r.im / normSq r ≤ -483418 / 1000000 := by rw [div_le_iff₀ (by linarith)]; linarith
    have a4 : -483422 / 1000000 ≤ r.im / normSq r := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [e1, e2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  exact ⟨r, z, hzr, heq, ⟨hr1, hr2⟩, ⟨hr3, hr4⟩, hzre, hzim⟩

/-- A logarithm of a norm is half the logarithm of the squared norm. -/
theorem log_norm (w : ℂ) : Real.log ‖w‖ = Real.log (normSq w) / 2 := by
  rw [norm_def, Real.log_sqrt (normSq_nonneg w)]

/-- The position of `x = 1 + log r / (2π i)`. -/
theorem saddle_fst_mem {r : ℂ} (hr1 : 8951231 / 10000000 ≤ r.re) (hr2 : r.re ≤ 8951236 / 10000000)
    (hr3 : -15524921 / 10000000 ≤ r.im) (hr4 : r.im ≤ -15524915 / 10000000) :
    (1 + log r / (2 * (Real.pi : ℂ) * I)).re ∈ Icc (104 / 125 : ℝ) (417 / 500) ∧
      (1 + log r / (2 * (Real.pi : ℂ) * I)).im ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000) := by
  have hn1 : (32114751 / 10000000 : ℝ) ≤ normSq r := by rw [normSq_apply]; nlinarith
  have hn2 : normSq r ≤ 32114781 / 10000000 := by rw [normSq_apply]; nlinarith
  have hp := Real.pi_pos
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hlip := abs_arctan_sub_le (r.im / r.re) (-Real.sqrt 3)
  rw [Real.arctan_neg, Real.arctan_sqrt_three, ← FiveTwo.arg_eq_arctan_div (by
      linarith : 0 < r.re)] at hlip
  have hq1 : |r.im / r.re - -Real.sqrt 3| ≤ 3 / 1000 := by
    have hs1 : (17320 / 10000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hs2 : Real.sqrt 3 ≤ 17321 / 10000 := Real.sqrt_le_iff.2 (by norm_num)
    have a1 : -17349 / 10000 ≤ r.im / r.re := by rw [le_div_iff₀ (by linarith)]; linarith
    have a2 : r.im / r.re ≤ -17340 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨l1, l2⟩ := abs_le.1 (hlip.trans hq1)
  have g1 : (1166716 / 1000000 : ℝ) ≤ Real.log (normSq r) := by
    have := le_log_of_expSum (c := normSq r / 2) (r := 473570 / 1000000) (by norm_num [abs_le])
      (by norm_num [expSum]; linarith)
    rw [Real.log_div (by linarith) two_ne_zero] at this
    linarith [Real.log_two_gt_d9]
  have g2 : Real.log (normSq r) ≤ 1166748 / 1000000 := by
    have := log_le_of_expSum (c := normSq r / 2) (r := 473600 / 1000000)
      (by linarith) (by norm_num [abs_le]) (by norm_num [expSum]; linarith)
    rw [Real.log_div (by linarith) two_ne_zero] at this
    linarith [Real.log_two_lt_d9]
  have e1 : (1 + log r / (2 * (Real.pi : ℂ) * I)).re = 1 + arg r / (2 * Real.pi) := by
    simp [div_re, log_im]
    field_simp
  have e2 : (1 + log r / (2 * (Real.pi : ℂ) * I)).im = -Real.log (normSq r) / (4 * Real.pi) := by
    simp [div_im, log_re, log_norm]
    field_simp
    ring
  rw [e1, e2]
  have b1 : -(168 / 1000) ≤ arg r / (2 * Real.pi) := by rw [le_div_iff₀ (by linarith)]; linarith
  have b2 : arg r / (2 * Real.pi) ≤ -(166 / 1000) := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- The position of `y = 1/2 + log (-z) / (2π i)`. -/
theorem saddle_snd_mem {z : ℂ} (hzre1 : -677963 / 1000000 ≤ z.re) (hzre2 : z.re ≤ -677953 / 1000000)
    (hzim1 : -157785 / 1000000 ≤ z.im) (hzim2 : z.im ≤ -157775 / 1000000) :
    (1 / 2 + log (-z) / (2 * (Real.pi : ℂ) * I)).re ∈ Icc (1 / 2 : ℝ) (5372 / 10000) ∧
      (1 / 2 + log (-z) / (2 * (Real.pi : ℂ) * I)).im ∈ Icc (576 / 10000 : ℝ) (577 / 10000) := by
  have hm1 : (48450 / 100000 : ℝ) ≤ normSq z := by rw [normSq_apply]; nlinarith
  have hm2 : normSq z ≤ 48454 / 100000 := by rw [normSq_apply]; nlinarith
  have hp := Real.pi_pos
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hlipz := abs_arctan_sub_le ((-z).im / (-z).re) 0
  rw [Real.arctan_zero, sub_zero, sub_zero, ← FiveTwo.arg_eq_arctan_div (by
      simp; linarith : 0 < (-z).re)]
    at hlipz
  have hq2 : |(-z).im / (-z).re| ≤ 23275 / 100000 := by
    simp only [neg_re, neg_im]
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨l3, l4⟩ := abs_le.1 (hlipz.trans hq2)
  have cz : 0 ≤ arg (-z) := arg_nonneg_iff.2 (by simp; linarith)
  have g3 : (-7247 / 10000 : ℝ) ≤ Real.log (normSq z) :=
    le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum]; linarith)
  have g4 : Real.log (normSq z) ≤ -7244 / 10000 :=
    log_le_of_expSum (by linarith) (by norm_num [abs_le]) (by norm_num [expSum]; linarith)
  have e3 : (1 / 2 + log (-z) / (2 * (Real.pi : ℂ) * I)).re = 1 / 2 + arg (-z) / (2 * Real.pi) := by
    simp [div_re, log_im]
    field_simp
  have e4 : (1 / 2 + log (-z) / (2 * (Real.pi : ℂ) * I)).im =
      -Real.log (normSq z) / (4 * Real.pi) := by
    simp [div_im, log_re, log_norm]
    field_simp
    ring
  rw [e3, e4]
  have b1 : 0 ≤ arg (-z) / (2 * Real.pi) := div_nonneg cz (by linarith)
  have b2 : arg (-z) / (2 * Real.pi) ≤ 372 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- The potential has a saddle. -/
theorem exists_saddle : ∃ x₀ y₀ : ℂ, IsSaddle x₀ y₀ := by
  obtain ⟨r, z, hzr, heq, ⟨hr1, hr2⟩, ⟨hr3, hr4⟩, ⟨hzre1, hzre2⟩, hzim1, hzim2⟩ :=
    exists_saddle_exps
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr1; norm_num at hr1
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzre2; norm_num at hzre2
  have hn1 : (32114751 / 10000000 : ℝ) ≤ normSq r := by rw [normSq_apply]; nlinarith
  have hm1 : (48450 / 100000 : ℝ) ≤ normSq z := by rw [normSq_apply]; nlinarith
  -- the quotient `r / z`
  have hq : (r / z).re < 0 ∧ 0 < (r / z).im := by
    have a : r.re * z.re + r.im * z.im < 0 := by nlinarith
    have b : 0 < r.im * z.re - r.re * z.im := by nlinarith
    constructor
    · rw [div_re, ← add_div]; exact div_neg_of_neg_of_pos a (by linarith)
    · rw [div_im, ← sub_div]; exact div_pos b (by linarith)
  have hpos : 0 < (1 - r).re ∧ 0 < (1 - r⁻¹).re ∧ 0 < (1 - z).re ∧ 0 < (1 - r / z).re := by
    have a1 : r.re / normSq r < 1 := by rw [div_lt_one (by linarith)]; linarith
    simp only [sub_re, one_re, inv_re]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hq.1]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hpos
  have b1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hp1))
  have b2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hp2))
  have b3 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hp3))
  have b4 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hp4))
  have br := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < r.re by linarith)))
  have bz := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2
    (Or.inl (show 0 < (-z).re by simp; linarith)))
  have c1 : 0 ≤ arg (1 - r) := arg_nonneg_iff.2 (by simp; linarith)
  have c2 : arg (1 - r⁻¹) < 0 := arg_neg_iff.2 (by
    simp only [sub_im, one_im, inv_im]
    have : 0 < -r.im / normSq r := div_pos (by linarith) (by linarith)
    linarith)
  have c4 : arg (1 - r / z) < 0 := arg_neg_iff.2 (by simp only [sub_im, one_im]; linarith [hq.2])
  have cz : 0 ≤ arg (-z) := arg_nonneg_iff.2 (by simp; linarith)
  -- the two points
  set c := 2 * (Real.pi : ℂ) * I with hc
  have hc0 : c ≠ 0 := Complex.two_pi_I_ne_zero
  set x₀ : ℂ := 1 + log r / c with hx₀
  set y₀ : ℂ := 1 / 2 + log (-z) / c with hy₀
  have ex : exp (c * x₀) = r := by
    rw [hx₀, mul_add, mul_one, mul_div_cancel₀ _ hc0, exp_add, exp_log hr0, hc, exp_two_pi_mul_I,
      one_mul]
  have ey : exp (c * y₀) = z := by
    rw [hy₀, mul_add, mul_div_cancel₀ _ hc0, exp_add, exp_log (neg_ne_zero.2 hz0),
      show c * (1 / 2) = Real.pi * I by rw [hc]; ring, exp_pi_mul_I]
    ring
  have ex1 : exp (c * (1 - x₀)) = r⁻¹ := by
    rw [mul_sub, mul_one, exp_sub, ex, hc, exp_two_pi_mul_I, one_div]
  have exy : exp (c * (x₀ - y₀)) = r / z := by rw [mul_sub, exp_sub, ex, ey]
  have hne : ∀ {w : ℂ}, 0 < w.re → w ≠ 0 := fun h e => by simp [e] at h
  have hfst : potentialFst x₀ y₀ = 0 := by
    have e : potentialFst x₀ y₀ = 2 * log (1 - r) + log (1 - r⁻¹) - log (1 - r / z) -
        (Real.pi * I + log (-z)) := by
      simp only [potentialFst, FiveTwo.logTerm, ← hc, ex, ex1, exy]
      rw [show 2 * (Real.pi : ℂ) * I * y₀ = c * y₀ by rw [hc], hy₀, mul_add,
        mul_div_cancel₀ _ hc0, hc]
      ring
    rw [e]
    refine eq_zero_of_exp_eq_one ?_ ?_ ?_
    · rw [exp_sub, exp_sub, exp_add, exp_add, two_mul, exp_add, exp_log (hne hp1),
        exp_log (hne hp2), exp_log (hne hp4), exp_pi_mul_I, exp_log (neg_ne_zero.2 hz0), div_div,
        div_eq_one_iff_eq (by simp [hne hp4, hz0])]
      field_simp
      linear_combination -hzr
    · simp only [add_im, sub_im, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im,
        log_im]
      linarith [b1.1, b2.1, b4.2, bz.2]
    · simp only [add_im, sub_im, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im,
        log_im]
      linarith [b1.2, b4.1, Real.pi_pos]
  have hsnd : potentialSnd x₀ y₀ = 0 := by
    have e : potentialSnd x₀ y₀ = -log (1 - z) + log (1 - r / z) - log r := by
      simp only [potentialSnd, FiveTwo.logTerm, ← hc, ey, exy]
      rw [show 2 * (Real.pi : ℂ) * I * (x₀ - 1) = c * (x₀ - 1) by rw [hc], hx₀, add_sub_cancel_left,
        mul_div_cancel₀ _ hc0]
    rw [e]
    refine eq_zero_of_exp_eq_one ?_ ?_ ?_
    · rw [exp_sub, exp_add, exp_neg, exp_log (hne hp3), exp_log (hne hp4), exp_log hr0]
      have := hne hp3
      field_simp
      linear_combination heq
    · simp only [add_im, sub_im, neg_im, log_im]
      linarith [b3.2, b4.1, br.2]
    · simp only [add_im, sub_im, neg_im, log_im]
      linarith [b3.1, b4.2, br.1]
  obtain ⟨h1, h2⟩ := saddle_fst_mem hr1 hr2 hr3 hr4
  obtain ⟨h3, h4⟩ := saddle_snd_mem hzre1 hzre2 hzim1 hzim2
  exact ⟨x₀, y₀, hfst, hsnd, h1, h3, h2, h4⟩

end Canon.SixOne

end
