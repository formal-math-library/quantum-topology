import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Schlafli

/-!
# The value of the action

`action a = i (∑ a θ + V / π)` for every shape.
-/

noncomputable section

open Complex Filter Topology Matrix MeasureTheory

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

theorem gaussVolume_one : gaussVolume (1 : Matrix (Fin 4) (Fin 4) ℝ) = Real.pi ^ 2 / 8 := by
  have he : orthant 4 = Set.univ.pi fun _ => Set.Ici (0 : ℝ) := by
    ext c; simp [orthant, Pi.le_def]
  have hq : ∀ c : Fin 4 → ℝ, quadGauss 1 c = ∏ i, Real.exp (-(1 / 2) * c i ^ 2) := fun c => by
    rw [← Real.exp_sum, quadGauss, one_mulVec, ← Finset.mul_sum]
    simp [dotProduct, sq]
    ring
  rw [gaussVolume, det_one, Real.sqrt_one, orthantMass, he]
  simp only [hq]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun _ x => Real.exp (-(1 / 2) * x ^ 2)), Fin.prod_const,
    integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi]
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring, div_pow,
    show √(2 * Real.pi) ^ 4 = (√(2 * Real.pi) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
  ring

theorem edgeAngle_baseShape (e : Fin 6) :
    edgeAngle (baseShape ∘ edgeMove e) = Real.pi / 2 := by
  have e0 : baseShape ∘ edgeMove e = baseShape := rfl
  have hc : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [e0, edgeAngle]
  simp only [baseShape, hc, oppCofactor]
  simp

/-- The saddle of the right-angled shape has real part `7 / 8`. -/
theorem re_saddlePoint_baseShape_eq : (saddlePoint baseShape).re = 7 / 8 := by
  have h := isShape_baseShape
  obtain ⟨hx1, hx2⟩ := IsShape.re_saddlePoint_baseShape
  set w := saddlePoint baseShape
  have hu : exp (2 * Real.pi * w * I) = (1 - I) / 2 := by
    rw [h.exp_saddlePoint, show baseShape = fun _ => (1 / 4 : ℝ) from rfl,
      saddleUnit_const (by norm_num) le_rfl]
    have hz : exp (2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * I) = I := by
      rw [show 2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * I = Real.pi / 2 * I by push_cast; ring,
        exp_pi_div_two_mul_I]
    rw [hz, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have h4 : I ^ 4 = 1 := I_pow_four
    have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have h5 : I ^ 5 = I := by rw [pow_succ, I_pow_four, one_mul]
    rw [h3, h4, h5]
    norm_num
    ring
  have hre : Real.exp (-(2 * Real.pi * w.im)) * Real.cos (2 * Real.pi * w.re) = 1 / 2 := by
    simpa [exp_re, mul_assoc] using congrArg Complex.re hu
  have him : Real.exp (-(2 * Real.pi * w.im)) * Real.sin (2 * Real.pi * w.re) = -(1 / 2) := by
    simpa [exp_im, mul_assoc, neg_div] using congrArg Complex.im hu
  have hsum : Real.sin (2 * Real.pi * w.re + Real.pi / 4) = 0 := by
    have : Real.exp (-(2 * Real.pi * w.im)) *
        (Real.sin (2 * Real.pi * w.re) + Real.cos (2 * Real.pi * w.re)) = 0 := by
      rw [mul_add, hre, him]; ring
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination (√2 / 2) * (mul_eq_zero.1 this).resolve_left (Real.exp_ne_zero _)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsum
  have h1 : (1 : ℝ) < n ∧ (n : ℝ) < 3 := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h2 : 1 < n ∧ n < 3 := by exact_mod_cast h1
  rw [show n = 2 by omega] at hn
  push_cast at hn
  nlinarith [Real.pi_pos]

theorem sinPotential_ofReal_im {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (sinPotential x).im = 0 := by
  have h := (sinLog_conj (v := (x : ℂ)) (show |(x : ℂ).re| < 1 by rw [ofReal_re, abs_of_pos h0]; exact h1)
    (Or.inl (by simpa using h0))).2
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.1 h.symm

/-- The value at the right-angled shape. -/
theorem action_im_baseShape : (action baseShape).im = 7 * Real.pi / 8 := by
  have h := isShape_baseShape
  have hx := re_saddlePoint_baseShape_eq
  have hy := h.saddlePoint_spec.im_pos
  set w := saddlePoint baseShape with hw
  have hτ : ∀ i, markTau baseShape i = 3 / 4 := fun i => by
    fin_cases i <;> norm_num [markTau, baseShape]
  have hκ : ∀ i, markKappa baseShape i = 1 := fun i => by
    fin_cases i <;> norm_num [markKappa, baseShape]
  have hconj : ((1 : ℝ) : ℂ) - w = (starRingEnd ℂ) (w - ((3 / 4 : ℝ) : ℂ)) := by
    rw [map_sub, conj_ofReal]
    apply Complex.ext <;> simp [hx]
    norm_num
  have hs : w - ((3 / 4 : ℝ) : ℂ) ∈ unitStrip ∧ w - ((3 / 4 : ℝ) : ℂ) ∈ slitPlane :=
    ⟨show |(w - ((3 / 4 : ℝ) : ℂ)).re| < 1 by simp [hx]; norm_num [abs_lt],
      Or.inr (by simpa using hy.ne')⟩
  have hP := (sinLog_conj hs.1 hs.2).2
  simp only [action, triangleRate, ← hw, hτ, hκ, hconj, hP, Fin.sum_univ_four, Fin.sum_univ_three,
    sub_im, add_im, conj_im, div_ofNat_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, hx,
    sinPotential_ofReal_im (show (0 : ℝ) < 1 - 3 / 4 by norm_num) (by norm_num),
    sinPotential_ofReal_im (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)]
  ring

/-- **The critical value.** -/
theorem IsShape.action_eq (h : IsShape a) :
    action a = ((∑ e, a e * edgeAngle (a ∘ edgeMove e) + gaussVolume (shapeGram a) / Real.pi : ℝ) : ℂ) *
      I := by
  set F := fun s => gaussVolume (shapeGram (shapePath a s)) / Real.pi +
    ∑ e, shapePath a s e * edgeAngle (shapePath a s ∘ edgeMove e) - (action (shapePath a s)).im
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 s := fun s hs =>
    ((h.hasDerivAt_gaussVolume_shapePath hs).sub (imCLM.hasFDerivAt.comp_hasDerivAt s
      ((h.shapePath_mem hs).hasDerivAt_action (hasDerivAt_shapePath h hs)))).congr_deriv (by simp)
  have hc := constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have h1 : shapeGram baseShape = 1 := by
    have := shapeGram_shapePath a (s := 0) ⟨le_rfl, zero_le_one⟩
    rw [shapePath_zero] at this
    simpa using this
  simp only [F, shapePath_zero, h.shapePath_one, h1, gaussVolume_one, edgeAngle_baseShape,
    action_im_baseShape, Fin.sum_univ_six, baseShape] at hc
  apply Complex.ext
  · simp [h.action_re]
  · simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, Fin.sum_univ_six]
    field_simp at hc ⊢
    linarith

end QuantumGroup.SixJAsymptotic
