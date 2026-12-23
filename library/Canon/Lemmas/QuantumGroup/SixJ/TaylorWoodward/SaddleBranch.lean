import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.EdgeAngle
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The branches at the saddle

`edgeLog` is `i θ` and the amplitude at the saddle is `2 (det G)^{-1/4} exp (i π / 4)`.
-/

noncomputable section

open Complex Filter Topology

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- Minus the second derivative of the phase at the saddle. -/
def saddleCurvature (a : Fin 6 → ℝ) : ℂ :=
  ∑ i, Real.pi * cot (Real.pi * (saddlePoint a - markTau a i)) +
    ∑ i, Real.pi * cot (Real.pi * ((markKappa a i : ℂ) - saddlePoint a))

/-- The sum of the four upper logarithms at the saddle. -/
def kappaLog (a : Fin 6 → ℝ) : ℂ := ∑ i, sinLog ((markKappa a i : ℂ) - saddlePoint a)

/-- An integer-valued continuous function which vanishes at the right-angled shape vanishes. -/
theorem eq_zero_of_int_valued {f : (Fin 6 → ℝ) → ℝ}
    (hc : ∀ b, IsShape b → ContinuousAt f b) (hi : ∀ b, IsShape b → ∃ n : ℤ, f b = n)
    (h0 : f baseShape = 0) (ha : IsShape a) : f a = 0 := by
  obtain ⟨n, hn⟩ := hi a ha
  have hcon : ContinuousOn f {b | IsShape b} := fun b hb => (hc b hb).continuousWithinAt
  have hhalf : ∀ x : ℝ, (x = 1 / 2 ∨ x = -(1 / 2)) → x ∉ f '' {b | IsShape b} := by
    rintro x hx ⟨b, hb, rfl⟩
    obtain ⟨m, hm⟩ := hi b hb
    rw [hm] at hx
    have h2 : (2 * m : ℤ) = 1 ∨ (2 * m : ℤ) = -1 := by
      refine hx.imp (fun h => ?_) fun h => ?_ <;>
        (have : (2 * (m : ℝ)) = _ := congrArg (2 * ·) h; norm_num at this; exact_mod_cast this)
    omega
  rcases lt_trichotomy n 0 with h | h | h
  · exact absurd (isPreconnected_setOf_isShape.intermediate_value ha isShape_baseShape hcon
      (show (-(1 / 2) : ℝ) ∈ Set.Icc (f a) (f baseShape) from
        ⟨by rw [hn]; linarith [(show (n : ℝ) ≤ -1 by exact_mod_cast (by omega : n ≤ -1))],
          by rw [h0]; norm_num⟩)) (hhalf _ (Or.inr rfl))
  · simp [hn, h]
  · exact absurd (isPreconnected_setOf_isShape.intermediate_value isShape_baseShape ha hcon
      (show (1 / 2 : ℝ) ∈ Set.Icc (f baseShape) (f a) from
        ⟨by rw [h0]; norm_num,
          by rw [hn]; linarith [(show (1 : ℝ) ≤ n by exact_mod_cast h)]⟩)) (hhalf _ (Or.inl rfl))

namespace IsShape

theorem continuousAt_sinLog_sub_tau (h : IsShape a) (i : Fin 4) :
    ContinuousAt (fun b => sinLog (saddlePoint b - markTau b i)) a := by
  have hm := (MarkConfig.offsets_mem h.saddlePoint_mem_domain h.saddlePoint_spec.im_pos i).1
  refine (differentiableAt_sinLog hm.1 hm.2).continuousAt.comp
    (f := fun b => saddlePoint b - markTau b i) (x := a) ?_
  have := h.continuousAt_saddlePoint
  fin_cases i <;> simp only [markTau] <;> fun_prop

theorem continuousAt_sinLog_kappa_sub (h : IsShape a) (i : Fin 4) :
    ContinuousAt (fun b => sinLog ((markKappa b i : ℂ) - saddlePoint b)) a := by
  have hm := (MarkConfig.offsets_mem h.saddlePoint_mem_domain h.saddlePoint_spec.im_pos i).2
  refine (differentiableAt_sinLog hm.1 hm.2).continuousAt.comp
    (f := fun b => (markKappa b i : ℂ) - saddlePoint b) (x := a) ?_
  have := h.continuousAt_saddlePoint
  fin_cases i <;> simp only [markKappa] <;> fun_prop

theorem continuousAt_edgeWeight (h : IsShape a) : ContinuousAt edgeWeight a := by
  obtain ⟨⟨k1, k2, k3, k4⟩, k5, k6, k7, k8⟩ := h.sin_margins_pos
  unfold edgeWeight
  fun_prop (disch := positivity)

theorem continuousAt_edgeAngle (h : IsShape a) : ContinuousAt edgeAngle a := by
  have hP := Real.sqrt_pos.2 (mul_pos h.oppFace_pos h.faceGram_pos)
  unfold edgeAngle oppFace faceGram oppCofactor
  unfold oppFace faceGram at hP
  fun_prop (disch := exact hP.ne')

/-- At the right-angled shape the saddle lies strictly between `3/4` and `1`. -/
theorem re_saddlePoint_baseShape :
    3 / 4 < (saddlePoint baseShape).re ∧ (saddlePoint baseShape).re < 1 := by
  obtain ⟨i, hi⟩ := isShape_baseShape.saddlePoint_spec.left
  obtain ⟨j, hj⟩ := isShape_baseShape.saddlePoint_spec.right
  have h1 : markTau baseShape i = 3 / 4 := by fin_cases i <;> norm_num [markTau, baseShape]
  have h2 : markKappa baseShape j = 1 := by fin_cases j <;> norm_num [markKappa, baseShape]
  exact ⟨h1 ▸ hi, h2 ▸ hj⟩

/-- The imaginary parts of the logarithms at the right-angled shape. -/
theorem sinLog_im_baseShape (i : Fin 4) :
    (0 < (sinLog (saddlePoint baseShape - markTau baseShape i)).im ∧
      (sinLog (saddlePoint baseShape - markTau baseShape i)).im < Real.pi / 2) ∧
    (-(Real.pi / 2) < (sinLog ((markKappa baseShape i : ℂ) - saddlePoint baseShape)).im ∧
      (sinLog ((markKappa baseShape i : ℂ) - saddlePoint baseShape)).im < 0) := by
  obtain ⟨hx1, hx2⟩ := re_saddlePoint_baseShape
  have hy := isShape_baseShape.saddlePoint_spec.im_pos
  set x := (saddlePoint baseShape).re
  set y := (saddlePoint baseShape).im
  have hb : ∀ d, 0 < d → d < 1 / 2 → 0 < offsetAngle d y ∧ offsetAngle d y < Real.pi / 2 := by
    intro d hd hd'
    rw [offsetAngle_of_nonneg hd.le (by linarith) hy]
    refine ⟨?_, ?_⟩
    · rw [← sineAngle_half (b := y)]
      exact sineAngle_strictAntiOn hy ⟨hd.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hd'
    · rw [← sineAngle_zero hy]
      exact sineAngle_strictAntiOn hy ⟨le_rfl, zero_lt_one⟩ ⟨hd.le, by linarith⟩ hd
  have h1 : markTau baseShape i = 3 / 4 := by fin_cases i <;> norm_num [markTau, baseShape]
  have h2 : markKappa baseShape i = 1 := by fin_cases i <;> norm_num [markKappa, baseShape]
  refine ⟨?_, ?_⟩
  · rw [h1, show saddlePoint baseShape - ((3 / 4 : ℝ) : ℂ) = ((x - 3 / 4 : ℝ) : ℂ) + y * I by
      apply Complex.ext <;> simp [x, y]]
    exact hb _ (by linarith) (by linarith)
  · obtain ⟨k1, k2⟩ := ofReal_add_mul_I_mem (a := 1 - x) (b := y) (by rw [abs_lt]; constructor <;>
      linarith) hy
    rw [h2, show ((1 : ℝ) : ℂ) - saddlePoint baseShape =
      (starRingEnd ℂ) (((1 - x : ℝ) : ℂ) + y * I) by
        apply Complex.ext <;> simp [x, y], (sinLog_conj k1 k2).1, conj_im]
    obtain ⟨p1, p2⟩ := hb (1 - x) (by linarith) (by linarith)
    unfold offsetAngle at p1 p2
    exact ⟨by linarith, by linarith⟩

/-- **The logarithmic derivative at an edge is `i` times the exterior angle.** -/
theorem edgeLog_eq (h : IsShape a) : edgeLog a = edgeAngle a * I := by
  have key : ∀ b, IsShape b → ∃ n : ℤ, edgeLog b = edgeAngle b * I + n * (2 * Real.pi * I) :=
    fun b hb => exp_eq_exp_iff_exists_int.1 hb.exp_edgeLog
  obtain ⟨n, hn⟩ := key a h
  have hre : (edgeLog a).re = 0 := by simp [hn]
  suffices him : ((edgeLog a).im - edgeAngle a) / (2 * Real.pi) = 0 by
    have : (edgeLog a).im = edgeAngle a := by
      rcases div_eq_zero_iff.1 him with h' | h'
      · linarith
      · exact absurd h' Real.two_pi_pos.ne'
    exact Complex.ext (by simp [hre]) (by simp [this])
  refine eq_zero_of_int_valued (f := fun b => ((edgeLog b).im - edgeAngle b) / (2 * Real.pi))
    (fun b hb => ?_) (fun b hb => ?_) ?_ h
  · have h1 : ContinuousAt edgeLog b :=
      ((((hb.continuousAt_sinLog_sub_tau 0).add (hb.continuousAt_sinLog_sub_tau 1)).sub
        (hb.continuousAt_sinLog_kappa_sub 0)).sub (hb.continuousAt_sinLog_kappa_sub 1)).add
        (continuous_ofReal.continuousAt.comp (hb.continuousAt_edgeWeight.div_const 2))
    exact ((continuous_im.continuousAt.comp h1).sub hb.continuousAt_edgeAngle).div_const _
  · obtain ⟨m, hm⟩ := key b hb
    exact ⟨m, by rw [hm]; simp⟩
  · obtain ⟨m, hm⟩ := key _ isShape_baseShape
    obtain ⟨⟨p0, q0⟩, ⟨r0, s0⟩⟩ := sinLog_im_baseShape 0
    obtain ⟨⟨p1, q1⟩, ⟨r1, s1⟩⟩ := sinLog_im_baseShape 1
    have hA : 0 ≤ edgeAngle baseShape ∧ edgeAngle baseShape ≤ Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have e := congrArg Complex.im hm
    have him : (edgeLog baseShape).im = (sinLog (saddlePoint baseShape - markTau baseShape 0)).im +
        (sinLog (saddlePoint baseShape - markTau baseShape 1)).im -
        (sinLog ((markKappa baseShape 0 : ℂ) - saddlePoint baseShape)).im -
        (sinLog ((markKappa baseShape 1 : ℂ) - saddlePoint baseShape)).im := by
      simp [edgeLog]
    simp at e
    have h1 : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have h2 : -1 < m ∧ m < 1 := by exact_mod_cast h1
    rw [show m = 0 by omega] at e
    simp [e]

/-- The product of the upper sines and the curvature. -/
theorem exp_kappaLog_mul_curvature (h : IsShape a) :
    exp (kappaLog a) * saddleCurvature a = -(Real.pi * Real.sqrt (shapeGram a).det / 2) * I := by
  have hmem := h.saddlePoint_mem_domain
  have hi := h.saddlePoint_spec.im_pos
  have h0 := h.saddlePoint_spec.sineSum_eq_zero h
  obtain ⟨-, hR⟩ := h.root_eq hi h0
  set w := saddlePoint a with hw
  set σ := ∏ i, shapeUnit a i with hσdef
  have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => shapeUnit_ne_zero a i
  set Z := shapeUnit a
  have hq : markQuad Z (exp (2 * Real.pi * w * I) / σ) = 0 := by
    have := sineSum_eq a w
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left
      (div_ne_zero (mul_ne_zero hσ (inv_ne_zero (exp_ne_zero _))) (by norm_num))
  have he : HasDerivAt (fun z => exp (2 * Real.pi * z * I))
      (exp (2 * Real.pi * w * I) * (2 * Real.pi * I)) w := by
    simpa using (((hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ))).mul_const I).cexp
  have hquad : HasDerivAt (fun z => markQuad Z (exp (2 * Real.pi * z * I) / σ))
      ((2 * markSum Z * (exp (2 * Real.pi * w * I) / σ) - markPairs Z) *
        (exp (2 * Real.pi * w * I) * (2 * Real.pi * I) / σ)) w := by
    unfold markQuad
    refine (((((he.div_const σ).pow 2).const_mul (markSum Z)).sub
      ((he.div_const σ).const_mul (markPairs Z))).add_const _).congr_deriv ?_
    simp
    ring
  have way1 : HasDerivAt (sineSum a) (Real.pi * Real.sqrt (shapeGram a).det / 2 * I) w := by
    refine (((((he.inv (exp_ne_zero _)).const_mul σ).div_const 16).mul hquad).congr_deriv ?_
      ).congr_of_eventuallyEq (Eventually.of_forall fun z => sineSum_eq a z)
    simp only [Pi.inv_apply]
    rw [hq, ← hR]
    field_simp
    ring
  have hoff : ∀ i, (w - markTau a i ∈ unitStrip ∧ w - markTau a i ∈ slitPlane) ∧
      ((markKappa a i : ℂ) - w ∈ unitStrip ∧ (markKappa a i : ℂ) - w ∈ slitPlane) :=
    MarkConfig.offsets_mem hmem hi
  have hτ' : HasDerivAt (fun z => ∑ i, sinLog (z - markTau a i))
      (∑ i, Real.pi * cot (Real.pi * (w - markTau a i))) w :=
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hasDerivAt_sinLog (hoff i).1.1 (hoff i).1.2).comp_sub_const w (markTau a i : ℂ)
  have hκ' : HasDerivAt (fun z => ∑ i, sinLog ((markKappa a i : ℂ) - z))
      (-∑ i, Real.pi * cot (Real.pi * ((markKappa a i : ℂ) - w))) w :=
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hasDerivAt_sinLog (hoff i).2.1 (hoff i).2.2).comp w
        ((hasDerivAt_id w).const_sub (markKappa a i : ℂ))).congr_deriv (by simp)
  have hτ := hτ'.cexp
  have hκ := hκ'.cexp
  have hexp : ∀ᶠ z in 𝓝 w, sineSum a z = exp (∑ i, sinLog ((markKappa a i : ℂ) - z)) +
      exp (∑ i, sinLog (z - markTau a i)) := by
    filter_upwards [h.marks.isOpen_domain.mem_nhds hmem,
      continuous_im.continuousAt.eventually (eventually_gt_nhds hi)] with z hz hzi
    have ho := MarkConfig.offsets_mem hz hzi
    rw [exp_sum, exp_sum, sineSum]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
    · exact (exp_sinLog (ho i).2.1 (slitPlane_ne_zero (ho i).2.2)).symm
    · exact (exp_sinLog (ho i).1.1 (slitPlane_ne_zero (ho i).1.2)).symm
  have huniq := way1.unique ((hκ.add hτ).congr_of_eventuallyEq hexp)
  have hsum : exp (∑ i, sinLog (w - markTau a i)) = -exp (∑ i, sinLog ((markKappa a i : ℂ) - w)) := by
    have := hexp.self_of_nhds
    rw [h0] at this
    linear_combination -this
  rw [hsum] at huniq
  rw [kappaLog, saddleCurvature, ← hw]
  linear_combination huniq

theorem re_saddleCurvature_pos (h : IsShape a) : 0 < (saddleCurvature a).re := by
  have := h.phaseDeriv2_saddlePoint_re_neg
  have e : h.marks.phaseDeriv2 (saddlePoint a) = -saddleCurvature a := by
    simp [MarkConfig.phaseDeriv2, saddleCurvature, IsShape.marks]
    ring
  rw [e, neg_re] at this
  linarith

theorem saddleCurvature_ne_zero (h : IsShape a) : saddleCurvature a ≠ 0 := fun hc => by
  simpa [hc] using h.re_saddleCurvature_pos

theorem continuousAt_kappaLog (h : IsShape a) : ContinuousAt kappaLog a :=
  tendsto_finsetSum _ fun i _ => h.continuousAt_sinLog_kappa_sub i

theorem continuousAt_saddleCurvature (h : IsShape a) : ContinuousAt saddleCurvature a := by
  have e : ∀ᶠ b in 𝓝 a, saddleCurvature b =
      -(Real.pi * Real.sqrt (shapeGram b).det / 2) * I * exp (-kappaLog b) := by
    filter_upwards [isOpen_setOf_isShape.mem_nhds h] with b (hb : IsShape b)
    rw [← hb.exp_kappaLog_mul_curvature, mul_right_comm, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  refine ContinuousAt.congr ?_ (e.mono fun _ => Eq.symm)
  have hdet : ContinuousAt (fun b => (shapeGram b).det) a :=
    (continuous_shapeGram.matrix_det).continuousAt
  have := h.continuousAt_kappaLog
  fun_prop

/-- Modulus and argument of the upper sines times the curvature. -/
theorem kappaLog_curvature (h : IsShape a) :
    (kappaLog a).re + Real.log ‖saddleCurvature a‖ =
        Real.log (Real.pi * Real.sqrt (shapeGram a).det / 2) ∧
      ∃ n : ℤ, (kappaLog a).im + arg (saddleCurvature a) = -(Real.pi / 2) + n * (2 * Real.pi) := by
  have hR : 0 < Real.pi * Real.sqrt (shapeGram a).det / 2 := by
    have := Real.sqrt_pos.2 h.det_pos
    positivity
  have e : exp (kappaLog a + log (saddleCurvature a)) =
      exp (Real.log (Real.pi * Real.sqrt (shapeGram a).det / 2) + (-(Real.pi / 2) : ℂ) * I) := by
    rw [exp_add, exp_log h.saddleCurvature_ne_zero, h.exp_kappaLog_mul_curvature, exp_add,
      ← ofReal_exp, Real.exp_log hR, neg_mul ((Real.pi : ℂ) / 2), exp_neg, exp_pi_div_two_mul_I]
    push_cast
    rw [inv_I]
    ring
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
  refine ⟨?_, n, ?_⟩
  · have := congrArg Complex.re hn
    simpa [log_re] using this
  · have := congrArg Complex.im hn
    simpa [log_im] using this

/-- **The amplitude at the saddle.** -/
theorem amplitude (h : IsShape a) :
    exp (-kappaLog a / 2) * ((2 * Real.pi / saddleCurvature a : ℂ)) ^ (1 / 2 : ℂ) =
      2 * ((shapeGram a).det ^ (-1 / 4 : ℝ) : ℝ) * exp (Real.pi / 4 * I) := by
  have harg : ∀ b, IsShape b → |arg (saddleCurvature b)| < Real.pi / 2 := fun b hb =>
    abs_arg_lt_pi_div_two_iff.2 (Or.inl hb.re_saddleCurvature_pos)
  have him : ((kappaLog a).im + arg (saddleCurvature a) + Real.pi / 2) / (2 * Real.pi) = 0 := by
    refine eq_zero_of_int_valued (f := fun b =>
      ((kappaLog b).im + arg (saddleCurvature b) + Real.pi / 2) / (2 * Real.pi))
      (fun b hb => ?_) (fun b hb => ?_) ?_ h
    · have h1 : ContinuousAt (fun b => arg (saddleCurvature b)) b :=
        (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl hb.re_saddleCurvature_pos))).comp
          hb.continuousAt_saddleCurvature
      exact (((continuous_im.continuousAt.comp hb.continuousAt_kappaLog).add h1).add_const
        _).div_const _
    · obtain ⟨m, hm⟩ := hb.kappaLog_curvature.2
      exact ⟨m, by rw [hm]; field_simp; ring⟩
    · obtain ⟨m, hm⟩ := isShape_baseShape.kappaLog_curvature.2
      have hk : -(4 * (Real.pi / 2)) < (kappaLog baseShape).im ∧ (kappaLog baseShape).im < 0 := by
        simp only [kappaLog, Fin.sum_univ_four, add_im]
        have a0 := (sinLog_im_baseShape 0).2; have a1 := (sinLog_im_baseShape 1).2
        have a2 := (sinLog_im_baseShape 2).2; have a3 := (sinLog_im_baseShape 3).2
        constructor <;> linarith
      obtain ⟨g1, g2⟩ := abs_lt.1 (harg _ isShape_baseShape)
      have h1 : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have h2 : -1 < m ∧ m < 1 := by exact_mod_cast h1
      rw [hm, show m = 0 by omega]
      simp
  have him' : (kappaLog a).im + arg (saddleCurvature a) = -(Real.pi / 2) := by
    rcases div_eq_zero_iff.1 him with h' | h'
    · linarith
    · exact absurd h' Real.two_pi_pos.ne'
  obtain ⟨g1, g2⟩ := abs_lt.1 (harg a h)
  have hβ := h.saddleCurvature_ne_zero
  have hargne : arg (saddleCurvature a) ≠ Real.pi := by linarith [Real.pi_pos]
  have hlog : log (2 * Real.pi / saddleCurvature a) =
      Real.log (2 * Real.pi) - log (saddleCurvature a) := by
    rw [show (2 * Real.pi / saddleCurvature a : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (saddleCurvature a)⁻¹ by
      push_cast; ring, log_ofReal_mul Real.two_pi_pos (inv_ne_zero hβ), log_inv _ hargne]
    ring
  have hd := h.det_pos
  rw [cpow_def_of_ne_zero (div_ne_zero (by simp [Real.pi_ne_zero]) hβ), ← Complex.exp_add,
    show (2 : ℂ) * (((shapeGram a).det ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
      exp ((Real.log 2 + Real.log (shapeGram a).det * (-1 / 4) : ℝ) : ℂ) by
      rw [← ofReal_exp, Real.exp_add, Real.exp_log two_pos, ← Real.rpow_def_of_pos hd]; simp,
    ← Complex.exp_add]
  congr 1
  have hre := h.kappaLog_curvature.1
  rw [Real.log_div (by positivity) two_ne_zero, Real.log_mul Real.pi_ne_zero (by positivity),
    Real.log_sqrt hd.le] at hre
  rw [hlog, Real.log_mul two_ne_zero Real.pi_ne_zero]
  apply Complex.ext
  · simp [log_re]
    linarith
  · simp [log_im]
    linarith

end IsShape

end QuantumGroup.SixJAsymptotic
