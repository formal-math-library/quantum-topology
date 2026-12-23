/-
The cylinder over a diameter of the round circle for a Reeb-invariant structure.
-/
import Canon.KnotContact.DiscOrientation
import Canon.Lemmas.Supplements.KnotContact.DiameterSolution

/-!
# The cylinder over a diameter of the round circle

For `flowStructure` the linearised equation over a diameter of the round circle can be solved if the
solutions may tend to any vector at infinity.  It cannot always be solved if they may only tend to
multiples of the radial vector: the coordinate of the rotation of the diameter would have to die.

## Main results

* `Supplements.DiameterFlow.not_isRegular`: the cylinder is not regular.
-/

noncomputable section

namespace Supplements.DiameterFlow

open KnotContact KnotContact.LongAxisCapping Set Filter
open scoped ContDiff Topology ComplexConjugate
open Complex (I)

variable {D : ConeDisc Knot.unknot flowStructure} (i₀ : Fin D.arity)
  (hx : ∀ i, D.puncture i = 0) (hmap : D.toFun = stripMap circleDiameter 0)

/-- In the plane of the circle the frame keeps the coordinate along the velocity at the ends. -/
theorem inverse_apply_one {x y : Phase} (hx : x.2 ≠ 0) (h : x.2 1 = 0) (h1 : y.1 1 = 0)
    (h2 : y.2 1 = 0) : (complexFrame flowStructure x).inverse y 1 = 0 := by
  obtain ⟨ζ, hζ⟩ := (bijective_complexFrame_flowStructure hx).2 y
  rw [inverse_complexFrame_flowStructure hx hζ]
  rw [complexFrame_flowStructure, flowStructure_horizontal] at hζ
  have e2 := congrArg (fun v : Phase => v.2 1) hζ
  have e1 := congrArg (fun v : Phase => v.1 1) hζ
  simp [h2, horizontalIm, hx] at e2
  simp [h1, horizontalRe, horizontalIm, h, e2] at e1
  exact Complex.ext e1 e2

include i₀ hx hmap in
/-- The variations added at the puncture are in the plane of the diameter and the radial vector. -/
theorem endVariation_apply_one (j : Fin (D.arity * 2)) (z : ℂ) : D.endVariation j z 1 = 0 := by
  have hX : (stripMap circleDiameter 0 z).2 1 = 0 := by simp [stripMap, stripLine, circleDiameter]
  have h1 : D.radialField z 1 = 0 := by
    rw [ConeDisc.radialField, frameField]
    split_ifs with hz
    · exact inverse_apply_one (D.fibre_ne_zero z hz) (by rw [hmap, hX]) rfl (by rw [hmap, hX])
    · rfl
  have h2 : D.translationField z 1 = 0 := by
    rw [ConeDisc.translationField, frameField]
    split_ifs with hz
    · have e : fderivWithin ℝ D.toFun upperHalf z 1 = _ := hmap ▸ fderivWithin_stripMap_eq
        circleDiameter hz.1 (by simpa [hx] using hz.2 i₀) 1
      refine inverse_apply_one (D.fibre_ne_zero z hz) (by rw [hmap, hX]) ?_ ?_ <;>
        rw [e] <;> simp [stripLineDeriv, circleDiameter]
    · rfl
  simp only [ConeDisc.endVariation, Pi.smul_apply]
  split_ifs <;> simp [h1, h2]

include i₀ hx hmap in
/-- So are their images under the linearised operator. -/
theorem endImage_apply_one (j : Fin (D.arity * 2)) (z : ℂ) : D.endImage j z 1 = 0 := by
  have hv := endVariation_apply_one i₀ hx hmap j
  by_cases hz : z ∈ puncturedHalf D.puncture
  · have h0 : z ≠ 0 := by simpa [hx] using hz.2 i₀
    by_cases hd : DifferentiableWithinAt ℝ (D.endVariation j) upperHalf z
    · rw [ConeDisc.endImage, ConeDisc.potential, hmap,
        CylinderEquation.dbarOperator_apply i₀ hx hz.1 h0 hd]
      simp [hv]
    · rw [ConeDisc.endImage, dbarOperator, if_pos hz,
        fderivWithin_zero_of_not_differentiableWithinAt hd, ConeDisc.potential, hmap,
        linearPotential_flowStructure_stripMap circleDiameter hz.1 h0]
      simp
  · simp [ConeDisc.endImage, dbarOperator, hz]

/-- A function that vanishes at an end of the strip decays there. -/
theorem isExpDecaying_of_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ R : ℝ}
    {g : ℂ → F} (h : ∀ w, R < σ * w.re → g w = 0) : IsExpDecaying σ g := fun n => by
  refine ⟨1, one_pos, 0, R + 1, fun w hw hr => ?_⟩
  have hn : {v : ℂ | R < σ * v.re} ∈ 𝓝[endStrip] w := mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).mem_nhds
      (show R < σ * w.re by linarith))
  rw [Filter.EventuallyEq.iteratedFDerivWithin_eq (f := fun _ : ℂ => (0 : F))
    (eventually_of_mem hn h) (h w (by linarith)) n]
  simp

/-- A smooth function on the plane that is zero near the origin and one far out. -/
def cutoff (z : ℂ) : ℝ := Real.smoothTransition (Real.log ‖z‖)

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with v hv
    exact Real.smoothTransition.zero_of_nonpos (Real.log_nonpos (norm_nonneg _)
      (by simpa using (mem_ball_zero_iff.1 hv).le))
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_norm ℝ h).log (norm_ne_zero_iff.2 h))

theorem cutoff_exp (w : ℂ) : cutoff (Complex.exp w) = Real.smoothTransition w.re := by
  simp [cutoff, Complex.norm_exp]

theorem fderiv_cutoff_eq_zero {w : ℂ} (h : 1 < |w.re|) : fderiv ℝ cutoff (Complex.exp w) = 0 := by
  have hc : ContinuousAt (fun v : ℂ => Real.log ‖v‖) (Complex.exp w) :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.2 (Complex.exp_ne_zero w))
  have hl : Real.log ‖Complex.exp w‖ = w.re := by rw [Complex.norm_exp, Real.log_exp]
  rcases lt_abs.1 h with h | h
  · refine (EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) ?_).trans (by simp)
    filter_upwards [hc.eventually (lt_mem_nhds (hl ▸ h))] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le
  · refine (EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) ?_).trans (by simp)
    filter_upwards [hc.eventually (gt_mem_nhds (hl ▸ (by linarith : w.re < 0)))] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le

include i₀ hx hmap in
/-- **The cylinder over the diameter is not regular**: a solution that is `1` far out in the
coordinate of the rotation would differ from one that dies by a bounded holomorphic function. -/
theorem not_isRegular (hpos : D.positive = circleDiameter) : ¬ D.IsRegular := by
  classical
  intro hreg
  have hdom := CylinderEquation.puncturedHalf_eq i₀ hx
  set g : ℂ → ℂ := fun z => I * (fderiv ℝ cutoff z 1 + I * fderiv ℝ cutoff z I) with hg
  set f : ℂ → Vec := fun z => if z ∈ upperHalf \ {0} then Pi.single 1 (g z) else 0 with hf
  have hgs : ContDiff ℝ ∞ g := by
    have h : ∀ u : ℂ, ContDiff ℝ ∞ fun z => (fderiv ℝ cutoff z u : ℂ) := fun u =>
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_cutoff.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const)
    exact contDiff_const.mul ((h 1).add (contDiff_const.mul (h I)))
  have hdec : ∀ σ : ℝ, |σ| = 1 → IsExpDecaying σ fun w =>
      conj (Complex.exp w) • f (Complex.exp w) := fun σ hσ =>
    isExpDecaying_of_eq_zero (R := 1) fun w hw => by
      have h : 1 < |w.re| := by
        have := abs_mul σ w.re
        rw [hσ, one_mul] at this
        exact this ▸ hw.trans_le (le_abs_self _)
      simp [f, g, fderiv_cutoff_eq_zero h]
  have hft : f ∈ discTargets D.puncture := by
    refine ⟨fun z hz => if_neg (by rwa [← hdom]), ?_, fun i => ?_, hdec 1 (by simp)⟩
    · rw [hdom]
      exact ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 1).contDiff.comp
        hgs).contDiffOn.congr fun z hz => if_pos hz
    · simpa [hx] using hdec (-1) (by simp)
  obtain ⟨ξ, ⟨hξ0, hξs, hξb, hξn, a, hξp⟩, v, heqn⟩ := hreg f hft
  rw [hdom] at hξs
  -- the decay of the solution in the coordinate of the rotation
  have hr : radialVector flowStructure D.positive 1 = 0 := by
    rw [hpos]
    exact inverse_apply_one (chord_covector_ne_zero circleDiameter) (by simp [circleDiameter]) rfl
      (by simp [circleDiameter])
  obtain ⟨δ, hδ, C, R, hC⟩ := hξn i₀ 0
  obtain ⟨δ', hδ', C', R', hC'⟩ := hξp 0
  simp only [norm_iteratedFDerivWithin_zero, hx, Complex.ofReal_zero, zero_add, one_mul,
     mul_neg, neg_mul, neg_neg] at hC hC'
  have hfar : ∀ w ∈ endStrip, R' ≤ w.re → ‖ξ (Complex.exp w) 1‖ ≤ C' * Real.exp (-(δ' * w.re)) :=
    fun w hw h => by
      have := (norm_le_pi_norm (ξ (Complex.exp w) - a • radialVector flowStructure D.positive)
        1).trans (hC' w hw h)
      simpa [hr] using this
  -- the difference from the cutoff function, a bounded holomorphic function
  set η : ℂ → ℂ := fun z => if z ∈ upperHalf \ {0} then -I * ξ z 1 - cutoff z else 0 with hη
  have hηe : EqOn η (fun z => -I * ξ z 1 - cutoff z) (upperHalf \ {0}) := fun z hz => if_pos hz
  have hη0 : η 0 = 0 := if_neg fun h => h.2 rfl
  have hc : ContinuousOn η upperHalf := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · have ht : Tendsto (fun z : ℂ => |C| * ‖z‖ ^ δ) (𝓝[upperHalf] 0) (𝓝 0) := by
        have h : ContinuousAt (fun z : ℂ => |C| * ‖z‖ ^ δ) 0 :=
          continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inr hδ.le))
        have h := h.tendsto
        rw [norm_zero, Real.zero_rpow hδ.ne', mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      rw [ContinuousWithinAt, hη0]
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos (Real.exp_pos (-R))))] with z hz hb
      rcases eq_or_ne z 0 with rfl | h0
      · rw [hη0, norm_zero]
        positivity
      obtain ⟨hb1, hbR⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hb)
      have hn := norm_pos_iff.2 h0
      have h := hC (Complex.log z)
        ⟨by simpa [Complex.log_im] using Complex.arg_nonneg_iff.2 hz,
          by simpa [Complex.log_im] using Complex.arg_le_pi z⟩
        (by rw [Complex.log_re]; linarith [(Real.log_lt_iff_lt_exp hn).2 hbR])
      rw [Complex.exp_log h0, Complex.log_re, mul_comm δ, ← Real.rpow_def_of_pos hn] at h
      have hcut : cutoff z = 0 :=
        Real.smoothTransition.zero_of_nonpos (Real.log_nonpos (norm_nonneg z) hb1.le)
      rw [hηe ⟨hz, h0⟩]
      simp only [hcut, Complex.ofReal_zero, sub_zero, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact (norm_le_pi_norm (ξ z) 1).trans
        (h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    · have hn : upperHalf \ {0} ∈ 𝓝[upperHalf] z :=
        inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h0)
      have h : ContinuousWithinAt (fun z => -I * ξ z 1 - cutoff z) (upperHalf \ {0}) z :=
        (continuousWithinAt_const.mul ((continuous_apply 1).continuousAt.comp_continuousWithinAt
          (hξs z ⟨hz, h0⟩).continuousWithinAt)).sub
          (Complex.continuous_ofReal.comp contDiff_cutoff.continuous).continuousWithinAt
      exact (h.congr hηe (hηe ⟨hz, h0⟩)).mono_of_mem_nhdsWithin hn
  have hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ η z ∧
      fderiv ℝ η z 1 + I * fderiv ℝ η z I = 0 := by
    intro z hz
    have h0 : z ≠ 0 := fun e => by simp [e] at hz
    have hU := upperHalf_mem_nhds hz
    have hn : upperHalf \ {0} ∈ 𝓝 z := inter_mem hU (isOpen_compl_singleton.mem_nhds h0)
    have hξd : DifferentiableAt ℝ ξ z :=
      ((hξs z (mem_of_mem_nhds hn)).differentiableWithinAt (by simp)).differentiableAt hn
    have h1 : HasFDerivAt (fun z => ξ z 1) (fderiv ℝ (fun z => ξ z 1) z) z :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1).hasFDerivAt
        (x := ξ z)).comp z hξd.hasFDerivAt).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun z => (cutoff z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ cutoff z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        ((contDiff_cutoff.differentiable (by simp)) z).hasFDerivAt
    have h3 := ((h1.const_mul (-I)).sub h2).congr_of_eventuallyEq (eventually_of_mem hn hηe)
    refine ⟨h3.differentiableAt, ?_⟩
    have e := congrFun (congrFun heqn z) 1
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, endImage_apply_one i₀ hx hmap,
      smul_zero, Finset.sum_const_zero, add_zero] at e
    rw [ConeDisc.potential, hmap, CylinderEquation.dbarOperator_apply i₀ hx hz.le h0
      hξd.differentiableWithinAt, fderivWithin_of_mem_nhds hU] at e
    rw [h3.fderiv]
    simp only [f, if_pos (mem_of_mem_nhds hn), Pi.single_eq_same, g] at e
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    linear_combination -I * e -
      ((fderiv ℝ cutoff z 1 : ℂ) + I * fderiv ℝ cutoff z I) * Complex.I_mul_I
  have hreal : ∀ s : ℝ, (η s).im = 0 := fun s => by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [Complex.ofReal_zero, hη0, Complex.zero_im]
    · obtain ⟨t, ht⟩ := hξb s fun i => by rwa [hx]
      rw [ConeDisc.boundaryFrame, hmap, coneCondition_stripMap hs] at ht
      rw [hηe ⟨by simp [upperHalf], by simpa using hs⟩]
      simp [← ht]
  have hexp : ∀ w ∈ endStrip, η (Complex.exp w) =
      -I * ξ (Complex.exp w) 1 - Real.smoothTransition w.re := fun w hw => by
    rw [hηe ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩]
    simp only [cutoff_exp]
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_expBound (γ := 0) hc <|
    isExpBound_zero_of_le (C := |C'| + 1) (R := max R' 0)
      (hc.comp Complex.continuous_exp.continuousOn mapsTo_exp_upperHalf) fun w hw h => by
    rw [hexp w hw, zero_mul, Real.exp_zero, mul_one]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (hfar w hw ((le_max_left _ _).trans h)).trans ((mul_le_mul_of_nonneg_right
        (le_abs_self C') (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) ?_))
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ'.le ((le_max_right _ _).trans h)))
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  have hzero : ∀ z ∈ upperHalf, η z = 0 := fun z hz =>
    (eq_const_of_equation hc hd hreal hM le_rfl one_pos hz).trans hη0
  have hlim : Tendsto (fun S : ℝ => C' * Real.exp (-(δ' * S))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ')).const_mul C'
  obtain ⟨S, hS, hS1⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop (max R' 1))).exists
  have hw : (S : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have h1 := hexp S hw
  rw [hzero _ (mapsTo_exp_upperHalf hw), Complex.ofReal_re,
    Real.smoothTransition.one_of_one_le ((le_max_right _ _).trans hS1), Complex.ofReal_one] at h1
  have h2 := hfar S hw (by simpa using (le_max_left _ _).trans hS1)
  rw [show ξ (Complex.exp S) 1 = I by
    linear_combination -I * h1 + ξ (Complex.exp S) 1 * Complex.I_mul_I, Complex.norm_I] at h2
  simp only [Complex.ofReal_re] at h2
  linarith

end Supplements.DiameterFlow
