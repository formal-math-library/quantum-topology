/-
No holomorphic triangle at the second crossing of the longitude and its finger.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.Count

/-!
# The second crossing of the longitude and its finger

The longitude and its finger cross at the angles `π / 2` and `-π / 2`.  The boundary of a triangle
of the meridian, the longitude and the finger with the second crossing as a corner winds once in
the negative sense around some point of the plane, so no such triangle is holomorphic.

## Main results

* `StatementNotions.hasWinding_neg_one_of_arcs`: a boundary that winds once in the negative sense.
* `StatementNotions.eq_thetaCorner_of_holomorphic`: the crossing in the corner is the first one.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open HeegaardFloer.TorusDisk
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle

noncomputable section

namespace StatementNotions

/-- A function on the circle winds once in the negative sense if it is in the lower half plane on
the right half, off the positive real axis on the upper left quarter, in the upper half plane at
`-1` and in the right half plane on the lower left quarter. -/
theorem hasWinding_neg_one_of_arcs {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1))
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (h z).im < 0)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → 0 < (h z).re)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (h z).im = 0 → (h z).re < 0)
    (hm : 0 < (h (-1)).im) : HasWinding h (-1) := by
  set w : ℝ → ℂ := fun t => h (Complex.exp (t * I)) with hw
  have hn : ∀ t : ℝ, ‖Complex.exp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hwc : Continuous w := hc.comp_continuous (by fun_prop) fun t => by simp [hn t]
  have hre : ∀ t : ℝ, (Complex.exp (t * I)).re = Real.cos t := exp_ofReal_mul_I_re
  have him : ∀ t : ℝ, (Complex.exp (t * I)).im = Real.sin t := exp_ofReal_mul_I_im
  have h₁ : ∀ t ∈ Icc (-(π / 2)) (π / 2), (w t).im < 0 := fun t ht =>
    hr _ (hn t) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hcos : ∀ t ∈ Icc (π / 2) (3 * π / 2), Real.cos t ≤ 0 := fun t ht =>
    Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have h₂ : ∀ t ∈ Icc (π / 2) π, -w t ∈ slitPlane := fun t ht => by
    rw [Complex.mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero]
    refine (em ((w t).im = 0)).imp (hu _ (hn t) ?_ ?_) id
    · rw [hre]
      exact hcos t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    · rw [him]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  have h₃ : ∀ t ∈ Icc π (3 * π / 2), w t ∈ slitPlane := fun t ht => by
    refine Or.inl (hl _ (hn t) ?_ ?_)
    · rw [hre]
      exact hcos t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    · rw [him, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])
  have hpi : 0 < (w π).im := by simpa [hw, Complex.exp_pi_mul_I] using hm
  -- the argument of the negative, turned back, is that of the value lowered by a full turn
  set ϑ : ℝ → ℝ := fun t => if t ≤ π then (-w t).arg - π else (w t).arg - 2 * π with hϑ
  have hϑ₃ : ∀ t ∈ Icc π (3 * π / 2), ϑ t = (w t).arg - 2 * π := fun t ht => by
    simp only [hϑ]
    split_ifs with h
    · rw [le_antisymm h ht.1, arg_neg_eq_arg_sub_pi_of_im_pos hpi]
      ring
    · rfl
  have hϑ₂ : ∀ t ∈ Icc (π / 2) π, ϑ t = (-w t).arg - π := fun t ht => if_pos ht.2
  refine ⟨fun t => (w t).arg, ϑ, fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact ((continuousAt_arg (Or.inr (h₁ t ht).ne)).comp hwc.continuousAt).continuousWithinAt
  · rw [← Icc_union_Icc_eq_Icc (b := π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr (fun t ht => ?_) hϑ₂)
      (ContinuousOn.congr (fun t ht => ?_) hϑ₃) isClosed_Icc isClosed_Icc
    · exact ((((continuousAt_arg (h₂ t ht)).comp (f := fun t => -w t)
        hwc.neg.continuousAt).sub continuousAt_const)).continuousWithinAt
    · exact (((continuousAt_arg (h₃ t ht)).comp hwc.continuousAt).sub
        continuousAt_const).continuousWithinAt
  · refine exp_arg_mul_I fun h0 => ?_
    simpa [h0] using h₁ t ht
  · rcases le_or_gt t π with h | h
    · rw [hϑ₂ t ⟨ht.1, h⟩, ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
        exp_arg_mul_I (slitPlane_ne_zero (h₂ t ⟨ht.1, h⟩)), norm_neg, neg_div, neg_div_neg_eq,
        div_one]
    · rw [hϑ₃ t ⟨h.le, ht.2⟩]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact exp_arg_mul_I (slitPlane_ne_zero (h₃ t ⟨h.le, ht.2⟩))
  · rw [hϑ₃ _ (right_mem_Icc.2 (by linarith [Real.pi_pos])),
      hϑ₂ _ (left_mem_Icc.2 (by linarith [Real.pi_pos])),
      arg_neg_eq_arg_add_pi_of_im_neg (h₁ _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two))]
    have : w (3 * π / 2) = w (-(π / 2)) := by
      simp only [hw]
      rw [exp_three_pi_div_two_mul_I, ModelDisk.exp_neg_pi_div_two_mul_I]
    rw [this]
    push_cast
    ring

/-- A holomorphic map of the disc to the plane with sides on the three lines does not send `-1` to
the height `-π / 2` modulo `2 π`. -/
theorem false_of_sides {G : ℂ → ℂ} (hc : ContinuousOn G (closedBall 0 1))
    (hd : DifferentiableOn ℂ G (ball 0 1)) (k : ℤ) (hm : (G (-1)).im = -(π / 2) + k * (2 * π))
    (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (G z).im = π)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (G z).re = π)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (G z).re = π + Real.cos (G z).im) :
    False := by
  have hπ := Real.pi_pos
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have h := hasWinding_neg_one_of_arcs (h := fun z => ⟨π + 1 / 2, 0⟩ - G z)
      ((continuousOn_const.sub hc).mono sphere_subset_closedBall) (fun z hz hr => ?_)
      (fun z hz hr hi => ?_) (fun z hz hr hi h0 => ?_) ?_
    · exact absurd (h.nonneg (continuousOn_const.sub hc) (hd.const_sub _)) (by norm_num)
    · simp [ha z hz hr, hπ]
    · simp [hb z hz hr hi]
    · have h0' : (G z).im = 0 := by simpa using h0
      simp only [sub_re, hg z hz hr hi, h0', Real.cos_zero]
      norm_num
    · simp only [sub_im, hm]
      nlinarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := hasWinding_neg_one_of_arcs (h := fun z => G z - ⟨π - 1 / 2, π + π / 4⟩)
      ((hc.sub continuousOn_const).mono sphere_subset_closedBall) (fun z hz hr => ?_)
      (fun z hz hr hi => ?_) (fun z hz hr hi h0 => ?_) ?_
    · exact absurd (h.nonneg (hc.sub continuousOn_const) (hd.sub_const _)) (by norm_num)
    · simp [ha z hz hr, hπ]
    · simp [hb z hz hr hi]
    · have h0' : (G z).im = π / 4 + π := by
        rw [sub_im, sub_eq_zero] at h0
        rw [h0]
        ring
      have h2 : (1 : ℝ) < √2 := by
        rw [Real.lt_sqrt zero_le_one]
        norm_num
      simp only [sub_re, hg z hz hr hi, h0', Real.cos_add_pi, Real.cos_pi_div_four]
      linarith
    · simp only [sub_im, hm]
      nlinarith

/-- **The crossing in the corner is the first one** for a holomorphic triangle of the meridian, the
longitude and the finger. -/
theorem eq_thetaCorner_of_holomorphic {p : SymmetricProductSpace AngleTorus 1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) xCorner p vCorner u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u) : p = thetaCorner := by
  obtain ⟨hx, hy, -, hr, hl, hup⟩ := hu
  have hcb : ∀ {ζ : ℂ}, ‖ζ‖ ≤ 1 → ζ ∈ closedBall (0 : ℂ) 1 := fun h => mem_closedBall_zero_iff.2 h
  -- the crossings are the two at height `π / 2` and `-π / 2`
  have hm1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := hcb (by simp)
  obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hl ⟨-1, hm1⟩ (by simp) (by simp) (by simp))
  obtain ⟨b', hb'⟩ := (mem_torus_iff _ _).1 (hup ⟨-1, hm1⟩ (by simp) (by simp) (by simp))
  rw [hy ⟨-1, hm1⟩ rfl] at hb hb'
  obtain rfl : b' = b := congrArg Prod.snd (hb'.trans hb.symm)
  have hre : (b' : ℂ).re = 0 := by
    have h1 := eq_of_exp_eq (a := fingerHeight 1 (b' : ℂ)) (b := π) (by
      rw [fingerHeight, one_mul, add_sub_cancel_left]
      linarith [(abs_re_le_norm (b' : ℂ)).trans_eq (Circle.norm_coe b'), Real.pi_gt_three])
      (congrArg Prod.fst (hb'.trans hb.symm))
    simpa [fingerHeight] using h1
  have hp : p = single (AngleTorus.mk (Circle.exp π) b') := by
    rw [← single_coord p, ← hb]
    rfl
  have him : (b' : ℂ).im = 1 ∨ (b' : ℂ).im = -1 := by
    have h1 := Complex.sq_norm (b' : ℂ)
    rw [Complex.normSq_apply, Circle.norm_coe, hre] at h1
    exact mul_self_eq_one_iff.1 (by linarith)
  rcases him with him | him
  · rw [hp, thetaCorner]
    congr 2
    exact Subtype.ext (Complex.ext (by rw [hre, Circle.coe_exp, exp_ofReal_mul_I_re,
      Real.cos_pi_div_two]) (by rw [him, Circle.coe_exp, exp_ofReal_mul_I_im,
        Real.sin_pi_div_two]))
  exfalso
  obtain rfl : b' = Circle.exp (-(π / 2)) :=
    Subtype.ext (Complex.ext (by rw [hre, Circle.coe_exp, exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_two]) (by rw [him, Circle.coe_exp, exp_ofReal_mul_I_im, Real.sin_neg,
        Real.sin_pi_div_two]))
  -- a lift to the plane and its three sides
  have hcI : (circlePt (-(π / 2)) : ℂ) = -Complex.I := coe_circlePt_neg_pi_div_two
  obtain ⟨w, hw0, hw⟩ := TorusDisk.exists_lift
    ⟨fun ζ => coord (u ζ), contMDiff_coord.continuous.comp u.continuous⟩ (circlePt (-(π / 2)))
    ⟨π, π⟩ (by
      show _ = coord (u _)
      rw [hx _ hcI, xCorner, coord_single]
      rfl)
  replace hw : ∀ ζ, AngleTorus.proj (w ζ) = coord (u ζ) := hw
  have hG : ∀ {ζ : ℂ} (h : ζ ∈ closedBall (0 : ℂ) 1), diskExtension w ζ = w ⟨ζ, h⟩ :=
    fun h => dif_pos h
  have hGc : ContinuousOn (diskExtension w) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact w.continuous.congr fun ζ => by simp [Set.domRestrict_apply, diskExtension, ζ.2]
  let re' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re, by fun_prop⟩
  let im' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).im, by fun_prop⟩
  let cv : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re - Real.cos (w ζ).im, by fun_prop⟩
  have hπ := Real.pi_pos
  have sideA : ∀ t ∈ Icc (-(π / 2)) (π / 2), Circle.exp (im' (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hr (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht))
    exact ((congrArg Prod.snd (hb.trans (hw _).symm)).symm :)
  have sideB : ∀ t ∈ Icc π (3 * π / 2), Circle.exp (re' (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hl (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])) (by
      rw [coe_circlePt, exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])))
    exact ((congrArg Prod.fst (hb.trans (hw _).symm)).symm :)
  have sideC : ∀ t ∈ Icc (π / 2) π, Circle.exp (cv (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hup (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])) (by
      rw [coe_circlePt, exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))
    obtain rfl : b = Circle.exp (w (circlePt t)).im := congrArg Prod.snd (hb.trans (hw _).symm)
    have e : Circle.exp (fingerHeight 1 _) = Circle.exp (w (circlePt t)).re :=
      congrArg Prod.fst (hb.trans (hw _).symm)
    rw [fingerHeight, one_mul, Circle.coe_exp, exp_ofReal_mul_I_re] at e
    show Circle.exp ((w (circlePt t)).re - Real.cos (w (circlePt t)).im) = _
    rw [Circle.exp_sub, ← e, ← Circle.exp_sub, add_sub_cancel_right]
  have h1 : (circlePt π : ℂ) = -1 := Complex.exp_pi_mul_I
  have hre1 : (w (circlePt π)).re = π := by
    have := apply_circlePt_eq re' sideB ⟨le_rfl, by linarith⟩
      (t' := 3 * π / 2) ⟨by linarith, le_rfl⟩
    rw [circlePt_three_pi_div_two] at this
    exact this.trans (congrArg Complex.re hw0)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (w (circlePt π)).im = -(π / 2) + k * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    have := (hw (circlePt π)).trans (by rw [hy _ h1, hp, coord_single])
    exact congrArg Prod.snd this
  have hc1 : cv (circlePt π) = π := by
    show (w (circlePt π)).re - Real.cos (w (circlePt π)).im = π
    rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two, sub_zero, hre1]
  refine false_of_sides hGc (differentiableOn_lift hol hw) k ?_ (fun ζ hζ h => ?_)
    (fun ζ hζ h h' => ?_) fun ζ hζ h h' => ?_
  · rw [hG hm1, ← hk]
    exact congrArg (fun q => (w q).im) (Subtype.ext h1.symm)
  · obtain ⟨t, ht, e⟩ := (mem_halfArc hζ).1 h
    rw [hG (hcb hζ.le), show (⟨ζ, hcb hζ.le⟩ : closedBall (0 : ℂ) 1) = circlePt t from
      Subtype.ext e.symm]
    exact (apply_circlePt_eq im' sideA ht (t' := -(π / 2)) ⟨le_rfl, by linarith⟩).trans
      (congrArg Complex.im hw0)
  · obtain ⟨t, ht, e⟩ := (mem_quarterArcs hζ h).1 h'
    rw [hG (hcb hζ.le), ← e]
    exact (apply_circlePt_eq re' sideB ht (t' := π) ⟨le_rfl, by linarith⟩).trans hre1
  · obtain ⟨t, ht, e⟩ := (mem_quarterArcs hζ h).2 h'
    rw [hG (hcb hζ.le), ← e]
    exact sub_eq_iff_eq_add.1
      ((apply_circlePt_eq cv sideC ht (t' := π) ⟨by linarith, le_rfl⟩).trans hc1)

end StatementNotions

end
