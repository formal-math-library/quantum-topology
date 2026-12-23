/-
The sign of a full turn of the framing is seen by every oriented ball.
-/
import Canon.Lemmas.SLnSkein.TwistWeb
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# A positive twist is none for the opposite orientation

If a twisted and a straight strand are the pictures of two webs in a coordinate ball, the side to
which the framing turns first, read along the strand, is determined by the orientation of the
ball.  So the webs `twistWebs` are no twist and straight strand in any ball of the thickened plane
with the opposite orientation.

## Main results

* `Skein.WebPicture.not_isOrientedBall_twistWebs`: there is no such ball.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.WebPicture

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The angle of the framing of the twisted strand. -/
private def twistAngle (t : ℝ) : ℝ := 2 * π * smoothTransition ((t + 1) / 2)

/-- At nonpositive times the twist angle has nonnegative sine. -/
private theorem sin_twistAngle_nonneg {s : ℝ} (hs : s ≤ 0) : 0 ≤ sin (twistAngle s) := by
  have h : smoothTransition ((s + 1) / 2) ≤ smoothTransition (1 / 2) :=
    smoothTransition.monotone (by linarith)
  have hhalf : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    have h := Real.smoothTransition_one_sub (1 / 2)
    norm_num at h ⊢
    linarith
  refine sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg two_pi_pos.le (smoothTransition.nonneg _)) ?_
  rw [twistAngle]
  nlinarith [pi_pos]

/-- The sine of the twist angle is odd in time. -/
private theorem sin_twistAngle_neg (s : ℝ) : sin (twistAngle (-s)) = -sin (twistAngle s) := by
  rw [twistAngle, twistAngle, show (-s + 1) / 2 = 1 - (s + 1) / 2 by ring,
    Real.smoothTransition_one_sub, mul_sub, mul_one, sin_two_pi_sub]

/-- At the time `-1/2` the twist angle has positive sine. -/
private theorem sin_twistAngle_neg_half : 0 < sin (twistAngle (-1 / 2)) := by
  refine sin_pos_of_pos_of_lt_pi (mul_pos two_pi_pos (smoothTransition.pos_of_pos (by norm_num))) ?_
  have h : smoothTransition (1 / 4 : ℝ) < 1 / 2 := by
    rw [smoothTransition, div_lt_iff₀ (smoothTransition.pos_denom _)]
    have : expNegInvGlue (1 / 4) < expNegInvGlue (1 - 1 / 4) := by
      simp only [expNegInvGlue]
      norm_num
    linarith
  norm_num [twistAngle] at h ⊢
  nlinarith [pi_pos]

/-- The axis runs with unit velocity along the first coordinate. -/
private theorem curveVelocity_axis (t : ℝ) :
    @Eq E3 (curveVelocity axisCurve univ t) !₂[1, 0, 0] :=
  curveVelocity_graph (hasDerivAt_const _ _) (hasDerivAt_const _ _)

/-- Inside the interval the second coordinate of the loop is nonzero. -/
private theorem loopY_ne_zero {t : ℝ} (ht : t ∈ Ioo (-5 : ℝ) 5) : loopY 1 t ≠ 0 := by
  simpa [loopY, closedStrand] using (closing_pos ht).ne'

/-- The splitting of three-space is injective on tangent pairs. -/
private theorem injective_tangentPairMap_planeSplit : Function.Injective
    (tangentPairMap (J := 𝓡 3) (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit) := by
  rintro ⟨p, v, w⟩ ⟨q, v', w'⟩ h
  obtain rfl : p = q := injective_splitEuclidean (congrArg Sigma.fst h)
  exact tangentPairMap_injective (injective_mfderiv_planeSplit p) h

/-- No ball oriented against the thickened plane shows the twisted web as a twist and the straight
one as a straight strand, the two agreeing outside it. -/
theorem not_isOrientedBall_twistWebs {φ : E3 → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation (-Manifold.Orientation.euclidean 2)) φ)
    (hP : ∀ i, (twistWebs i).frames ∩ pairsOver (φ '' standardBall) =
      tangentPairMap φ '' (![twist, straight] i ∩ pairsOver standardBall))
    (hO : (twistWebs 0).frames \ pairsOver (φ '' standardBall) =
      (twistWebs 1).frames \ pairsOver (φ '' standardBall)) : False := by
  set ψ : E3 → E3 := joinEuclidean ∘ φ with hψ
  have hsp : φ = planeSplit ∘ ψ := funext fun y => (split_joinEuclidean (φ y)).symm
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := contMDiff_joinEuclidean.comp hφ.1
  have hd : ∀ y, DifferentiableAt ℝ ψ y := fun y =>
    (contMDiff_iff_contDiff.1 hsm).differentiable (by simp) y
  -- the differential of `ψ` reverses the orientation of `ℝ³`
  have hps : ∀ q, MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit q :=
    fun q => contMDiff_splitEuclidean.mdifferentiableAt (by simp)
  have hdet : ∀ y, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ))) < 0 := fun y => by
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
        (thickenedOrientation (-Manifold.Orientation.euclidean 2)) φ y := hφ.2.1 y
    rcases lt_trichotomy 0 ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)))) with h | h | h
    · exfalso
      have h2 := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 h
      have h3 := Manifold.Orientation.PreservesAt.comp (preserves_splitEuclidean (ψ y)) h2
        (contMDiff_splitEuclidean.mdifferentiableAt (by simp))
        (hsm.mdifferentiableAt (by simp))
      rw [thickenedOrientation, Manifold.Orientation.neg_prod] at h1
      change (Manifold.Orientation.euclidean 3).PreservesAt _ (planeSplit ∘ ψ) y at h3
      rw [← hsp] at h3
      obtain ⟨A, hA, hA'⟩ := h1
      obtain ⟨A', hA₁, hA₁'⟩ := h3
      obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA₁ v).symm
      exact Module.Ray.ne_neg_self _ (hA₁'.symm.trans hA')
    · exfalso
      have hb := (hφ.bijective_mfderiv y).1
      have hinj : Function.Injective (fderiv ℝ ψ y) := fun v w hvw => by
        have hc := mfderiv_comp y (hps (ψ y))
          (hsm.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) (𝓡 3) ψ y)
        rw [← hsp, mfderiv_eq_fderiv] at hc
        refine hb ?_
        exact congr($hc v).trans ((congrArg
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (ψ y)) hvw).trans
            congr($hc w).symm)
      have hli := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map'
        (fderiv ℝ ψ y).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
      refine ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).1
        ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero ?_
      refine Eq.trans (congrArg _ (funext fun j => ?_)) h.symm
      simp
    · exact h
  have hT : ∀ z, tangentPairMap (J := 𝓡 3) (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) φ z =
      tangentPairMap planeSplit (tangentPairMap (J' := 𝓡 3) ψ z) := fun z => by
    clear hdet hd
    have hc := mfderiv_comp z.1 (hps (ψ z.1))
      (hsm.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) (𝓡 3) ψ z.1)
    rw [← hsp] at hc
    exact tangentPair_ext (congrFun hsp z.1) congr($hc z.2.1) congr($hc z.2.2)
  let G : Fin 2 → Set (TangentPair (𝓡 3) E3) := fun i =>
    pieceFrames (![twistCurve, axisCurve] i) ∪ pieceFrames (graphCurve (loopY 1) (flatZ 1))
  have hG : ∀ i, (twistWebs i).frames = tangentPairMap planeSplit '' G i := frames_twistWebs
  have hB : ∀ X : TangentPair (𝓡 3) E3,
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit X ∈
          pairsOver (φ '' standardBall) ↔
        X.1 ∈ ψ '' standardBall := fun X => by
    rw [hsp, image_comp]
    exact injective_splitEuclidean.mem_set_image
  have hPin : ∀ i, ∀ z ∈ ![twist, straight] i, z.1 ∈ standardBall →
      tangentPairMap (J' := 𝓡 3) ψ z ∈ G i := fun i z hz hzB => by
    have h := ((hP i).symm.le (mem_image_of_mem _ ⟨hz, hzB⟩)).1
    rw [hG, hT] at h
    exact injective_tangentPairMap_planeSplit.mem_set_image.1 h
  have hline : ∀ {s : ℝ}, s ∈ Icc (-3 : ℝ) 3 → (!₂[s, 0, 0] : E3) ∈ standardBall :=
    fun hs k => by
    fin_cases k <;> simp [abs_le, hs.1, hs.2]
  have hz1 : ∀ s, (⟨!₂[s, 0, 0], (!₂[1, 0, 0] : E3), (!₂[0, 0, 1] : E3)⟩ :
      TangentPair (𝓡 3) E3) ∈ straight := fun s => by
    rw [straight_eq]
    refine ⟨s, trivial, 1, 1, 0, one_pos, one_pos, tangentPair_ext rfl ?_ ?_⟩
    · exact (one_smul ℝ _).trans (curveVelocity_axis s) |>.symm
    · exact (congrArg₂ (fun u v : E3 => (1 : ℝ) • u + (0 : ℝ) • v) (show
        (show E3 from (axisCurve s).2) = !₂[0, 0, 1] by
          ext i; fin_cases i <;> simp [axisCurve, graphCurve, spaceCurve])
        (curveVelocity_axis s) |>.trans (by simp)).symm
  have hline_eq : ∀ {Z : TangentPair (𝓡 3) E3} {i : Fin 2} {x : ℝ}, Z ∈ G i →
      x ∈ Ioo (-5 : ℝ) 5 → Z.1 = !₂[x, 0, 0] → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        @Eq E3 Z.2.1 (a • !₂[1, 0, 0]) ∧ @Eq E3 Z.2.2
          (b • (show E3 from (![twistCurve, axisCurve] i x).2) + c • !₂[1, 0, 0]) := by
    rintro Z i x hZ hx hZ1
    have hv : @Eq E3 (curveVelocity (![twistCurve, axisCurve] i) univ x) !₂[1, 0, 0] := by
      fin_cases i
      exacts [(curveVelocity_twistCurve x).trans (curveVelocity_axis x), curveVelocity_axis x]
    rcases hZ with ⟨t, -, a, b, c, ha, hb, rfl⟩ | ⟨t, -, a, b, c, ha, hb, rfl⟩
    · have ht : t = x := by
        have := congrArg (fun p : E3 => p 0) hZ1
        fin_cases i <;> simpa [twistCurve, axisCurve, graphCurve, spaceCurve] using this
      subst ht
      exact ⟨a, b, c, ha, hb, congrArg (a • ·) hv, congrArg (fun v : E3 =>
        b • (show E3 from (![twistCurve, axisCurve] i t).2) + c • v) hv⟩
    · have h0 := congrArg (fun p : E3 => p 0) hZ1
      have h1 := congrArg (fun p : E3 => p 1) hZ1
      simp [graphCurve, spaceCurve] at h0 h1
      exact absurd (h0 ▸ h1) (loopY_ne_zero hx)
  -- the first coordinate increases along the strand
  have hmono : StrictMonoOn (fun s => ψ !₂[s, 0, 0] 0) (Icc (-3 : ℝ) 3) := by
    have hder : ∀ s, HasDerivAt (fun s => ψ !₂[s, 0, 0] 0)
        (fderiv ℝ ψ !₂[s, 0, 0] !₂[1, 0, 0] 0) s := fun s =>
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        ((hd _).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_graph (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_const s (0 : ℝ))))
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hder s).deriv]
    have h := hPin 1 _ (hz1 s) (hline (interior_subset hs))
    rcases h with ⟨t, -, a, b, c, ha, hb, e⟩ | ⟨t, -, a, b, c, ha, hb, e⟩
    · have e1 : fderiv ℝ ψ !₂[s, 0, 0] !₂[1, 0, 0] = a • (!₂[1, 0, 0] : E3) := by
        rw [← mfderiv_eq_fderiv]
        exact (congrArg (fun Z : TangentPair (𝓡 3) E3 => (show E3 from Z.2.1)) e).trans
          (congrArg (a • ·) (curveVelocity_axis t))
      simp [e1, ha]
    · obtain ⟨hg, hk⟩ := isEdgePair_loop.smooth 1
      have e1 : fderiv ℝ ψ !₂[s, 0, 0] !₂[1, 0, 0] =
          a • (!₂[1, deriv (loopY 1) t, deriv (flatZ 1) t] : E3) := by
        rw [← mfderiv_eq_fderiv]
        exact (congrArg (fun Z : TangentPair (𝓡 3) E3 => (show E3 from Z.2.1)) e).trans
          (congrArg (a • ·) (curveVelocity_graph (hg.differentiable (by simp) t).hasDerivAt
            (hk.differentiable (by simp) t).hasDerivAt))
      simp [e1, ha]
  -- a framing to one side comes from one to the other
  have key : ∀ x ∈ Ioo (-1 : ℝ) 1, sin (twistAngle x) ≠ 0 →
      ∃ s ∈ Icc (-3 : ℝ) 3, ψ !₂[s, 0, 0] 0 = x ∧
        sin (twistAngle x) * sin (twistAngle s) < 0 := by
    intro x hx hsin
    set X : TangentPair (𝓡 3) E3 := ⟨(twistCurve x).proj,
      (1 : ℝ) • curveVelocity twistCurve univ x,
      (1 : ℝ) • (twistCurve x).2 + (0 : ℝ) • curveVelocity twistCurve univ x⟩ with hX
    have hx5 : x ∈ Ioo (-5 : ℝ) 5 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hXG : X ∈ G 0 := Or.inl ⟨x, Ioo_subset_Icc_self hx5, 1, 1, 0, one_pos, one_pos, rfl⟩
    have hXB : X.1 ∈ ψ '' standardBall := by
      by_contra hn
      have h := hO.le ⟨(hG 0).symm.le (mem_image_of_mem _ hXG), fun h => hn ((hB X).1 h)⟩
      rw [hG] at h
      obtain ⟨a, b, c, -, -, -, e2⟩ :=
        hline_eq (injective_tangentPairMap_planeSplit.mem_set_image.1 h.1) hx5 rfl
      have := congrArg (fun v : E3 => v 1) e2
      refine hsin ?_
      have hv := (curveVelocity_twistCurve x).trans (curveVelocity_axis x)
      have h' : (show E3 from X.2.2) = (1 : ℝ) • (show E3 from (twistCurve x).2) +
          (0 : ℝ) • (!₂[1, 0, 0] : E3) :=
        congrArg (fun v : E3 => (1 : ℝ) • (show E3 from (twistCurve x).2) + (0 : ℝ) • v) hv
      change (show E3 from X.2.2) 1 = _ at this
      rw [h'] at this
      simpa [twistCurve, axisCurve, graphCurve, spaceCurve, twistAngle, zero_smul] using this
    obtain ⟨z, ⟨hz, hzB⟩, hzX⟩ := (hP 0).le
      ⟨(hG 0).symm.le (mem_image_of_mem _ hXG), (hB X).2 hXB⟩
    rw [hT] at hzX
    replace hzX := injective_tangentPairMap_planeSplit hzX
    simp only [Matrix.cons_val_zero, twist_eq] at hz
    obtain ⟨s, -, a, b, c, ha, hb, rfl⟩ := hz
    have hs : s ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by simpa [twistCurve] using hzB 0)
    have hp : ψ !₂[s, 0, 0] = !₂[x, 0, 0] := congrArg Sigma.fst hzX
    refine ⟨s, hs, by simp [hp], ?_⟩
    obtain ⟨a', β, γ, ha', hβ, h1, h2⟩ :=
      hline_eq (hPin 1 _ (hz1 s) (hline hs)) hx5 hp
    set L : E3 →L[ℝ] E3 := fderiv ℝ ψ !₂[s, 0, 0] with hL
    have hLm : ∀ v : E3, @Eq E3 (mfderiv (𝓡 3) (𝓡 3) ψ (twistCurve s).proj v) (L v) :=
      fun v => by
      rw [mfderiv_eq_fderiv]; rfl
    have hv : ∀ t, @Eq E3 (curveVelocity twistCurve univ t) !₂[1, 0, 0] := fun t =>
      (curveVelocity_twistCurve t).trans (curveVelocity_axis t)
    -- the images of the coordinate vectors
    have l0 : L !₂[1, 0, 0] = a' • (!₂[1, 0, 0] : E3) := ((hLm _).symm).trans h1
    have l2 : L !₂[0, 0, 1] = β • (!₂[0, 0, 1] : E3) + γ • (!₂[1, 0, 0] : E3) := by
      refine ((hLm _).symm).trans (h2.trans ?_)
      congr 2
      ext i; fin_cases i <;> simp [axisCurve, graphCurve, spaceCurve]
    have lf : L (b • (show E3 from (twistCurve s).2) + c • (!₂[1, 0, 0] : E3)) =
        (1 : ℝ) • (show E3 from (twistCurve x).2) + (0 : ℝ) • (!₂[1, 0, 0] : E3) := by
      have e := congrArg (fun Z : TangentPair (𝓡 3) E3 => (show E3 from Z.2.2)) hzX
      refine Eq.trans ?_ (e.trans (congrArg (fun v : E3 =>
        (1 : ℝ) • (show E3 from (twistCurve x).2) + (0 : ℝ) • v) (hv x)))
      exact (congrArg (fun v : E3 => L (b • (show E3 from (twistCurve s).2) + c • v))
        (hv s).symm).trans (hLm _).symm
    have hm : L !₂[0, 1, 0] 1 < 0 := by
      have hD := hdet !₂[s, 0, 0]
      have e0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = !₂[1, 0, 0] := by
        ext i; fin_cases i <;> simp
      have e1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = !₂[0, 1, 0] := by
        ext i; fin_cases i <;> simp
      have e2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = !₂[0, 0, 1] := by
        ext i; fin_cases i <;> simp
      rw [Module.Basis.det_apply, Matrix.det_fin_three] at hD
      simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, e0, e1, e2, ← hL, l0, l2] at hD
      simp at hD
      have := mul_pos ha' hβ
      nlinarith
    have hdec : (show E3 from (twistCurve s).2) =
        (-sin (twistAngle s)) • (!₂[0, 1, 0] : E3) +
          cos (twistAngle s) • (!₂[0, 0, 1] : E3) := by
      ext i; fin_cases i <;> simp [twistCurve, twistAngle]
    rw [map_add, map_smul, map_smul, hdec, map_add, map_smul, map_smul, l0, l2] at lf
    have h3 := congrArg (fun v : E3 => v 1) lf
    simp [twistCurve, twistAngle] at h3 hsin ⊢
    have hs0 : sin (2 * π * smoothTransition ((s + 1) / 2)) ≠ 0 := fun h0 => by
      rw [h0] at h3; simp at h3; exact hsin h3.symm
    rw [← h3]
    nlinarith [mul_neg_of_pos_of_neg (mul_pos hb (mul_self_pos.2 hs0)) hm]
  obtain ⟨s, hs, hsx, hs'⟩ := key (-1 / 2) (by norm_num) sin_twistAngle_neg_half.ne'
  have hn : sin (twistAngle (1 / 2)) = -sin (twistAngle (-1 / 2)) := by
    rw [← sin_twistAngle_neg]; norm_num
  obtain ⟨t, ht, htx, ht'⟩ := key (1 / 2) (by norm_num)
    (by rw [hn]; linarith [sin_twistAngle_neg_half])
  rw [hn] at ht'
  have h0 : 0 < sin (twistAngle (-1 / 2)) := sin_twistAngle_neg_half
  have hs0 : 0 < s := by
    by_contra h
    nlinarith [sin_twistAngle_nonneg (not_lt.1 h)]
  have ht0 : t < 0 := by
    by_contra h
    have := sin_twistAngle_nonneg (s := -t) (by linarith)
    rw [sin_twistAngle_neg] at this
    nlinarith
  have := hmono ht hs (ht0.trans hs0)
  simp only [hsx, htx] at this
  norm_num at this

end Skein.WebPicture

end
