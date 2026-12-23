/-
The chart of the box given by an oriented chart of the thickened strip.
-/
import Canon.Lemmas.Skein.BigonRules.CollarPt
import Canon.Lemmas.Skein.BigonRules.Picture
import Canon.Lemmas.Skein.BallSign

/-!
# The chart of the box given by an oriented chart of the thickened strip

An oriented coordinate ball `φ` of the thickened strip `([0, 1] × ℝ) × ℝ` of the bigon gives the
map `Skein.Bigon.boxChart φ` of `ℝ × ℝ × ℝ` to the box: `φ`, then the squeeze onto the middle
third, then the map to the box.

## Main results

* `Skein.Bigon.preserves_ofCoords3_thickCoord`: the three coordinates of the thickened strip
  carry its orientation to the standard orientation of `ℝ³`; hence
  `Skein.Bigon.isOrientedBall_ofCoords3_thickCoord_comp`: an oriented coordinate ball of the
  thickened strip is, in the three coordinates, an oriented coordinate ball of `ℝ³`.
* `Skein.Bigon.exists_ball_margin`, `Skein.Bigon.isClosed_image_standardBall`: the image of the
  ball of an oriented chart is closed and keeps a distance from the two walls.
* `Skein.Bigon.image_boxChart_pictureCube`: the image of the cube of the pictures under the chart
  of the box is the image of the ball.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

open Knot (coords3 coords3_apply)
open GaussLinking

/-! ### Orientation in coordinates -/

/-- The three coordinates of the thickened strip, with values in Euclidean space, are smooth. -/
theorem contMDiff_ofCoords3_thickCoord :
    ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => ofCoords3 (thickCoord q)) :=
  ofCoords3.contDiff.contMDiff.comp contMDiff_thickCoord

/-- The chart of the interval at a point below `1` is the coordinate. -/
private theorem val_eq_chart_left {s : Icc (0 : ℝ) 1} (hs : (s : ℝ) < 1) (z : Icc (0 : ℝ) 1) :
    (z : ℝ) = 1 * (extChartAt (𝓡∂ 1) s z) 0 + 0 := by
  have hc : chartAt (EuclideanHalfSpace 1) s = IccLeftChart 0 1 := by
    exact if_pos hs
  have h : (extChartAt (𝓡∂ 1) s z) 0 = (chartAt (EuclideanHalfSpace 1) s z).val 0 := rfl
  have hz : (IccLeftChart 0 1 z).val 0 = (z : ℝ) - 0 := by
    rfl
  rw [h, hc, hz]
  ring

/-- The chart of the interval at `1` is one minus the coordinate. -/
private theorem val_eq_chart_right {s : Icc (0 : ℝ) 1} (hs : ¬ (s : ℝ) < 1)
    (z : Icc (0 : ℝ) 1) :
    (z : ℝ) = (-1) * (extChartAt (𝓡∂ 1) s z) 0 + 1 := by
  have hc : chartAt (EuclideanHalfSpace 1) s = IccRightChart 0 1 := by
    exact if_neg hs
  have h : (extChartAt (𝓡∂ 1) s z) 0 = (chartAt (EuclideanHalfSpace 1) s z).val 0 := rfl
  have hz : (IccRightChart 0 1 z).val 0 = 1 - (z : ℝ) := by
    rfl
  rw [h, hc, hz]
  ring

/-- The derivative of the inclusion of the interval, read in a chart in which the inclusion is
affine. -/
private theorem deriv_val_of_chart {s : Icc (0 : ℝ) 1} {a b : ℝ}
    (h : ∀ z : Icc (0 : ℝ) 1, (z : ℝ) = a * (extChartAt (𝓡∂ 1) s z) 0 + b)
    (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (hL : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s L) :
    L ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0) = a := by
  obtain ⟨g, hgw⟩ : ∃ g : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, ∀ w, g w = a * w 0 :=
    ⟨a • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ), fun w => by
      rfl⟩
  have hw : ∀ w ∈ (extChartAt (𝓡∂ 1) s).target,
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) s (Subtype.val : Icc (0 : ℝ) 1 → ℝ) w = g w + b := by
    intro w hw
    have h1 := h ((extChartAt (𝓡∂ 1) s).symm w)
    rw [(extChartAt (𝓡∂ 1) s).right_inv hw] at h1
    rw [hgw]
    exact h1
  have hg : HasFDerivWithinAt (fun w => g w + b) g (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) s s) :=
    (g.hasFDerivAt.add_const b).hasFDerivWithinAt
  have hm : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s g := by
    refine ⟨continuous_subtype_val.continuousAt, hg.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) s] with w h' using hw w h'
    · exact hw _ (mem_extChartAt_target (I := 𝓡∂ 1) s)
  have he : L = g := hL.mfderiv.symm.trans hm.mfderiv
  rw [he, hgw, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  simp

/-- A linear equivalence of a line with `ℝ` carries the orientation with the sign of the
equivalence to the standard one. -/
private theorem orientation_map_of_sign {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (b : Module.Basis (Fin 1) ℝ V) (hE : 1 = n) (hn : n = m) (h1 : 1 = m)
    {c : Prop} {_ : Decidable c} {o : _root_.Orientation ℝ V (Fin n)}
    (ho : o = (b.reindex (finCongr hE)).orientation) (e : V ≃ₗ[ℝ] ℝ)
    (hp : c → 0 < e (b 0)) (hm : ¬ c → e (b 0) < 0) :
    _root_.Orientation.reindex ℝ ℝ (finCongr hn)
        (_root_.Orientation.map (Fin n) e (if c then o else -o)) =
      ((Module.Basis.singleton (Fin 1) ℝ).reindex (finCongr h1)).orientation := by
  subst hE
  subst hn
  subst ho
  have hr : ∀ h : (1 : ℕ) = 1, finCongr h = Equiv.refl (Fin 1) := fun _ =>
    Equiv.ext fun _ => Subsingleton.elim _ _
  simp only [hr, Module.Basis.reindex_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  have hd : (Module.Basis.singleton (Fin 1) ℝ).det (b.map e) = e (b 0) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply,
      Module.Basis.singleton_repr, Module.Basis.map_apply]
  by_cases hc : c
  · rw [if_pos hc, ← Module.Basis.orientation_map]
    exact ((Module.Basis.orientation_eq_iff_det_pos (Module.Basis.singleton (Fin 1) ℝ)
      (b.map e)).2 (by rw [hd]; exact hp hc)).symm
  · rw [if_neg hc, _root_.Orientation.map_neg, ← Module.Basis.orientation_map]
    rcases (b.map e).orientation_eq_or_eq_neg
      (Module.Basis.singleton (Fin 1) ℝ).orientation with h | h
    · have h2 := (Module.Basis.orientation_eq_iff_det_pos (Module.Basis.singleton (Fin 1) ℝ)
        (b.map e)).1 h
      rw [hd] at h2
      exact absurd h2 (not_lt.2 (hm hc).le)
    · exact h.symm

/-- The orientation of the model line is that of the standard basis. -/
private theorem line_eq (hE : 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :
    Manifold.Orientation.line =
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr hE)).orientation := by
  unfold Manifold.Orientation.line
  rfl

/-- The three coordinates of the thickened strip preserve orientation: they carry the orientation
of the thickened strip, strip first and heights upwards, to the standard orientation of `ℝ³`. -/
theorem preserves_ofCoords3_thickCoord :
    (thickenedOrientation orientation).Preserves (Manifold.Orientation.euclidean 3)
      (fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => ofCoords3 (thickCoord q)) := by
  intro q
  have hval : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero
  have h1 : orientation.Preserves (Manifold3.realLine.prod Manifold3.realLine)
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap
      (fun s => by
        have hs : Function.Surjective
            (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s).toLinearMap := by
          intro r
          refine ⟨(show ℝ from r) • (1 : TangentSpace (𝓡∂ 1) s), ?_⟩
          refine (LinearMap.map_smul _ _ _).trans ?_
          exact (congrArg (fun t : ℝ => (show ℝ from r) * t)
            (mfderiv_subtypeVal_Icc_one s)).trans (mul_one (show ℝ from r))
        haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ 1) s) :=
          inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
        haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) (s : ℝ)) :=
          inferInstanceAs (FiniteDimensional ℝ ℝ)
        have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 1) s) =
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (s : ℝ)) :=
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).trans (Module.finrank_self ℝ).symm
        have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hs
        unfold Manifold.Orientation.PreservesAt
        refine ⟨LinearEquiv.ofBijective _ ⟨hi, hs⟩, fun _ => rfl, ?_⟩
        simp [Manifold.Orientation.icc, Manifold.Orientation.ofModel, Manifold3.realLine]
        have hE : 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm
        refine orientation_map_of_sign (V := EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis hE hfin (Module.finrank_self ℝ).symm
          (line_eq hE) _ ?_ ?_
        · intro h
          have h' : (s : ℝ) < 1 := by
            exact h
          have hd := deriv_val_of_chart (val_eq_chart_left h') _ (hval s).hasMFDerivAt
          exact lt_of_lt_of_eq one_pos hd.symm
        · intro h
          have h' : ¬ (s : ℝ) < 1 := by
            exact h
          have hd := deriv_val_of_chart (val_eq_chart_right h') _ (hval s).hasMFDerivAt
          exact lt_of_eq_of_lt hd (neg_lt_zero.2 one_pos))
      (fun t => Manifold.Orientation.preservesAt_id _ t) hval mdifferentiable_id
  have h1d : MDifferentiable ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (id : ℝ → ℝ)) := fun z =>
    (hval _).prodMap' mdifferentiableAt_id
  have h2 := preserves_prodMap_realLine h1 h1d
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (g := fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) (preserves_splitPlane _) ?_
    (hasMFDerivAt_splitPlane _).mdifferentiableAt
    ((contMDiff_ofCoords3_thickCoord.mdifferentiable (by simp)) q)
  have he : ((fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) ∘
      fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => ofCoords3 (thickCoord q)) =
      Prod.map (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (id : ℝ → ℝ)) (id : ℝ → ℝ) := by
    funext q
    simp [ofCoords3_apply, thickCoord]
    rfl
  rw [he]
  exact h2 q

/-- An oriented coordinate ball of the thickened strip is, in the three coordinates, an oriented
coordinate ball of `ℝ³`. -/
theorem isOrientedBall_ofCoords3_thickCoord_comp
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (fun p => ofCoords3 (thickCoord (φ p))) :=
  hφ.comp contMDiff_ofCoords3_thickCoord
    (fun p q h => thickCoord_injective (by simpa using congrArg coords3 h))
    preserves_ofCoords3_thickCoord

/-! ### The ball of an oriented chart and its image in the box -/

/-- The standard ball is compact. -/
private theorem isCompact_stdBall : IsCompact standardBall := by
  have h : IsCompact (Set.pi univ fun _ : Fin 3 => Icc (-3 : ℝ) 3) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have he : standardBall = (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
      (Set.pi univ fun _ : Fin 3 => Icc (-3 : ℝ) 3) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨EuclideanSpace.equiv (Fin 3) ℝ x, fun k _ => ?_,
        ContinuousLinearEquiv.symm_apply_apply _ x⟩
      exact Set.mem_Icc.2 (abs_le.1 (hx k))
    · rintro _ ⟨y, hy, rfl⟩
      intro k
      exact abs_le.2 (Set.mem_Icc.1 (hy k trivial))
  rw [he]
  exact h.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

/-- An oriented chart of the thickened strip does not meet the two walls. -/
private theorem mem_Ioo_of_isOrientedBall
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < ((φ x).1.1 : ℝ) ∧ ((φ x).1.1 : ℝ) < 1 := by
  have hb := isOrientedBall_ofCoords3_thickCoord_comp hφ
  have hd : DifferentiableAt ℝ (fun p => ofCoords3 (thickCoord (φ p))) x :=
    (hb.1.contDiff.differentiable (by simp)) x
  have hsurj : Function.Surjective (fderiv ℝ (fun p => ofCoords3 (thickCoord (φ p))) x) := by
    rw [← mfderiv_eq_fderiv]
    have h := hb.2.1 x
    unfold Manifold.Orientation.PreservesAt at h
    obtain ⟨e, he, -⟩ := h
    intro w
    obtain ⟨v, hv⟩ := e.surjective w
    exact ⟨v, (he v).symm.trans hv⟩
  have h0 : ∀ p, ofCoords3 (thickCoord (φ p)) 0 = ((φ p).1.1 : ℝ) := fun p => by
    simp [ofCoords3_apply, thickCoord]
  have hext : ¬ IsLocalExtr (fun p => ((φ p).1.1 : ℝ)) x := by
    intro h
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 0 1)
    have hg : HasFDerivAt (fun p => ((φ p).1.1 : ℝ))
        ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ (fun p => ofCoords3 (thickCoord (φ p))) x)) x :=
      ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
          hd.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => (h0 p).symm)
    have h1 : (fderiv ℝ (fun p => ofCoords3 (thickCoord (φ p))) x v) 0 = 0 :=
      DFunLike.congr_fun (h.hasFDerivAt_eq_zero hg) v
    rw [hv] at h1
    simp at h1
  have h01 := (φ x).1.1.2
  exact ⟨lt_of_le_of_ne h01.1 fun h => hext (Or.inl (Filter.Eventually.of_forall fun p =>
      h.symm.le.trans (φ p).1.1.2.1)),
    lt_of_le_of_ne h01.2 fun h => hext (Or.inr (Filter.Eventually.of_forall fun p =>
      (φ p).1.1.2.2.trans h.symm.le))⟩

/-- The image of the ball of an oriented chart of the thickened strip keeps a distance from the
two walls. -/
theorem exists_ball_margin {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧
      ∀ p ∈ φ '' standardBall, ξ ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) ≤ 1 - ξ := by
  have hK : IsCompact (φ '' standardBall) := isCompact_stdBall.image hφ.1.continuous
  have hne : (φ '' standardBall).Nonempty :=
    ⟨φ 0, 0, fun k => by simp, rfl⟩
  have hf : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hint : ∀ p ∈ φ '' standardBall, 0 < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact mem_Ioo_of_isOrientedBall hφ x
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne hf.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  refine ⟨min (min (a.1.1 : ℝ) (1 - (b.1.1 : ℝ))) (1 / 4), ?_, ?_, fun p hp => ⟨?_, ?_⟩⟩
  · exact lt_min (lt_min (hint a ha).1 (by linarith [(hint b hb).2])) (by norm_num)
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hamin hp)
  · have h1 : (p.1.1 : ℝ) ≤ (b.1.1 : ℝ) := hbmax hp
    have h2 : min (min (a.1.1 : ℝ) (1 - (b.1.1 : ℝ))) (1 / 4) ≤ 1 - (b.1.1 : ℝ) :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith

/-- The image of the ball of an oriented chart is closed. -/
theorem isClosed_image_standardBall {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ) :
    IsClosed (φ '' standardBall) :=
  (isCompact_stdBall.image hφ.1.continuous).isClosed

/-- The point of `ℝ³` with coordinates in the cube of the pictures lies in the standard ball. -/
theorem mem_standardBall_of_mem_pictureCube {p : ℝ × ℝ × ℝ}
    (hp : p ∈ FramedTangleB.pictureCube) :
    (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
  (mem_standardBall_iff !₂[p.1, p.2.1, p.2.2]).2 hp

/-- The image of the cube under the chart of the box is the image of the ball. -/
theorem image_boxChart_pictureCube (φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    boxChart φ '' FramedTangleB.pictureCube = boxMap '' (collarPt '' (φ '' standardBall)) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨collarPt (φ !₂[p.1, p.2.1, p.2.2]), ⟨φ !₂[p.1, p.2.1, p.2.2],
      ⟨_, mem_standardBall_of_mem_pictureCube hp, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(x 0, x 1, x 2), (mem_standardBall_iff x).1 hx, ?_⟩
    have h : (!₂[x 0, x 1, x 2] : EuclideanSpace ℝ (Fin 3)) = x := by
      ext k
      fin_cases k <;> rfl
    simp only [boxChart, pt3]
    rw [h]

end Skein.Bigon

end
