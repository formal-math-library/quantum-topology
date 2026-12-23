import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.SwapOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Manifold.MappingTorus

/-!
# Tubes along the line in a mapping torus

In a mapping torus the line followed by a positive disc of the surface has the orientation of the
surface followed by the line. So a map of the open solid torus is an oriented tube as soon as it
is injective and is near each point, in the coordinates of the cover, the line and such a disc
after a change of coordinates with positive Jacobian.

## Main results

* `Canon.IsMappingTorusProjection.isOrientedTube`;
* `Canon.det_pos_of_apply_zero_prod`: the Jacobians that occur.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon

/-- A linear map of `ℝ × ℂ` which keeps the plane, or keeps the coordinate of the plane, has
positive determinant when it does so positively. -/
theorem det_pos_of_apply_zero_prod {L : ℝ × ℂ →L[ℝ] ℝ × ℂ} {A : ℂ →L[ℝ] ℂ}
    (hA : ∀ u, (L (0, u)).2 = A u) (hpos : 0 < A.det) (hc : 0 < (L (1, 0)).1)
    (h : (∀ u, (L (0, u)).1 = 0) ∨ (L (1, 0)).2 = 0) : 0 < L.det := by
  let b := (Basis.singleton Unit ℝ).prod Complex.basisOneI
  have hdet : L.det = (L (1, 0)).1 * A.det := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix Complex.basisOneI]
    rcases h with h | h
    · have : LinearMap.toMatrix b b L.toLinearMap =
          Matrix.fromBlocks (Matrix.of fun _ _ => (L (1, 0)).1) 0
            (Matrix.of fun i _ => Complex.basisOneI.repr (L (1, 0)).2 i)
            (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A.toLinearMap) := by
        ext (i | i) (j | j) <;> simp [b, LinearMap.toMatrix_apply, h, hA]
      rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique (n := Unit)]
      rfl
    · have : LinearMap.toMatrix b b L.toLinearMap =
          Matrix.fromBlocks (Matrix.of fun _ _ => (L (1, 0)).1)
            (Matrix.of fun _ j => (L (0, Complex.basisOneI j)).1) 0
            (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A.toLinearMap) := by
        ext (i | i) (j | j) <;> simp [b, LinearMap.toMatrix_apply, h, hA]
      rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (n := Unit)]
      rfl
  rw [hdet]
  exact mul_pos hc hpos

/-- Space as the line followed by the plane keeps the standard orientations. -/
private theorem preservesOrientation_linePlane :
    PreservesOrientation ((UnknotTube.splitEquiv.trans
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
          Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv)).toLinearEquiv.toLinearMap)
      (euclideanOrientation 3) (prodOrientation realOrientation (euclideanOrientation 2)) := by
  set e := UnknotTube.splitEquiv.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv) with he
  refine preservesOrientation_of_isPositiveFrame e.bijective
    (isPositiveFrame_orientation_self _) (by simp [finrank_prod]) ?_
  have hf : frameMap e.toLinearEquiv.toLinearMap (by simp [finrank_prod])
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)) =
      prodFrame ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
          (finCongr finrank_euclideanSpace_fin.symm)) := by
    funext k
    obtain ⟨s, rfl⟩ := (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).surjective k
    rcases s with s | s
    · obtain ⟨s, rfl⟩ := (finCongr (finrank_self ℝ).symm).surjective s
      fin_cases s
      refine Prod.ext ?_ (PiLp.ext fun i => ?_) <;> [skip; fin_cases i] <;>
        simp [frameMap, prodFrame, he, UnknotTube.splitEquiv, prodFrameEquiv, finSumFinEquiv,
          Fin.ext_iff]
    · obtain ⟨s, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective s
      fin_cases s <;> refine Prod.ext ?_ (PiLp.ext fun i => ?_) <;>
        [skip; fin_cases i; skip; fin_cases i] <;>
        simp [frameMap, prodFrame, he, UnknotTube.splitEquiv, prodFrameEquiv, finSumFinEquiv,
          Fin.ext_iff]
  rw [hf]
  exact (isPositiveFrame_prodOrientation_iff _ _ _ _).2
    (.inl ⟨isPositiveFrame_orientation_self _, isPositiveFrame_orientation_self _⟩)

variable {S : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 3}
  {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier} {π : S.carrier × ℝ → M.carrier}

/-- The line, turned to be first, and a disc of the surface, as a local diffeomorphism. -/
theorem IsMappingTorusProjection.isLocalDiffeomorph_disc (hπ : IsMappingTorusProjection f π)
    {φ : ℂ → S.carrier} (hφ : IsPositiveDiscChart S φ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℂ => π (φ q.2, q.1) := fun q => by
  let σ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ ℂ × ℝ :=
    { toEquiv := Equiv.prodComm ℝ ℂ
      contMDiff_toFun := contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff
      contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst }
  exact ((σ.isLocalDiffeomorph q).comp _ _ ((hφ.isLocalDiffeomorph q.2).prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1))).comp _ _ (hπ.2.1 _)

/-- In space the line and a positive disc of the surface are positive in the mapping torus. -/
theorem IsMappingTorusProjection.preservesOrientationAt_disc (hπ : IsMappingTorusProjection f π)
    {φ : ℂ → S.carrier} (hφ : IsPositiveDiscChart S φ) (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) M.orientation
      (fun w => π (φ (UnknotTube.splitEquiv w).2, (UnknotTube.splitEquiv w).1)) v := by
  let J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ((UnknotTube.splitEquiv.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv)).trans
        (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin 2))) :)
  have hJd : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) J v J := by
    have h₁ := ((ContinuousLinearMap.fst ℝ _ ℝ).comp J).hasFDerivAt (x := v)
    have h₂ := ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      J).hasFDerivAt (x := v)
    exact h₁.hasMFDerivAt.prodMk h₂.hasMFDerivAt
  have hJ : PreservesOrientationAt (standardOrientation 3)
      ((standardOrientation 2).prod ManifoldOrientation.real) J v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) J v = J from hJd.mfderiv]
    exact preservesOrientation_linePlane.comp (preservesOrientation_prodComm_line_plane
      (finrank_self ℝ) finrank_euclideanSpace_fin _ _)
  have hφd : MDifferentiable (𝓡 2) (𝓡 2) (φ ∘ Complex.orthonormalBasisOneI.repr.symm) :=
    (hφ.contMDiff.comp
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff
      ).mdifferentiable (by simp)
  have hP := IsOrientationPreserving.prodMap (g := (id : ℝ → ℝ)) hφ.isOrientationPreserving
    (isOrientationPreserving_id ManifoldOrientation.real) hφd mdifferentiable_id
  have hπd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) π :=
    hπ.2.1.contMDiff.mdifferentiable (by simp)
  have hPd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (φ ∘ Complex.orthonormalBasisOneI.repr.symm) (id : ℝ → ℝ)) :=
    hφd.prodMap (mdifferentiable_id (I := 𝓘(ℝ, ℝ)))
  refine ((PreservesOrientationAt.comp (hπ.2.2.1 _) (hP _) (hπd _) (hPd _)).comp hJ
    ((hπd _).comp _ (hPd _)) hJd.mdifferentiableAt).congr (Eventually.of_forall fun w => ?_)
  simp [J]

/-- An injective map of the open solid torus which is near each point the line and a positive disc
of the surface, after a change of coordinates with positive Jacobian, is an oriented tube. -/
theorem IsMappingTorusProjection.isOrientedTube (hπ : IsMappingTorusProjection f π)
    {τ : Circle × ℂ → M.carrier} (hinj : Injective τ)
    (h : ∀ p : ℝ × ℂ, ∃ (φ : ℂ → S.carrier) (L : ℝ × ℂ → ℝ × ℂ), IsPositiveDiscChart S φ ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ L q) ∧ 0 < (fderiv ℝ L p).det ∧
        τ ∘ SolidTorus.cover =ᶠ[𝓝 p] fun q => π (φ (L q).2, (L q).1)) :
    IsOrientedTube M.orientation (range fun z : Circle => τ (z, 0)) τ := by
  have hcover : ∀ p : ℝ × ℂ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ SolidTorus.cover p := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem SolidTorus.contMDiff_cover.contMDiffOn
      (SolidTorus.bijective_differential_cover p)
  have hloc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ := fun x => by
    obtain ⟨p, rfl⟩ := SolidTorus.surjective_cover x
    obtain ⟨φ, L, hφ, hL, hdet, he⟩ := h p
    obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hL
    have hL' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ L p := by
      refine isLocalDiffeomorphAt_of_bijective_mfderiv hO
        (fun q hq => (show ContDiffAt ℝ ∞ L q from hOU hq).contMDiffAt.contMDiffWithinAt) hpO ?_
      rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero (fderiv ℝ L p).toLinearMap hdet.ne').bijective
    exact (hcover p).of_comp_right
      ((hL'.comp _ _ (hπ.isLocalDiffeomorph_disc hφ _)).congr_of_eventuallyEq he)
  refine ⟨.of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj hloc.isOpenMap, hloc,
    rfl, fun v => ?_⟩
  set p := UnknotTube.splitEquiv v
  obtain ⟨φ, L, hφ, hL, hdet, he⟩ := h p
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    UnknotTube.splitEquiv.symm ∘ L ∘ UnknotTube.splitEquiv
  have hK : HasFDerivAt K ((UnknotTube.splitEquiv.symm : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      ((fderiv ℝ L p).comp (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ))) v :=
    UnknotTube.splitEquiv.symm.hasFDerivAt.comp v
      ((hL.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp v
        UnknotTube.splitEquiv.hasFDerivAt)
  have hKp : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) K v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) K v = _ from hK.hasMFDerivAt.mfderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 (hdet.trans_eq ?_)
    exact (LinearMap.det_conj (fderiv ℝ L p).toLinearMap
      UnknotTube.splitEquiv.toLinearEquiv.symm).symm
  have hd : ∀ w, MDifferentiableAt (𝓡 3) (𝓡 3)
      (fun w => π (φ (UnknotTube.splitEquiv w).2, (UnknotTube.splitEquiv w).1)) w := fun w =>
    ((hπ.isLocalDiffeomorph_disc hφ _).mdifferentiableAt (by simp)).comp w
      (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ
        ).differentiableAt.mdifferentiableAt
  have hv : PreservesOrientationAt (standardOrientation 3) M.orientation
      (τ ∘ solidTorusCoord) v := by
    refine ((hπ.preservesOrientationAt_disc hφ _).comp hKp (hd _)
      hK.differentiableAt.mdifferentiableAt).congr ?_
    filter_upwards [UnknotTube.splitEquiv.continuous.continuousAt.eventually he] with w hw
    show τ (SolidTorus.cover (UnknotTube.splitEquiv w)) = _
    simpa [K] using hw
  obtain ⟨hfr, hfv⟩ := hv
  refine ⟨hfr.trans finrank_euclideanSpace_fin, (hfv fun i =>
    EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_⟩
  show IsPositiveFrame (euclideanOrientation 3) _
  convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
  all_goals first | rfl | (funext i; simp)

end Canon

end
