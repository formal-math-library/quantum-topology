/-
The affine tetrahedron around the south pole and the standard orientation of the 3-sphere.
-/
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation
import Canon.Lemmas.SpineCalculus.OrientationModel
import Canon.Manifold.Orientation.Euclidean

/-!
# The tetrahedron at the south pole and the smooth orientation

The affine tetrahedron around `0`, carried to the 3-sphere by the stereographic projection,
represents the standard orientation of the smooth sphere at the south pole.  So an orientation of
the 3-sphere in local homology agrees with this tetrahedron exactly when the fundamental cycles of
the standard orientation have its class at every point.

## Main results

* `SpineCalculus.DoubledSphere.isLocalCycleAt_frameSimplex`: the tetrahedron represents
  `Manifold.sphereOrientation 3` at the south pole.
* `SpineCalculus.DoubledSphere.agreesAtSouth_iff_isFundamentalCycle`: the comparison.
-/

open AlgebraicTopology Module Set
open scoped Manifold

noncomputable section

namespace SpineCalculus.DoubledSphere

/-- The edge vectors of the affine tetrahedron around `0` are a positive basis of `ℝ³`. -/
theorem exists_basis_frame :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (k : Fin 4), (k : ℕ) = i + 1 →
        b i = frame k - frame 0) ∧
      b.orientation = (Manifold.Orientation.euclidean 3).toFun 0 := by
  let w := basisOfLinearIndependentOfCardEqFinrank linearIndependent_frame (by simp)
  have hw : ∀ i, w i = frame i.succ - frame 0 :=
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  have hor : w.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, hw]
    simp [frame]
    norm_num
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  refine ⟨w.reindex e, fun i k hk => ?_, ?_⟩
  · obtain rfl : k = (e.symm i).succ := Fin.ext (by simpa [e] using hk)
    rw [Basis.reindex_apply, hw]
  · rw [Basis.orientation_reindex, hor]
    rfl

/-- The affine tetrahedron around `0`, carried to the sphere, represents the standard orientation of
the sphere at the south pole. -/
theorem isLocalCycleAt_frameSimplex :
    Manifold.IsLocalCycleAt (Manifold.sphereOrientation 3)
      (Finsupp.single (SingularSimplex.ofMap frameSimplex) 1) south := by
  obtain ⟨b, hb, hor⟩ := exists_basis_frame
  let f : C(EuclideanSpace ℝ (Fin 3), S3) :=
    ⟨Knot.stereoInv, Knot.isOpenEmbedding_stereoInv.continuous⟩
  have hid : extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) = PartialEquiv.refl _ :=
    extChartAt_model_space_eq_id _ _
  have hc : ContinuousOn (fun q => f ((extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).symm q))
      univ := by
    rw [hid]
    exact f.continuous.continuousOn
  have h := Manifold.isLocalCycleAt_single_affineSimplexOn_comp (I := 𝓡 3) (I' := 𝓡 3)
    (o := Manifold.Orientation.euclidean 3) (o' := Manifold.sphereOrientation 3)
    (n := 3) finrank_euclideanSpace_fin (x := (0 : EuclideanSpace ℝ (Fin 3))) f
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)) (Knot.preserves_stereoInv 0)
    (D := univ) Filter.univ_mem hc
    (fun q _ hq => by
      rw [hid] at hq ⊢
      exact Knot.stereoInv_injective hq)
    frame (fun _ => mem_univ _) stdSimplex.barycenter (fun k => by
      change 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 k
      rw [barycenter_val]; norm_num)
    (by rw [hid]; exact (affine_frame_eq_zero_iff _).2 rfl) b hb 1 (.inl ⟨hor, rfl⟩)
  have e : affineSimplexOn hc frame (fun _ => mem_univ _) = SingularSimplex.ofMap frameSimplex :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => by
      rw [frameSimplex_eq]
      simp only [ContinuousMap.coe_mk, hid]
      rfl)
  rw [e] at h
  exact h

/-- An orientation of the 3-sphere in local homology agrees at the south pole with the affine
tetrahedron exactly when it is at every point the class of the fundamental cycles of the standard
orientation of the smooth sphere. -/
theorem agreesAtSouth_iff_isFundamentalCycle (μ : TopManifold.ROrientation ℤ 3 S3) :
    AgreesAtSouth μ ↔ ∀ z : singularChain S3 3,
      Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) z →
        ∀ x : S3, relChainClass ({x}ᶜ : Set S3) 3 z = (μ.toFun x).val := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hint : ∀ x : S3, (𝓡 3).IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  rw [AgreesAtSouth, ofSimplex_univ_eq_relChainClass]
  refine ⟨fun h z hz x => ?_, fun h => ?_⟩
  · obtain ⟨o, ho⟩ := exists_orientation_of_rOrientation (I := 𝓡 3) hn (by norm_num) μ
    have := Manifold.connectedSpace_sphere 3
    obtain rfl | rfl := o.eq_or_eq_neg (Manifold.sphereOrientation 3)
    · exact (ho x).2 z (hz.2.2 x (hint x))
    · refine absurd ?_ (ho south).1
      have h' := (ho south).2 _ (isLocalCycleAt_frameSimplex.neg_of_toFun_eq_neg rfl)
      have hb := Published3.singularChainBoundary_mem_of_isLocalCycleAt hn
        isLocalCycleAt_frameSimplex
      rwa [← neg_one_zsmul, relChainClass_zsmul hb, neg_one_zsmul, h] at h'
  · obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
      (Manifold.sphereOrientation 3) hn
    rw [← h z hz south]
    exact Published3.relChainClass_eq_of_isLocalCycleAt hn (hint south)
      isLocalCycleAt_frameSimplex (hz.2.2 south (hint south))

end SpineCalculus.DoubledSphere
