/-
Corner arcs cut off no half disc.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.CornerArcs
import Canon.Bridge.Proofs.MullerBasisProof.Corners.ArchNontrivial
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Skein.CornerChartEnds
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Components
import Canon.Lemmas.Surface.EdgeGluingComponents
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph

/-!
# Corner arcs cut off no half disc

The standard curve around a boundary puncture is a corner arc if no smooth chart at a boundary point
shows it as the standard curve there. Then no topological chart does so either. For a connected
surface with an ideal triangulation this is the case for every boundary puncture. A connected
surface without one is the half plane, which has no corner arc, or the half plane without the
origin, where such a curve joins two boundary edges.

## Main results

* `Links5.not_isTrivialArc_of_connectedSpace`: the statement for connected surfaces.
* `Links5.not_isTrivialArc_of_isPuncturedBordered`: the statement for all punctured bordered
  surfaces.
-/

noncomputable section

open Set Function Skein Skein.PuncturedHalfPlane
open scoped Manifold ContDiff

universe u

namespace Links5

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] {o : Manifold.Orientation (𝓡∂ 2) W} {ψ χ : EuclideanHalfSpace 2 → W}

omit [IsManifold (𝓡∂ 2) ∞ W] in
/-- Diffeomorphisms keep charts at boundary punctures and trivial arcs. -/
theorem isCornerChart_isTrivialArc_comp {W' : Type*} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 2) W'] (Φ : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W')
    (hχ : Skein.IsCornerChart (𝓡∂ 2) χ) (ht : IsTrivialArc (𝓡∂ 2) (χ '' cornerCurve)) :
    Skein.IsCornerChart (𝓡∂ 2) (Φ ∘ χ) ∧ IsTrivialArc (𝓡∂ 2) ((Φ ∘ χ) '' cornerCurve) := by
  have hr : IsClopen (range Φ) := Φ.surjective.range_eq ▸ isClopen_univ
  have hb : ∀ x, Φ x ∈ (𝓡∂ 2).boundary W' ↔ x ∈ (𝓡∂ 2).boundary W := fun x =>
    Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) x
  refine ⟨hχ.image_summand Φ.toHomeomorph.isEmbedding hr hb, ?_⟩
  rw [image_comp]
  exact (isTrivialArc_image_iff Φ.toHomeomorph.isEmbedding hr hb _).2 ht

/-- **Corner arcs of a connected surface cut off no half disc.** -/
theorem not_isTrivialArc_of_connectedSpace [ConnectedSpace W] (hW : Surface.IsPuncturedBordered o)
    (hψ : IsOrientedCorner o ψ) (hχ : Skein.IsCornerChart (𝓡∂ 2) χ) :
    ¬IsTrivialArc (𝓡∂ 2) (χ '' cornerCurve) := by
  intro ht
  rcases hW.exists_idealTriangulation_isSmooth_or_halfPlane hχ.boundary_nonempty
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) with
    ⟨F, E, lam, hlam⟩ | ⟨Φ, hΦ⟩ | ⟨V, Φ, hV, hΦ⟩
  · have : Fact (Surface.SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
    have := lam.finite_faces
    obtain ⟨Φ, -, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
    obtain ⟨hc, h⟩ := isCornerChart_isTrivialArc_comp Φ.symm hχ ht
    rw [TwoPunctures.cornerCurve_eq_image_arch, image_image] at h
    have : Nonempty F := (Surface.IdealRealization.exists_rep (Φ.symm (χ 0))).nonempty
    exact hc.not_isTrivialArc_arch lam.side_surjective h
  · exact not_isOrientedCorner_halfPlane _ (hψ.mapEmbedding
      (IsMarkedEmbedding.of_inverse (j := Φ) (k := Φ.symm) Φ.symm_apply_apply Φ.apply_symm_apply
        Φ.contMDiff Φ.symm.contMDiff hΦ hΦ.diffeomorph_symm)
      (IsMarkedEmbedding.of_inverse (j := Φ.symm) (k := Φ) Φ.apply_symm_apply Φ.symm_apply_apply
        Φ.symm.contMDiff Φ.contMDiff hΦ.diffeomorph_symm hΦ)
      Φ.symm_apply_apply Φ.apply_symm_apply)
  · obtain rfl : V = puncturedHalfPlane := SetLike.coe_injective hV
    obtain ⟨hc, h⟩ := isCornerChart_isTrivialArc_comp Φ hχ ht
    have hm : ∀ s : ℝ, s ^ 2 = 1 → (Φ ∘ χ) (bd s) ∈ (Φ ∘ χ) '' cornerCurve ∧
        (Φ ∘ χ) (bd s) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun s hs =>
      ⟨mem_image_of_mem _ (show 4 * 0 = 1 - s ^ 2 by rw [hs]; norm_num), (hc.2.2 _ (bd_ne_zero
        (by rintro rfl; norm_num at hs))).2 rfl⟩
    refine not_pos_iff_pos_of_isClosedEmbedding hc.2.1 hc.2.2 ?_
    have h1 := hm 1 (by norm_num)
    have h2 := hm (-1) (by norm_num)
    simpa [MullerBigon.coord_re] using
      MullerBigon.re_neg_iff_of_isTrivialArc h h1.1 h2.1 h1.2 h2.2

/-- **Corner arcs cut off no half disc.** -/
theorem not_isTrivialArc_of_isPuncturedBordered (hW : Surface.IsPuncturedBordered o)
    (hψ : IsOrientedCorner o ψ) (hχ : Skein.IsCornerChart (𝓡∂ 2) χ) {x y : EuclideanHalfSpace 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ψ x = χ y) : ¬IsTrivialArc (𝓡∂ 2) (χ '' cornerCurve) := by
  set z := ψ (pt (1 / 4) 0 (by norm_num))
  let C : TopologicalSpace.Opens W :=
    ⟨connectedComponent z, (Surface.isClopen_connectedComponent z).isOpen⟩
  have hC : IsClosed (C : Set W) := (Surface.isClopen_connectedComponent z).isClosed
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨r, hr⟩ := exists_isSummand_subtypeVal o C hC ⟨z, mem_connectedComponent⟩
  have hmem : ∀ x ≠ 0, ψ x ∈ C := fun x hx =>
    (TwoPunctures.isPreconnected_compl_zero.image ψ hψ.1.continuousOn).subset_connectedComponent
      ⟨_, pt_ne_zero, rfl⟩ ⟨x, hx, rfl⟩
  obtain ⟨hψ', -⟩ := hr.isOrientedCorner_retraction_comp hψ (by
    rw [Subtype.range_coe]
    exact mem_connectedComponent)
  obtain ⟨χ', hχ', he⟩ := exists_isCornerChart_lift hr.isEmbedding hr.isClopen_range
    (fun _ => hr.mem_boundary_iff) hχ hy (by
      rw [Subtype.range_coe, ← hxy]
      exact hmem x hx)
  have h1 : bd 1 ≠ 0 := bd_ne_zero one_ne_zero
  refine fun ht => not_isTrivialArc_of_connectedSpace (hW.restrictOpens_of_isClosed C hC
    ⟨_, hmem _ h1, (hψ.2.2.2.1 _ h1).2 rfl⟩) hψ' hχ' ((isTrivialArc_image_iff hr.isEmbedding
      hr.isClopen_range (fun _ => hr.mem_boundary_iff) _).1 ?_)
  rw [← image_comp, image_congr fun x hx => he (PuncturedBoundary.ne_zero_of_mem_cornerCurve hx)]
  exact ht

end Links5
