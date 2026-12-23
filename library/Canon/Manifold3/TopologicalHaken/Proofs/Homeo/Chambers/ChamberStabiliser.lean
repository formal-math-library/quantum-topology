/-
The stabilisers of the vertices of a tree of chambers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Chamber
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberTree
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces

/-!
# The stabilisers of the vertices of a tree of chambers

In a tree of chambers over a manifold with injective boundary what fixes the vertex of the copy
of a piece is the mirror group of the regions of the piece, as the surface is injective and paths
of the seam that push into it push into its rims.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.isPi1Injective_piece`: the pieces are injective.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_chamberHom`: the group of a chamber.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_chamber_at`: a chamber at every vertex.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers.ChamberTree

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] {D : Doubling X M} {a₀ : D.seam} {W : Type}
  [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} (R : ChamberTree D a₀ T)

omit [PathConnectedSpace X] in
include R in
/-- The pieces of a tree of chambers are injective on fundamental groups. -/
theorem isPi1Injective_piece (x : X) : IsPi1Injective (piece R.cut x) :=
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  NormalSurfaces.TorusUniqueness.isPi1Injective_piece_of_collar R.cut.isCompact
    R.isPi1Injective R.cut.isOpenEmbedding R.cut.collar_zero x

/-- **The group of a chamber of a tree of chambers.** -/
theorem exists_chamberHom {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    {x : X} (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) {ι : Type*}
    (a : ι → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
    (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
    (ha : ∀ s, ∃! j, Joined (a j) s) :
    ∃ Φ : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) →*
        D.FlipGroup a₀,
      Injective Φ ∧
      Φ.range = stabilizer (D.FlipGroup a₀)
        (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
          Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))) ∧
      (∀ g, Φ (MirrorGroup.incl _ g) = SemidirectProduct.inl
        (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g))) ∧
      (∀ j, Φ (MirrorGroup.mirror _ j) = SemidirectProduct.inl (D.crossing a₀
        (a := seamPoint a j) (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map
          (D.copy false))) * D.flipElem a₀) ∧
      SemidirectProduct.rightHom.comp Φ = MirrorGroup.parity _ := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 X :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have : LocallyPathConnectedSpace D.seam := by
    rw [hseam]
    exact (hM.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  refine Chambers.exists_chamberHom hx γ a δ R.collar_mem_seam hC₀ R.region_smul R.region_flip
    R.bijective.1 (hseam ▸ hbinj) (R.isPi1Injective_piece x) (fun u v d w hw h => ?_) ha
  obtain ⟨r, hr, hrs, hrw⟩ := R.rim_path (d.map continuous_subtype_val) (fun t => (d t).2) w hw h
  refine ⟨⟨⟨fun t => ⟨r t, hrs t⟩, by fun_prop⟩, Subtype.ext r.source, Subtype.ext r.target⟩,
    hr, ?_⟩
  convert hrw using 1
  exact Path.ext rfl

omit [CompactSpace X] [PathConnectedSpace X] [IsManifold (𝓡∂ 3) ∞ X] in
/-- A piece has a path to each of its points. -/
theorem joined_pieceBase {C : TwoSidedCut X} {x : X} (hx : x ∈ cutSet C.collar)
    (z : ↥(piece C x)) : Joined z (pieceBase hx) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  have hz : (z : X) ∈ cutSet C.collar := connectedComponentIn_subset _ _ z.2
  have hsub : piece C x ⊆ connectedComponentIn C.surfaceᶜ x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset _ _).trans (cutSet_subset_compl C))
  have hU := C.isCompact.isClosed.isOpen_compl.connectedComponentIn (x := x)
  have hj : JoinedIn (connectedComponentIn C.surfaceᶜ x) (z : X) x :=
    (hU.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2
      (cutSet_subset_compl C hx))).joinedIn z (hsub z.2) x
        (mem_connectedComponentIn (cutSet_subset_compl C hx))
  obtain ⟨η, hη, -⟩ := exists_pushed C hj.somePath
    (fun t => connectedComponentIn_subset _ _ (hj.somePath_mem t)) hz hx
  have hm := mem_piece_of_path z.2 η hη
  exact ⟨⟨⟨fun t => ⟨η t, hm t⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩⟩

include R in
/-- **A chamber at every vertex.**  What fixes a vertex is the mirror group of the regions of a
piece, carried by the element that takes the vertex of the copy of the piece to the vertex. -/
theorem exists_chamber_at {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (w : W) :
    ∃ (x : X) (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) (k : D.FlipGroup a₀)
      (ι : Type) (a : ι → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
      (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
      (e : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) ≃*
        stabilizer (D.FlipGroup a₀) w),
      k • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = w ∧
      (∀ s, ∃! j, Joined (a j) s) ∧
      (∀ z, SemidirectProduct.rightHom (e z : D.FlipGroup a₀) = MirrorGroup.parity _ z) ∧
      (∀ g, (e (MirrorGroup.incl _ g) : D.FlipGroup a₀) = k * SemidirectProduct.inl
        (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g)) * k⁻¹) ∧
      ∀ j, (e (MirrorGroup.mirror _ j) : D.FlipGroup a₀) =
        k * (SemidirectProduct.inl (D.crossing a₀ (a := seamPoint a j)
          (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map (D.copy false))) *
            D.flipElem a₀) * k⁻¹ := by
  obtain ⟨x, hx, γ, k, rfl⟩ := R.exists_rep w
  let a : ZerothHomotopy (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)) →
      (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)) := _root_.Quotient.out
  let δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx) := fun j =>
    (joined_pieceBase hx _).somePath
  have ha : ∀ s, ∃! j, Joined (a j) s := fun s =>
    ⟨_root_.Quotient.mk _ s, @_root_.Quotient.mk_out _ (pathSetoid _) s, fun i hi =>
      (_root_.Quotient.out_eq i).symm.trans (_root_.Quotient.sound hi)⟩
  obtain ⟨Φ, hΦ, hrange, hincl, hmir, hpar⟩ :=
    R.exists_chamberHom hC₀ hseam hbinj hx γ a δ ha
  let Ψ := (MulAut.conj k).toMonoidHom.comp Φ
  have hΨ : Injective Ψ := (MulAut.conj k).injective.comp hΦ
  set v := R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
    Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))
  have hΨr : Ψ.range = stabilizer (D.FlipGroup a₀) (k • v) := by
    rw [MonoidHom.range_comp, hrange, stabilizer_smul_eq_stabilizer_map_conj]
  refine ⟨x, hx, γ, k, _, a, δ, (MonoidHom.ofInjective hΨ).trans (MulEquiv.subgroupCongr hΨr),
    rfl, ha, fun z => ?_, fun g => ?_, fun j => ?_⟩
  · show SemidirectProduct.rightHom (k * Φ z * k⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← hpar, MonoidHom.comp_apply]
  · show k * Φ _ * k⁻¹ = _
    rw [hincl]
  · show k * Φ _ * k⁻¹ = _
    rw [hmir]

end LowDimensionalTopology.Chambers.ChamberTree

end
