import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Presents
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.OrientationDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.TriangulationSplit

/-!
# The chain mail of a closed manifold presents its double

The double of a connected manifold without boundary is the manifold and its reverse. So the chain
mail of any triangulation of it presents the manifold of the split union of presentations of the
two copies and of two fewer unknots framed zero than there are vertices and tetrahedra, the copy
triangulated with its orientation coming first.

## Main results

* `Canon.IsDoubleAlong.exists_chainMail_presentation_of_boundary_empty`
-/

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.IsDoubleAlong

open SlicedTangle ChainMail

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
  {o : ManifoldOrientation (𝓡∂ 3) M} {D : ClosedOrientedManifold 3} {i j : M → D.carrier}

/-- **The chain mail of a closed manifold presents the double.** Let `D` be a double of the
connected manifold `M` with empty boundary and let `S` triangulate `M`. Then `D` has complementary
connected parts `U`, `V`, the second homeomorphic to the reverse of the first, such that for all
presentations `A` of `U` and `B` of its reverse some link drawn by the word of the chain mail of
`S` presents the manifold of the split union of `A`, `B` and `v + t - 2` unknots framed zero. -/
theorem exists_chainMail_presentation_of_boundary_empty
    (h : IsDoubleAlong o D.orientation i j) (hb : (𝓡∂ 3).boundary M = ∅)
    {n : ℕ} (S : OrientedSingularManifold (Fin n)) (e : Space S ≃ₜ M) :
    ∃ (U V : Opens D.carrier) (hU : IsClosed (U : Set D.carrier))
      (hV : IsClosed (V : Set D.carrier)),
      IsCompl (U : Set D.carrier) (V : Set D.carrier) ∧ ConnectedSpace U ∧ ConnectedSpace V ∧
      AreOrientedHomeomorphic (-(D.part U hU).orientation) (D.part V hV).orientation ∧
      ∀ {A B : SpatialFramedLink}, A.IsSurgeryPresentation (D.part U hU).orientation →
        B.IsSurgeryPresentation (-(D.part U hU).orientation) →
        ∃ (m : ℕ) (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m) (L : SpatialFramedLink)
          (Q : ℕ → SpatialFramedLink) (k : ℕ),
          k + 2 = Fintype.card (S.Simplex 0) + Fintype.card (S.Simplex 3) ∧
          (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
            SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
          A.IsSplitUnion B (Q 0) ∧
          (∀ a < k, (Q a).IsSplitUnion CircleFraming.flatUnknot (Q (a + 1))) ∧
          ∀ N N' : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
            (Q k).IsSurgeryPresentation N'.orientation →
              AreOrientedHomeomorphic N.orientation N'.orientation := by
  let U : Opens D.carrier := ⟨range i, h.isOpen_range_left hb⟩
  let V : Opens D.carrier := ⟨range j, h.isOpen_range_right hb⟩
  have hU : IsClosed (U : Set D.carrier) := h.isClosedEmbedding_left.isClosed_range
  have hV : IsClosed (V : Set D.carrier) := h.isClosedEmbedding_right.isClosed_range
  have hUc : ConnectedSpace U := isConnected_iff_connectedSpace.1
    (isConnected_range h.isClosedEmbedding_left.continuous)
  have hVc : ConnectedSpace V := isConnected_iff_connectedSpace.1
    (isConnected_range h.isClosedEmbedding_right.continuous)
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 hV.isCompact
  obtain ⟨Φ, hΦi, hΦj, hΦ⟩ := h.exists_swap hb
  have hmem : ∀ z, z ∈ range i ↔ Φ z ∈ range j := by
    intro z
    refine ⟨fun ⟨x, hx⟩ => hx ▸ ⟨x, (hΦi x).symm⟩, fun ⟨x, hx⟩ => ⟨x, Φ.injective ?_⟩⟩
    rw [hΦi, hx]
  let g : U ≃ₜ V := Φ.subtype hmem
  have hg : IsTopologicallyOrientationPreserving (-(D.orientation.restrict U))
      (D.orientation.restrict V) g := by
    rw [← ManifoldOrientation.neg_restrict]
    exact hΦ.restrict U V g fun _ => rfl
  let eU : Space S ≃ₜ U := e.trans h.isClosedEmbedding_left.isEmbedding.toHomeomorph
  rcases S.isOrientedTriangulation_or_neg (D.orientation.restrict U) eU with hT | hT
  · refine ⟨U, V, hU, hV, h.isCompl_range hb, hUc, hVc, ⟨g, hg⟩, fun hA hB => ?_⟩
    exact exists_chainMail_presentation hT hA hB
  · refine ⟨V, U, hV, hU, (h.isCompl_range hb).symm, hVc, hUc, ⟨g.symm, ?_⟩, fun hA hB => ?_⟩
    · have := hg.homeomorph_symm.neg_orientations
      rwa [neg_neg] at this
    · exact exists_chainMail_presentation (hT.transport g hg) hA hB

end Canon.IsDoubleAlong

end
