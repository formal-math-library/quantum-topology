/-
Bordered surfaces with marked points have ideal triangulations by arcs.
-/
import Canon.MarkedSurface.TaggedArc.Proofs.IdealFlip
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Bordered surfaces have ideal triangulations

Every bordered surface has a labelled ideal triangulation with a signed adjacency matrix.

## Main result

* `MarkedSurface.IsBordered.exists_isIdealTriangulation`.
-/

open scoped Manifold ContDiff
open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- A bordered surface has a labelled ideal triangulation with a signed adjacency matrix. -/
theorem IsBordered.exists_isIdealTriangulation {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) :
    ∃ (n : ℕ) (T : Fin n → Arc (𝓡∂ 2) M), Function.Injective T ∧
      IsIdealTriangulation (range T) ∧ ∃ B, IsSignedAdjacencyMatrix o T B := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hX : IsIdealTriangulation (arcOrbit L ⁻¹' L.arcs) := by
    rw [isIdealTriangulation_iff_image_arcOrbit L,
      image_preimage_eq _ (arcOrbit_surjective L)]
    exact L.maximal_arcs
  have := (hL.finite_and_ncard_eq hX hX).1.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(arcOrbit L ⁻¹' L.arcs)
  have hrange : range (Subtype.val ∘ e.symm) = arcOrbit L ⁻¹' L.arcs := by
    rw [e.symm.surjective.range_comp, Subtype.range_coe]
  have hinj : Function.Injective (Subtype.val ∘ e.symm) :=
    Subtype.val_injective.comp e.symm.injective
  exact ⟨n, _, hinj, hrange.symm ▸ hX,
    (hL.existsUnique_isSignedAdjacencyMatrix hinj (hrange.symm ▸ hX)).exists⟩

end MarkedSurface
