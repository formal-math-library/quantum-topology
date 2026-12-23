/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Skein.StripGluing
import Canon.Surface.EdgeGluing

/-!
# A self-gluing of triangulated surfaces is a gluing of two boundary edges

The quotient map of a self-gluing of triangulated surfaces
(`Surface.IdealTriangulation.SelfGluing`) glues two boundary edges of the surface before the
gluing to each other.  When this surface is a punctured bordered surface and the map is smooth
and preserves the orientations, the map is an edge gluing in the sense of
`Surface.IsEdgeGluing`, the two glued edges being the edge sets of the two glued edges of the
triangulation.

## Main statements

* `Surface.IdealTriangulation.SelfGluing.isEdgeGluing`: a smooth orientation preserving
  self-gluing of a punctured bordered surface is an edge gluing.
-/

open scoped Manifold ContDiff
open Set

universe u v w

namespace Surface

namespace IdealTriangulation

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type w}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}

/-- **A self-gluing is an edge gluing.**  Let `(S, lam)` be obtained from the triangulated
surface `(S₁, lam₁)` by gluing two of its boundary edges, by a smooth map that preserves the
orientations, and let `S₁` be a punctured bordered surface.  Then the map exhibits `S` as `S₁`
with the two glued edges, two connected components of its boundary, glued to each other. -/
theorem SelfGluing.isEdgeGluing (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (h₁ : IsPuncturedBordered o₁) :
    IsEdgeGluing o₁ o (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map := by
  obtain ⟨x₁, hx₁⟩ := lam₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, hx₂⟩ := lam₁.edgeSet_nonempty G.edge₂
  have hd := Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne)
  have hinj : ∀ e, e = G.edge₁ ∨ e = G.edge₂ → InjOn G.map (lam₁.edgeSet e) := by
    intro e he x hx y hy hxy
    rcases G.eq_or_mem_of_map_eq hxy with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · rcases he with rfl | rfl
      · exact absurd h' (hd hy)
      · exact absurd hx (hd h)
    · rcases he with rfl | rfl
      · exact absurd h (hd hx)
      · exact absurd hy (hd h')
  refine ⟨⟨x₁, edgeSet_subset_boundary G.isBoundaryEdge₁ hx₁,
      (connectedComponentIn_boundary_eq G.isBoundaryEdge₁ hx₁).symm⟩,
    ⟨x₂, edgeSet_subset_boundary G.isBoundaryEdge₂ hx₂,
      (connectedComponentIn_boundary_eq G.isBoundaryEdge₂ hx₂).symm⟩,
    fun h => hd hx₁ (h ▸ hx₁), hG, hG', G.isQuotientMap_map, ?_, hinj _ (Or.inl rfl),
    hinj _ (Or.inr rfl), fun x y h => G.eq_or_mem_of_map_eq h,
    S₁, inferInstance, inferInstance, inferInstance, o₁, Diffeomorph.refl (𝓡∂ 2) S₁ ∞, h₁,
    o₁.preserves_diffeomorph_refl⟩
  rw [G.image_edgeSet, G.image_edgeSet, G.edgeMap_edge₁]

end IdealTriangulation

end Surface
