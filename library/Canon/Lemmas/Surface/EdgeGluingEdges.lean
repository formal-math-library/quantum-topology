/-
The two glued edges of a triangulated surface are boundary edges of the triangulation.
-/
import Canon.Lemmas.Skein.StripGluing

/-!
# The glued edges of a triangulated surface

Let `pr : S₀ → S` glue two boundary edges `a` and `b` of a surface `S₀` with an ideal
triangulation.  The connected components of the boundary of a triangulated surface are the
boundary edges of the triangulation, so `a` and `b` are the edge sets of two boundary edges,
each a side of a face (`Surface.IsEdgeGluing.exists_isBoundaryEdge_edgeSet_eq`).
-/

open scoped Manifold ContDiff

universe u

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {F E : Type*}

/-- The two edges glued by an edge gluing of a triangulated surface are the edge sets of two
boundary edges of the triangulation, each a side of a face. -/
theorem exists_isBoundaryEdge_edgeSet_eq (hpr : Surface.IsEdgeGluing o₀ o a b pr)
    (lam : IdealTriangulation S₀ F E) :
    ∃ (f₁ f₂ : F) (k₁ k₂ : Fin 3), lam.IsBoundaryEdge (lam.side f₁ k₁) ∧
      lam.IsBoundaryEdge (lam.side f₂ k₂) ∧ a = lam.edgeSet (lam.side f₁ k₁) ∧
      b = lam.edgeSet (lam.side f₂ k₂) := by
  have key : ∀ c : Set S₀,
      (∃ x ∈ (𝓡∂ 2).boundary S₀, c = connectedComponentIn ((𝓡∂ 2).boundary S₀) x) →
      ∃ (f : F) (k : Fin 3),
        lam.IsBoundaryEdge (lam.side f k) ∧ c = lam.edgeSet (lam.side f k) := by
    rintro c ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := IdealTriangulation.mem_boundary_iff.1 hx
    obtain ⟨f, k, rfl⟩ := lam.side_surjective e
    exact ⟨f, k, he, IdealTriangulation.connectedComponentIn_boundary_eq he hxe⟩
  obtain ⟨f₁, k₁, h₁, ha⟩ := key a hpr.1
  obtain ⟨f₂, k₂, h₂, hb⟩ := key b hpr.2.1
  exact ⟨f₁, f₂, k₁, k₂, h₁, h₂, ha, hb⟩

end Surface.IsEdgeGluing
