/-
An edge gluing of a smoothly triangulated surface carries a triangulation of the surface, with
the same triangles, to a smooth triangulation of the glued surface.
-/
import Canon.Lemmas.Surface.EdgeGluingEdges
import Canon.Lemmas.Surface.EdgeGluingPartner
import Canon.Lemmas.Surface.EdgeGluingPush
import Canon.Lemmas.Surface.IdealRealization.SideSlide

/-!
# Triangulations adapted to an edge gluing

Let `pr : S₀ → S` glue two boundary edges `a` and `b` of a surface `S₀`
(`Surface.IsEdgeGluing`), and let `S₀` have a smooth ideal triangulation `lam₀`.  The two edges
are boundary sides of two faces, and `pr` identifies them by an increasing diffeomorphism of the
parameters of the sides, one of them reversed.  In general this diffeomorphism is not the one by
which sides are glued in a triangulation; sliding the points of the first side along itself
makes it so.  The faces of the slid triangulation, followed by `pr`, are then the faces of a
smooth ideal triangulation of `S`, in which the seam is an interior edge.

## Main statement

* `Surface.IsEdgeGluing.exists_idealTriangulation_isSmooth`: the two triangulations.
-/

open scoped Manifold ContDiff
open Set

universe u v w

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {F : Type v} {E : Type w}

/-- **A triangulation adapted to an edge gluing.**  Let `pr` glue the boundary edges `a` and `b`
of the surface `S₀`, which has a smooth ideal triangulation `lam₀`.  Then `S₀` has a smooth ideal
triangulation `lam₁` with the same triangles and edge labels, and the glued surface has a smooth
ideal triangulation `lam` with the same triangles, such that the faces of `lam` are the faces of
`lam₁` followed by `pr` and the seam `pr '' a` is an interior edge of `lam`. -/
theorem exists_idealTriangulation_isSmooth (hpr : IsEdgeGluing o₀ o a b pr)
    (lam₀ : IdealTriangulation S₀ F E) (h₀ : lam₀.IsSmooth (𝓡∂ 2) o₀) :
    ∃ (E' : Type w) (lam₁ : IdealTriangulation S₀ F E) (lam : IdealTriangulation S F E')
      (e : E'), lam₁.IsSmooth (𝓡∂ 2) o₀ ∧ lam.IsSmooth (𝓡∂ 2) o ∧
      (∀ f x, pr (lam₁.faceMap f x) = lam.faceMap f x) ∧ ¬ lam.IsBoundaryEdge e ∧
      pr '' a = lam.edgeSet e := by
  -- the two edges are boundary sides, identified by `pr` through a diffeomorphism `σ`
  obtain ⟨f₁, f₂, k₁, k₂, hb₁, hb₂, ha, hb⟩ := hpr.exists_isBoundaryEdge_edgeSet_eq lam₀
  obtain ⟨σ, hσ, hσ', hmaps, hsurj, hseam⟩ := hpr.exists_seam_param h₀ hb₁ hb₂ ha hb
  -- slide the first side by `σ`
  obtain ⟨lam₁, h₁, hside, -, hedge, hslide, hrest⟩ := h₀.exists_slide hb₁ hσ hσ' hmaps hsurj
  have hne : (f₂, k₂) ≠ (f₁, k₁) := fun e => hpr.2.2.1 <| by
    rw [ha, hb, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have hbdry : ∀ e, lam₀.IsBoundaryEdge e → lam₁.IsBoundaryEdge e := fun e he => by
    simpa only [IdealTriangulation.IsBoundaryEdge, hside] using he
  -- in the slid triangulation the two sides are glued in the way of a triangulation
  obtain ⟨E', lam, e, h, hface, he, hW⟩ := hpr.exists_idealTriangulation_of_isSidePoint h₁
    (f₁ := f₁) (f₂ := f₂) (k₁ := k₁) (k₂ := k₂) (by rw [hside]; exact hbdry _ hb₁)
    (by rw [hside]; exact hbdry _ hb₂) (by rw [hside, hedge]; exact ha)
    (by rw [hside, hedge]; exact hb)
    fun t ht s s' hs hs' =>
      hseam t ht s s' (hslide t s hs) ((hrest f₂ k₂ hne (1 - t) s').1 hs')
  exact ⟨E', lam₁, lam, e, h₁, h, hface, he, hW⟩

end Surface.IsEdgeGluing
