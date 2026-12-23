/-
The boundary of a triangulated surface: its components are the boundary edges.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.FinitePieces

/-!
# The boundary components of a triangulated surface

The edges of an ideal triangulation are closed connected subsets of the surface.  The boundary of
the surface, in the topological sense of `TopManifold.boundary`, is the union of the boundary
edges, so that the boundary edges are the connected components of the boundary.

## Main results

* `Surface.IdealTriangulation.edgeSet_side`: an edge is the image of each of its sides.
* `Surface.IdealTriangulation.isClosed_edgeSet`, `isConnected_edgeSet`: edges are closed and
  connected.
* `Surface.IdealTriangulation.topBoundary_eq_iUnion_edgeSet`: the boundary of the surface is the
  union of the boundary edges.
* `Surface.IdealTriangulation.card_connectedComponents_boundary`: the number of components of the
  boundary is the number of boundary edges.
* `card_connectedComponents_le_of_iUnion_eq_univ`: a space covered by finitely many connected
  sets has at most that many components.
-/

open Set Topology
open scoped Manifold

/-- A space covered by finitely many connected sets has at most as many connected components as
there are sets. -/
theorem card_connectedComponents_le_of_iUnion_eq_univ {B ι : Type*} [TopologicalSpace B]
    [Finite ι] {A : ι → Set B} (hA : ∀ i, IsConnected (A i)) (hcover : ⋃ i, A i = univ) :
    Nat.card (ConnectedComponents B) ≤ Nat.card ι := by
  choose pt hpt using fun i => (hA i).nonempty
  refine Nat.card_le_card_of_surjective (fun i => (pt i : ConnectedComponents B)) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  exact ⟨i, ConnectedComponents.coe_eq_coe'.2
    ((hA i).isPreconnected.subset_connectedComponent hi (hpt i))⟩

namespace Surface

/-- A side of the ideal triangle is connected. -/
theorem isConnected_side (k : Fin 3) :
    IsConnected {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  refine ⟨⟨⟨sideAt k (1 / 2), sideAt_mem k (by norm_num) (by norm_num)⟩, sideAt_add_two k _⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val '' {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} : Set (Fin 3 → ℝ))
      = idealTriangle ∩ {x | x (k + 2) = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨⟨x, hx⟩, hx0, rfl⟩
  rw [h]
  refine (convex_idealTriangle.inter ?_).isPreconnected
  intro x hx y hy a b _ _ _
  change (a • x + b • y) (k + 2) = 0
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, show x (k + 2) = 0 from hx,
    show y (k + 2) = 0 from hy]
  simp

namespace IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The edge on which a side of a face lies is the image of that side. -/
theorem edgeSet_side (f : F) (k : Fin 3) :
    T.edgeSet (T.side f k) =
      T.faceMap f '' {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  ext s
  constructor
  · rintro ⟨f', l, x, he, hx, rfl⟩
    by_cases hne : (f', l) = (f, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact ⟨x, hx, rfl⟩
    · obtain ⟨y, hy, -, hys⟩ := IsSidePoint.opposite hne he (T := T) ⟨x, hx, rfl, rfl⟩
      exact ⟨y, hy, hys⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f, k, x, rfl, hx, rfl⟩

/-- The edges of an ideal triangulation are closed subsets of the surface. -/
theorem isClosed_edgeSet (e : E) : IsClosed (T.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  rw [edgeSet_side]
  exact T.isClosedMap_faceMap f _
    (isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val) continuous_const)

/-- The edges of an ideal triangulation are connected subsets of the surface. -/
theorem isConnected_edgeSet (e : E) : IsConnected (T.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  rw [edgeSet_side]
  exact (isConnected_side k).image _ (T.continuous_faceMap f).continuousOn

/-- The boundary of a surface with an ideal triangulation is the union of the boundary edges. -/
theorem topBoundary_eq_iUnion_edgeSet :
    TopManifold.boundary 2 S = ⋃ e : {e : E // T.IsBoundaryEdge e}, T.edgeSet e := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  rw [← TopManifold.image_boundary T.toHomeomorph, TopManifold.boundary_eq_modelBoundary,
    IdealRealization.boundary_eq]
  ext s
  constructor
  · rintro ⟨_, ⟨g, x, j, rfl, hx, hb⟩, rfl⟩
    exact mem_iUnion.2 ⟨⟨T.side g j, (g, j), rfl, fun q hq => hb q hq⟩, g, j, x, rfl, hx, rfl⟩
  · intro hs
    obtain ⟨⟨e, p, hp, huniq⟩, f, k, x, hk, hx, rfl⟩ := mem_iUnion.1 hs
    refine ⟨_, ⟨f, x, k, rfl, hx, fun q hq => ?_⟩, rfl⟩
    exact (huniq q (hq.trans hk)).trans (huniq (f, k) hk).symm

/-- The number of connected components of the boundary of a surface with an ideal triangulation
is the number of boundary edges. -/
theorem card_connectedComponents_boundary :
    Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 S)) =
      Nat.card {e : E // T.IsBoundaryEdge e} := by
  have := T.finite_edges
  rw [T.topBoundary_eq_iUnion_edgeSet]
  exact FinitePieces.card_connectedComponents (fun e => T.isConnected_edgeSet e.1)
    (fun e => T.isClosed_edgeSet e.1)
    fun e e' hne => T.edgeSet_disjoint fun h => hne (Subtype.ext h)

end IdealTriangulation

end Surface
