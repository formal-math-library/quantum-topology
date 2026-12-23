/-
Cuts in which all surfaces and traces are subcomplexes.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Canon.Lemmas.Manifold3.Hierarchy.SplittingMap
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Simplicial cuts

The patterns of the hyperbolisation of a Haken manifold are chosen along a hierarchy fixed in
advance in triangulations: every surface is a subcomplex, every cut is glued back by a linear map
that carries simplices to simplices, and the traces of all surfaces are unions of edges.

## Main definitions

* `Manifold3.IsFullIn K B`: `B` is the union of the faces of `K` with all vertices in `B`.
* `Manifold3.IsEdgeUnion K G`: `G` is a union of edges and vertices of `K`.
* `Manifold3.IsSimplicialSplitting K K' q S A B`: `q` cuts `K` along `S` simplicially.

This file contains auxiliary definitions only.
-/

open Set Geometry TopManifold

namespace Manifold3

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The set `B` is the union of the faces of `K` all of whose vertices lie in it. -/
def IsFullIn (K : SimplicialComplex ℝ E) (B : Set E) : Prop :=
  ⋃ s ∈ {s ∈ K.faces | ↑s ⊆ B}, convexHull ℝ (s : Set E) = B

/-- The boundary of the space of a complex as a set of the ambient space. -/
def spaceBoundary (K : SimplicialComplex ℝ E) : Set E :=
  Subtype.val '' boundary 3 K.space

/-- The set `G` is a union of edges and vertices of `K`. -/
def IsEdgeUnion (K : SimplicialComplex ℝ E) (G : Set E) : Prop :=
  ⋃ s ∈ {s ∈ K.faces | s.card ≤ 2 ∧ convexHull ℝ (s : Set E) ⊆ G}, convexHull ℝ (s : Set E) = G

/-- The linear map `q` cuts the space of `K` along `S`, carries each simplex of `K'` bijectively to
one of `K`, and the surface and its two copies are full. -/
structure IsSimplicialSplitting (K : SimplicialComplex ℝ E) (K' : SimplicialComplex ℝ E')
    (q : E' →ₗ[ℝ] E) (S : Set E) (A B : Set E') : Prop where
  finite_faces : K'.faces.Finite
  injOn : ∀ s ∈ K'.faces, InjOn q (convexHull ℝ (s : Set E'))
  exists_face : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, q '' (s : Set E') = t
  mapsTo : MapsTo q K'.space K.space
  subset_space : S ⊆ K.space
  left_subset : A ⊆ K'.space
  right_subset : B ⊆ K'.space
  isSplitting : IsSplitting mapsTo.restrict (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' A)
    (Subtype.val ⁻¹' B)
  isFullIn_surface : IsFullIn K S
  isFullIn_left : IsFullIn K' A
  isFullIn_right : IsFullIn K' B

end Manifold3
