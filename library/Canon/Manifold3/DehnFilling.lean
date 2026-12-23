/-
Dehn filling of a 3-manifold along torus boundary components, as a relation between topological
spaces.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Dehn filling

The solid torus is modelled as `D² × S¹`, that is `Metric.closedBall (0 : ℂ) 1 × Circle`; its
meridian is the curve `∂D² × {1}`.

* `Manifold3.IsDehnFilling N T c M`: the space `N` is a 3-manifold with boundary, each `T i` is a
  component of its boundary, and the space `M` is obtained from `N` by attaching solid tori, the
  `i`-th one along `T i` so that its meridian is glued onto the closed curve `c i` on `T i`.

This is a relation between spaces, not a construction: every space obtained by attaching the solid
tori by gluing maps with the prescribed meridians satisfies it.
-/

namespace Manifold3

/-- The meridian `u ↦ (u, 1)` of the solid torus `D² × S¹`: the boundary circle of the disc factor
over the base point `1` of the circle factor. -/
noncomputable def solidTorusMeridian (u : Circle) : Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩, 1)

/-- `IsDehnFillingGluing j g T c` says that the maps `j : N → M` and `g i : D² × S¹ → M` exhibit
the space `M` as obtained from `N` by attaching solid tori along the subsets `T i` of `N` with the
slopes `c i`: `j` and the `g i` are closed embeddings, the solid tori `g i (D² × S¹)` are pairwise
disjoint and together with `j N` cover `M`, the `i`-th solid torus meets `j N` exactly in
`j (T i)`, this set is also the image of its boundary torus `∂D² × S¹`, and its meridian
`∂D² × {1}` is the curve `j ∘ c i`. -/
def IsDehnFillingGluing {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] (j : N → M) (g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M)
    (T : ι → Set N) (c : ι → Circle → N) : Prop :=
  Topology.IsClosedEmbedding j ∧
  (∀ i, Topology.IsClosedEmbedding (g i)) ∧
  (∀ i k, i ≠ k → Disjoint (Set.range (g i)) (Set.range (g k))) ∧
  (Set.range j ∪ ⋃ i, Set.range (g i)) = Set.univ ∧
  (∀ i, Set.range j ∩ Set.range (g i) = j '' T i) ∧
  (∀ i, g i '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' T i) ∧
  ∀ i u, g i (solidTorusMeridian u) = j (c i u)

/-- `IsDehnFillingVia j T c` says that the map `j : N → M` exhibits the space `M` as obtained
from `N` by attaching solid tori along the subsets `T i` of `N` with the slopes `c i`: together
with some maps `g i` of solid tori it forms gluing maps in the sense of `IsDehnFillingGluing`. -/
def IsDehnFillingVia {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] (j : N → M) (T : ι → Set N) (c : ι → Circle → N) : Prop :=
  ∃ g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M, IsDehnFillingGluing j g T c

/-- `IsDehnFilling N T c M` says that the space `M` is obtained from the 3-manifold `N` by Dehn
filling along the boundary components `T i` of `N` with the slopes given by the closed curves
`c i : Circle → N`, for `i` in a finite index type. Three things are required.

* `N` is a topological manifold of dimension `3`, possibly with boundary.
* Each `T i` is a component of the boundary of `N`: the connected component, in the boundary,
  of some boundary point.
* `M` is `N` with solid tori attached: there are closed embeddings `j` of `N` and `g i` of solid
  tori `D² × S¹` into `M`, the solid tori pairwise disjoint, which together cover `M`; the `i`-th
  solid torus meets `N` exactly in `T i`, which is also its boundary torus `∂D² × S¹`; and its
  meridian `∂D² × {1}` is the curve `c i`, so that `c i` bounds a disc in `M`.

The last condition forces each `T i` to be a torus and each `c i` to be a simple closed curve on
`T i`, so no space is a filling along a boundary component that is not a torus or along a curve
that is not a slope. For an empty index type the relation says that `N` is a 3-manifold and `M`
is homeomorphic to `N`.

See more: purcell-hyperbolic-knot-theory p.119 ; kegel-legendrian-knot-complement p.4
Convention: the relation is false unless `N` is a topological 3-manifold and each `T i` is a component of its boundary; the solid torus is `D² × S¹` with meridian `∂D² × {1}`; a slope is a parametrised simple closed curve; several tori may be filled at once; `M` is any space homeomorphic to the glued one. -/
def IsDehnFilling {ι : Type*} [Finite ι] (N : Type*) [TopologicalSpace N] (T : ι → Set N)
    (c : ι → Circle → N) (M : Type*) [TopologicalSpace M] : Prop :=
  TopManifold.IsTopologicalManifold 3 N ∧
    (∀ i, ∃ x ∈ TopManifold.boundary 3 N,
      T i = connectedComponentIn (TopManifold.boundary 3 N) x) ∧
    ∃ j : N → M, IsDehnFillingVia j T c

end Manifold3
