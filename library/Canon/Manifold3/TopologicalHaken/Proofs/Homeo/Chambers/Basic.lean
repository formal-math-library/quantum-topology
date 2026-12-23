/-
Surfaces dual to a tree with boundary labels in given sets of vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.TreeSegments
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps

/-!
# Mirror surfaces

Let the fundamental group of a 3-manifold with boundary act on a tree, and let every path class
to the boundary carry a set of vertices, such as the vertices fixed by the reflection in that
boundary component.  A mirror surface is a π₁-injective surface without spheres with labels of
its complement by vertices and of itself by edges, the labels next to a point of the surface
being ends of its edge, and the labels on the boundary lying in the given sets.  Those of least
measure cut the manifold into the chambers of the splitting of its mirror group.

## Main definitions

* `LowDimensionalTopology.Chambers.BoundarySets`: sets of vertices over the boundary.
* `LowDimensionalTopology.Chambers.BoundarySets.IsConvex`: they are nonempty and convex.
* `LowDimensionalTopology.Chambers.MirrorSurface`: a surface with such labels.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast`: one of least measure.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon (Labelling manifoldBoundary surfaceMeasure IsSmoothTwoSidedSurface IsPi1Injective)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] (x₀ : M) (V : Type*)
  [MulAction (FundamentalGroup M x₀) V]

/-- A set of vertices for each path class from the base point to the boundary, moved by loops in
front and constant along paths in the boundary. -/
abbrev BoundarySets : Type _ :=
  Labelling (fun (g : FundamentalGroup M x₀) (C : Set V) => (g • ·) '' C) (manifoldBoundary 3 M)

variable {x₀ V}

/-- The sets over the boundary are nonempty and contain what is between two of their vertices. -/
structure BoundarySets.IsConvex (B : BoundarySets x₀ V) (T : SimpleGraph V) : Prop where
  /-- No set is empty. -/
  nonempty : ∀ x hx p, (B.toFun x hx p).Nonempty
  /-- The sets are convex. -/
  between : ∀ x hx p, ∀ u ∈ B.toFun x hx p, ∀ v ∈ B.toFun x hx p, ∀ w,
    Splitting.Between T u v w → w ∈ B.toFun x hx p

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A π₁-injective surface without spheres, its complement labelled by vertices and itself by
edges, the labels near the surface being the ends of its edges and those on the boundary lying in
the given sets. -/
structure MirrorSurface (T : SimpleGraph V) (B : BoundarySets x₀ V) where
  /-- The surface. -/
  surface : Set M
  /-- It is smooth and two-sided. -/
  isSurface : IsSmoothTwoSidedSurface surface
  /-- It is injective on fundamental groups. -/
  isPi1Injective : IsPi1Injective surface
  /-- It has no sphere. -/
  noSphere : ∀ x ∈ surface,
    IsEmpty (connectedComponentIn surface x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- The labels of the complement. -/
  label : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) surfaceᶜ
  /-- The labels of the surface. -/
  edge : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) surface
  /-- The labels of the surface are edges. -/
  edge_adj : ∀ x hx p, T.Adj (edge.toFun x hx p).1 (edge.toFun x hx p).2
  /-- Next to a point of the surface the labels are ends of its edge. -/
  near : ∀ y (hy : y ∈ surface) p, ∃ O : Set M, IsOpen O ∧ y ∈ O ∧
    ∀ x (hx : x ∈ surfaceᶜ) (η : Path y x), (∀ t, η t ∈ O) →
      label.toFun x hx (p.trans (qmk η)) = (edge.toFun y hy p).1 ∨
        label.toFun x hx (p.trans (qmk η)) = (edge.toFun y hy p).2
  /-- On the boundary the labels of the complement lie in the sets. -/
  label_mem : ∀ x (hx : x ∈ surfaceᶜ) (hb : x ∈ manifoldBoundary 3 M) p,
    label.toFun x hx p ∈ B.toFun x hb p
  /-- On the boundary the edges lie in the sets. -/
  edge_mem : ∀ x (hx : x ∈ surface) (hb : x ∈ manifoldBoundary 3 M) p,
    (edge.toFun x hx p).1 ∈ B.toFun x hb p ∧ (edge.toFun x hx p).2 ∈ B.toFun x hb p

namespace MirrorSurface

variable {T : SimpleGraph V} {B : BoundarySets x₀ V}

/-- No mirror surface has smaller measure. -/
def IsLeast (S : MirrorSurface T B) : Prop :=
  ∀ S' : MirrorSurface T B, surfaceMeasure S.surface ≤ surfaceMeasure S'.surface

/-- A mirror surface exists only with one of least measure. -/
theorem exists_isLeast (S : MirrorSurface T B) : ∃ S' : MirrorSurface T B, S'.IsLeast := by
  obtain ⟨-, ⟨S', rfl⟩, h⟩ := (wellFounded_lt (α := ℕ ×ₗ ℕ)).has_min
    (range fun S' : MirrorSurface T B => surfaceMeasure S'.surface) ⟨_, S, rfl⟩
  exact ⟨S', fun S'' => not_lt.1 (h _ ⟨S'', rfl⟩)⟩

/-- A smaller surface with labels that agree off it is no rival of a least one. -/
theorem IsLeast.not_lt {S : MirrorSurface T B} (h : S.IsLeast) (S' : MirrorSurface T B) :
    ¬ surfaceMeasure S'.surface < surfaceMeasure S.surface :=
  fun hlt => (h S').not_gt hlt

end MirrorSurface

end LowDimensionalTopology.Chambers

end
