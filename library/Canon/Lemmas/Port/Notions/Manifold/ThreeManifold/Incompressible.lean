import Canon.Lemmas.Port.Manifold.ProjectivePlaneBasic
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.Basic

/-!
# Incompressible and boundary incompressible surfaces

The loop condition, injectivity on fundamental groups, incompressibility in Thurston's sense and
incompressibility at the boundary, for a surface in a 3-manifold.
-/

noncomputable section

open Set Metric Topology

namespace Port

variable {M : Type*} [TopologicalSpace M]

/-- A subset is π₁-injective when at each of its points the inclusion induces an injective
homomorphism of fundamental groups; if the subset is path connected, one point suffices.
-/
def IsPi1Injective (S : Set M) : Prop :=
  ∀ x : S, Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x)

/-- A strongly incompressible surface in a 3-manifold: a properly embedded surface, none of whose
components is a 2-sphere, a projective plane or a disc that can be pushed into the boundary, and
which is injective on fundamental groups. It may be one-sided; by the loop theorem a two-sided one
is the same as a surface that is incompressible in the loop sense.

-/
structure IsIncompressible (S : Set M) : Prop where
  properlyEmbedded : IsProperlyEmbeddedSurface S
  isPi1Injective : IsPi1Injective S
  not_sphere : ∀ x ∈ S,
    IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  not_projectivePlane : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ RealProjectivePlane)
  not_boundaryParallel_disc : ∀ x ∈ S,
    Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsBoundaryParallel (connectedComponentIn S x)

/-- A boundary incompressible surface in a 3-manifold: a properly embedded surface in which every
arc with ends on the boundary that is homotopic, relative to its ends, into the boundary of the
3-manifold is homotopic in the surface, relative to its ends, into the boundary of the surface.

-/
structure IsBoundaryIncompressible (S : Set M) : Prop where
  properlyEmbedded : IsProperlyEmbeddedSurface S
  exists_boundary_path : ∀ a b : S, a ∈ manifoldBoundary 2 S → b ∈ manifoldBoundary 2 S →
    ∀ α : Path a b, Function.Injective α →
      (∃ β : Path (a : M) b, (∀ t, β t ∈ manifoldBoundary 3 M) ∧
        (α.map continuous_subtype_val).Homotopic β) →
      ∃ β : Path a b, (∀ t, β t ∈ manifoldBoundary 2 S) ∧ α.Homotopic β

end Port
