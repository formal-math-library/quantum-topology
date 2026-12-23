import Mathlib.Algebra.Module.Lattice
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Valuation.ValuationSubring
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.LevelSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Surfaces associated to an action on the Bass–Serre tree

In Culler–Shalen theory an action of the fundamental group of a 3-manifold on a tree produces
surfaces whose complementary pieces fix vertices and whose components fix edges.
-/

noncomputable section

open scoped MatrixGroups Manifold ContDiff

namespace Port.CharacterVariety

variable {M : Type*} [TopologicalSpace M]

/-- The image in `π₁(M, x₀)` of the fundamental group of a subset `W` at its point `w`, moved to
the base point along a path `γ` from `x₀` to `w`. -/
def pi1Image (W : Set M) {x₀ : M} (w : W) (γ : Path x₀ (w : M)) :
    Subgroup (FundamentalGroup M x₀) :=
  ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)) w)).range

/-- A surface of the kind that Culler–Shalen theory produces in a smooth 3-manifold: a non-empty,
compact, properly embedded, two-sided smooth surface that has no compressing disc, no sphere
component that bounds a ball and no boundary parallel component.

-/
structure IsCullerShalenSurface [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (S : Set M) : Prop where
  smooth : IsSmoothTwoSidedSurface S
  isCompact : IsCompact S
  nonempty : S.Nonempty
  incompressible : ¬ IsCompressibleSurface S
  sphere_not_boundsBall : ∀ x ∈ S,
    Nonempty (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ¬ BoundsBall (connectedComponentIn S x)
  not_boundaryParallel : ∀ x ∈ S, ¬ IsBoundaryParallel (connectedComponentIn S x)

end Port.CharacterVariety
