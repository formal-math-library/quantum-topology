/-
The expansion of a one-form in a coordinate.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.TopologicalTheories.ConformalBlocks.Periods

/-!
# The expansion of a one-form in a coordinate

A field of covectors is expanded at a point by the series of its coefficient in the coordinate
there.

## Main definitions

* `FarTopology.ConformalBlocks.IsFormExpansion`: the expansion of a form in a coordinate.
-/

open Filter Topology
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- `d` expands the form `η` in the coordinate `φ` at the zero of `φ`: next to that point `η` is
`f(φ) dφ` for a function `f` with expansion `d`. -/
def IsFormExpansion (η : CovectorField X) (φ : OpenPartialHomeomorph X ℂ)
    (d : LaurentSeries ℂ) : Prop :=
  ∃ f : ℂ → ℂ, d.IsExpansionAtZero f ∧ ∀ᶠ y in 𝓝[≠] φ.symm 0, ∀ v : TangentSpace (𝓡 2) y,
    η y v = f (φ y) * coordinateDifferential φ y v

end FarTopology.ConformalBlocks

end
