/-
Holomorphic symplectic forms on complex manifolds.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphic symplectic forms

On a complex manifold, a form of type `(2, 0)` is given at each point by a
complex alternating bilinear form on the tangent space.

## Main definitions

* `Manifold.IsNondegenerateHolomorphicTwoForm σ`: `σ` is holomorphic and nondegenerate at every
  point.
* `Manifold.IsHolomorphicSymplecticForm σ`: moreover `σ` is closed.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- A form of type `(2, 0)` read in the chart at `x₀`. -/
def twoFormInChart (x₀ : X) (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) :
    E → E [⋀^Fin 2]→L[ℂ] ℂ := fun z =>
  let x := (extChartAt 𝓘(ℂ, E) x₀).symm z
  (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x).compContinuousLinearMap
    (tangentCoordChange 𝓘(ℂ, E) x₀ x x : E →L[ℂ] E)

/-- A holomorphic 2-form on a complex manifold that is nondegenerate at every point: read in every
chart it depends holomorphically on the point, and at each point only the zero vector pairs to
zero with all vectors.

See more: kapranov-rozansky-witten-invariants p.28
Convention: closedness is not asked here, see `Manifold.IsHolomorphicSymplecticForm`; holomorphic is complex analytic. -/
def IsNondegenerateHolomorphicTwoForm (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) :
    Prop :=
  (∀ x₀ : X, ContDiffOn ℂ ω (twoFormInChart x₀ σ) (extChartAt 𝓘(ℂ, E) x₀).target) ∧
    ∀ (x : X) (v : TangentSpace 𝓘(ℂ, E) x), (∀ w, σ x ![v, w] = 0) → v = 0

/-- A holomorphic symplectic form on a complex manifold: a closed holomorphic 2-form that is
nondegenerate at every point.

See more: kapranov-rozansky-witten-invariants p.28
Convention: on a compact Kähler manifold a holomorphic 2-form is closed by itself; in general closedness is asked. -/
def IsHolomorphicSymplecticForm (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) :
    Prop :=
  IsNondegenerateHolomorphicTwoForm σ ∧
    ∀ x : X, _root_.extDeriv (twoFormInChart x σ) (extChartAt 𝓘(ℂ, E) x x) = 0

end Manifold

end
