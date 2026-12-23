/-
The Levi-Civita covariant derivative of a vector field, in the chart at each point.
-/
import Canon.Riemannian.Christoffel
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The Levi-Civita connection

For a Riemannian metric `g` on a manifold without boundary, the derivative `∇_v Y` of a vector
field `Y` at `x` in the direction `v` is `D_v Y + Γ(v, Y)` in the chart at `x`, with `Γ` the
Christoffel symbols of `g` in that chart.

## Main definition

* `Manifold.leviCivita g Y x v`: the vector `∇_v Y` at `x`.
-/

open Bundle Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The metric `g` in the coordinates of the chart at `p`. -/
def leviCivita.chartMetric
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (p : M) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let q := (extChartAt (𝓡 n) p).symm z
  (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from g.inner q)
    |>.bilinearComp (tangentCoordChange (𝓡 n) p q q) (tangentCoordChange (𝓡 n) p q q)

/-- The vector field `Y` in the coordinates of the chart at `p`. -/
def leviCivita.chartField (Y : (x : M) → TangentSpace (𝓡 n) x) (p : M)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let q := (extChartAt (𝓡 n) p).symm z
  tangentCoordChange (𝓡 n) q p q (Y q)

/-- The **Levi-Civita covariant derivative** `∇_v Y` at `x` of the vector field `Y` in the
direction of the tangent vector `v`, for the Riemannian metric `g`: in the chart at `x` it is the
derivative `D_v Y` of the components of `Y` plus the Christoffel symbols `Γ(v, Y)` of `g`
(`Riemannian.christoffel`).

See more: standard notion (Levi-Civita connection in local coordinates)
Convention: manifolds have no boundary; the value is computed in the preferred chart at `x`; where the field is not differentiable its derivative is `fderiv`'s default zero. -/
def leviCivita
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M) (v : TangentSpace (𝓡 n) x) :
    TangentSpace (𝓡 n) x :=
  fderiv ℝ (leviCivita.chartField Y x) (extChartAt (𝓡 n) x x) v +
    Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 n) x x) v (Y x)

end Manifold
