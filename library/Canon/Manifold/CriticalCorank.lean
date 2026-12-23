/-
The corank of a critical point of a real function on a manifold.
-/
import Canon.Manifold.Morse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Critical points of a given corank

Let `f` be a real function on a manifold of dimension `m` and let `x` be a critical point of
`f`.  The Hessian of `f` at `x`, the symmetric bilinear form of the second derivatives of `f` at
`x`, is a linear map from the tangent space to its dual.  Its rank is at most `m`, and the
critical point has corank `r` when the rank is `m - r`.  A critical point of corank `0` is
called nondegenerate, a critical point of positive corank degenerate.

## Main definitions

* `Manifold.IsCriticalPointOfCorank I f x r`: the point `x` is a critical point of `f` at which
  the Hessian has corank `r`.
-/

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The point `x` is a *critical point of corank* `r` of the real function `f` on the manifold
`M`, modelled on a vector space `E` of finite dimension `m`: the differential of `f` vanishes at
`x`, and the Hessian of `f` at `x`, regarded as a linear map from `E` to the space of the linear
forms on `E`, has rank `m - r`.  The rank of such a map is at most `m`.  The critical point is
*nondegenerate* when its corank is `0`, which means that the Hessian is a nondegenerate bilinear
form, and *degenerate* when its corank is positive.

See more: schommer-pries-thesis-2d-extended-tqft p.37
See more: schommer-pries-thesis-2d-extended-tqft p.38
Convention: the Hessian is the bilinear form `Manifold.chartHessianB` of the second derivatives of `f` in the preferred chart at `x`; at an interior point and for a function of class `C²` its rank is the same in every chart; the condition on the rank is written `rank + r = m`; a function which is not twice differentiable at `x` in the chart has Hessian zero there, by Mathlib's convention for derivatives, outside the smooth functions of the source. -/
def IsCriticalPointOfCorank [FiniteDimensional ℝ E] (f : M → ℝ) (x : M) (r : ℕ) : Prop :=
  IsCriticalPoint I f x ∧
    Module.finrank ℝ (LinearMap.range (chartHessianB I f x).toLinearMap) + r = Module.finrank ℝ E

end Manifold
