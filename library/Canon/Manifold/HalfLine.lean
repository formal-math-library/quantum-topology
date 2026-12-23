/-
The real coordinate on the half line `EuclideanHalfSpace 1`.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The coordinate of the half line

Mathlib's model half space `EuclideanHalfSpace 1` is the half line `[0, ∞)`, presented as the
vectors `x` of `EuclideanSpace ℝ (Fin 1)` with `0 ≤ x 0`.  Collars of manifolds with boundary are
parametrised by products with this half line, and are most easily written through its real
coordinate.

## Main definitions

* `Manifold.halfLineCoord`: the coordinate `t ≥ 0` of a point of the half line.
* `Manifold.halfLineMk`: the point with a given coordinate, clamped at `0`.
* `Manifold.halfLineMap`: the self-map of the half line induced by a real function.
-/

noncomputable section

namespace Manifold

/-- The real coordinate `t ≥ 0` of a point of the half line `EuclideanHalfSpace 1 = [0, ∞)`. -/
def halfLineCoord (p : EuclideanHalfSpace 1) : ℝ := p.1 0

/-- The point of the half line `EuclideanHalfSpace 1 = [0, ∞)` with coordinate `max t 0`: the
point with coordinate `t` when `0 ≤ t`, and the end point `0` otherwise. -/
def halfLineMk (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨EuclideanSpace.single 0 (max t 0), by simp⟩

/-- The self-map of the half line induced by a real function `φ`: the point with coordinate `t`
goes to the point with coordinate `max (φ t) 0`, that is `φ t` whenever `φ` is nonnegative on
`[0, ∞)`. -/
def halfLineMap (φ : ℝ → ℝ) (p : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk (φ (halfLineCoord p))

end Manifold
