/-
Boxes in which a flow on a four-manifold is linear around a saddle of index two.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Flow boxes at saddles

Around a saddle of index two of a gradient-like flow on a four-manifold there are coordinates
`(u, w) ∈ ℂ × ℂ` in which the flow shrinks `u` and stretches `w` exponentially. The plane `w = 0`
is the descending disc, the core of the two-handle, and the plane `u = 0` the cocore.

## Main definitions

* `Manifold.IsFlowBox φ c`: the map `c` is such a box of radius two for the flow `φ`.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

/-- The map `c : ℂ × ℂ → M` is a *flow box* of `φ`: on the open box `‖u‖ < 2`, `‖w‖ < 2` it is
injective and a local diffeomorphism into the four-manifold `M`, and there the flow is linear,
`φ t (c (u, w)) = c (exp (-2t) u, exp (2t) w)`, for every time `t` after which the point is still
in the box.

See more: standard textbooks
Convention: the box has radius two and the linear flow has rate two, the rate of a gradient in Morse coordinates; outside the open box the values of the map are not constrained. -/
structure IsFlowBox {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (φ : ℝ → M → M) (c : ℂ × ℂ → M) : Prop where
  /-- The box is injective. -/
  injOn : InjOn c (Metric.ball 0 2)
  /-- The box is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) 2,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ c p
  /-- The flow is linear in the box. -/
  flow_eq : ∀ u w : ℂ, ∀ t : ℝ, (u, w) ∈ Metric.ball (0 : ℂ × ℂ) 2 →
    (Real.exp (-2 * t) • u, Real.exp (2 * t) • w) ∈ Metric.ball (0 : ℂ × ℂ) 2 →
      φ t (c (u, w)) = c (Real.exp (-2 * t) • u, Real.exp (2 * t) • w)

end Manifold
