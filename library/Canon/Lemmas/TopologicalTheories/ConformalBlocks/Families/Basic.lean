/-
Smooth families of functions on a family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily

/-!
# Function families

A family of functions, one on each curve of a family of pointed curves, is smooth with poles
bounded by `N` when it is smooth in parameter and point off the points, holomorphic there on each
curve, and at the point with index `i`, in the coordinate of the curve, a smooth family of
holomorphic functions divided by the power `N i` of the coordinate.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily`: the smooth families of functions.
-/

noncomputable section

open Set Metric BordismB
open scoped Topology Manifold ContDiff

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family over `U` of functions on the curves of `c`, with poles at the points of
orders at most `N`. -/
structure IsFunctionFamily (c : P → PointedCurve S m) (U : Set P) (N : PointIndex S m → ℕ)
    (f : P → S.surface.carrier → ℂ) : Prop where
  /-- Smooth in parameter and point off the points. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
    (fun q : P × S.surface.carrier => f q.1 q.2) {q | q.1 ∈ U ∧ q.2 ∉ range (c q.1).point}
  /-- Holomorphic on each curve off its points. -/
  isHolomorphicOn : ∀ p ∈ U, (c p).complexStructure.IsHolomorphicOn (f p) (range (c p).point)ᶜ
  /-- At each point a smooth family of holomorphic functions over a power of the coordinate. -/
  expansion : ∀ i, ∃ r > 0, ∃ H : P × ℂ → ℂ, ContDiffOn ℝ ∞ H (U ×ˢ ball 0 r) ∧
    (∀ p ∈ U, DifferentiableOn ℂ (fun s => H (p, s)) (ball 0 r)) ∧
      ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → f p ((c p).coordInv i s) = H (p, s) / s ^ N i

end FarTopology.ConformalBlocks.PointedCurve

end
