/-
Solutions of the Seiberg-Witten equations that are nearly as long as the field off a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Basic

/-!
# Long solutions off a flat ray

For large perturbations the zeros of a solution tend to a curve which comes in along a flat ray and
ends at the zero of the field. Off this curve the solution is as long as the field, in the limit. We
describe what this says at a fixed scale near the zero of the field.

## Main definition

* `SeibergWitten.FlatRay.IsLongOffRay`: these solutions.
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine

noncomputable section

namespace SeibergWitten.FlatRay

/-- A solution for the field near a ray, over a disc of radius `L`. Off the half of the ray with
positive coordinates it is nearly as long as the field. The energy of its derivative in the time is
at most `D κ`. -/
structure IsLongOffRay (D ε L κ : ℝ) (k : ℝ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : ℂ × ℂ → ℂ) :
    Prop where
  isSolutionOn : IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β
  integral_le (Q : Set (ℂ × ℂ)) (hQ : IsCompact Q) (hQL : Q ⊆ ball 0 L ×ˢ ball 0 2) :
    ∫ p in Q, (∑ j, curvature A 0 j p ^ 2 + κ * (‖covariantDeriv A α p (axis 0)‖ ^ 2 +
      ‖covariantDeriv A β p (axis 0)‖ ^ 2)) ≤ D * κ
  rayLength_le (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2)
    (hε : ε ≤ ‖p.2‖ ∨ p.1.im ≤ -ε) : rayLength k p ≤ ‖α p‖ ^ 2 + ‖β p‖ ^ 2 + ε

end SeibergWitten.FlatRay
