/-
Solutions of the Seiberg-Witten equations that are near each other up to a phase.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Solutions that are near each other up to a phase

For a field of the length `l` and a solution of the Seiberg-Witten equations with the parameter `κ`
the unit of length is `1 / √(κ l)`. The spinor has the size `√l`, and the connection the size
`√(κ l)`.

## Main definition

* `SeibergWitten.MovingField.HasPhase`: two solutions that are near each other up to a phase.
-/

open Complex Metric
open scoped ComplexConjugate ContDiff

namespace SeibergWitten.MovingField

/-- Near the point `p` the two solutions are near each other up to a phase, in the units that belong
to a field of the length `l`. -/
def HasPhase (ε R κ l : ℝ) (A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : Fin 2 → ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) : Prop :=
  ∃ g : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ g (ball p (R / √(κ * l))) ∧ ∀ q ∈ ball p (R / √(κ * l)),
    ‖g q‖ = 1 ∧ ‖g q * α 0 q - α 1 q‖ ≤ ε * √l ∧ ‖g q * β 0 q - β 1 q‖ ≤ ε * √l ∧
      ∀ x, |A 0 q x - (conj (g q) * fderiv ℝ g q x).im - A 1 q x| ≤ ε * √(κ * l) * ‖x‖

end SeibergWitten.MovingField
