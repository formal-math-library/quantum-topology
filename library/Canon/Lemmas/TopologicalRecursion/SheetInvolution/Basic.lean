/-
Involutions of a curve of degree two over the line.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel

/-!
# The involution that exchanges the sheets

On a curve of degree two over the line of `x = m ^ 2` the local involutions at the ramification
points are parts of one involution of the curve, which exchanges the two points over each value of
`x`.

## Main definitions

* `TopologicalRecursion.IsSheetInvolution`: this involution.
* `TopologicalRecursion.ActsAsNeg`: an involution acts as `-1` on the holomorphic forms.
-/

open scoped Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The map `j` exchanges the two points of the curve with the same value of `x = m ^ 2`. -/
structure IsSheetInvolution (x : X → ℂ) (j : X → X) : Prop where
  /-- It is holomorphic. -/
  contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω j
  /-- It is an involution. -/
  involutive : Function.Involutive j
  ne_id : j ≠ id
  /-- It preserves `m ^ 2`. -/
  map_x : ∀ p, x (j p) = x p

/-- The map `κ` acts as `-1` on the holomorphic forms `η`. -/
def ActsAsNeg {g : ℕ} (η : Fin g → X → ℂ) (κ : X → X) : Prop :=
  ∀ i (c : ℝ → X), ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c →
    integralAlong (η i) (κ ∘ c) = -integralAlong (η i) c

end TopologicalRecursion
