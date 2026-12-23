import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Dominant weights

The dominant weights of a root datum are the weights that pair to a non-negative integer with
every simple coroot.
-/

namespace LinearMap

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The dominant weights `X⁺` of a root datum `(X, Y, ⟨-,-⟩, (α_i), (α_i^∨))`: the weights
`λ ∈ X` with `⟨α_i^∨, λ⟩ ≥ 0` for every index `i`. Only the pairing `⟨-,-⟩ : Y × X → ℤ` and the
simple coroots `α_i^∨ ∈ Y` enter, so these two are the arguments; nothing else of a root datum is
asked of them.
See more: rouquier-2-kac-moody p.47 -/
def dominantWeights (pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ) (simpleCoroot : I → Y) : Set X :=
  {μ | ∀ i, 0 ≤ pairing (simpleCoroot i) μ}

end LinearMap
