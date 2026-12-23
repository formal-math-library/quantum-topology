import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite irrationality measure

A real number has finite irrationality measure when fractions approach it at most polynomially
fast in their denominators.
-/

noncomputable section

namespace Canon

/-- The number `a` has finite irrationality measure: for some `C, μ > 0` every fraction `p / q`
with `q ≥ 1` and different from `a` is at distance at least `C q⁻ᵘ`, `u = μ`, from it. Every
rational number has it; an irrational number has it when it is not a Liouville number.
-/
def HasFiniteIrrationalityMeasure (a : ℝ) : Prop :=
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → a ≠ p / q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|

end Canon

end
