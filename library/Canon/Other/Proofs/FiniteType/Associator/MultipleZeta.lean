import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Multiple zeta values

The numbers `ζ(a₁, …, aₙ) = ∑ k₁^(-a₁) ⋯ kₙ^(-aₙ)` over strictly increasing tuples of positive
integers, in Zagier's order of the arguments (the exponent of the largest index comes last).
They are the coefficients of the Knizhnik–Zamolodchikov associator.
-/

namespace Canon.FiniteType

/-- Index sets of multiple zeta sums: strictly increasing `n`-tuples of positive integers. -/
abbrev IncreasingTuple (n : ℕ) : Type := {k : Fin n → ℕ+ // StrictMono k}

/-- The multiple zeta value `ζ(a₁, …, aₙ)`, the sum of `∏ i, k i ^ (-a i)` over strictly increasing
tuples `k` of positive integers; `ζ` of the empty list is `1`.


-/
noncomputable def multipleZeta (a : List ℕ) : ℝ :=
  ∑' k : IncreasingTuple a.length, ∏ i, (((k.1 i : ℕ) : ℝ) ^ a[i.1])⁻¹

end Canon.FiniteType
