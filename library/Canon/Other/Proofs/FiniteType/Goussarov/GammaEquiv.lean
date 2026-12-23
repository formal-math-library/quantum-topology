import Canon.Other.Proofs.FiniteType.Goussarov.ShortCircuit
import Mathlib.GroupTheory.Nilpotent

/-!
# γₙ-equivalence of knots

Two knots are `γₙ`-equivalent when they are short-circuit closures of pure braids that differ by
an element of the `n`-th term of the lower central series.
-/

namespace Canon

/-- `γₙ`-equivalence of knots: `K` and `K'` are the short-circuit closures of pure braids `x`
and `y` on a common odd number of strands with `x y⁻¹` in the `n`-th term of the lower central
series of the pure braid group.


-/
def GammaEquiv (n : ℕ) (K K' : Knot) : Prop :=
  ∃ (k : ℕ) (x y : BraidGroup.pureBraidGroup (2 * k + 1)),
    BraidGroup.IsKnotShortCircuitClosure (x : BraidGroup (2 * k + 1)) K ∧
      BraidGroup.IsKnotShortCircuitClosure (y : BraidGroup (2 * k + 1)) K' ∧
      x * y⁻¹ ∈ (⊤ : Subgroup (BraidGroup.pureBraidGroup (2 * k + 1))).lowerCentralSeries (n - 1)

end Canon
