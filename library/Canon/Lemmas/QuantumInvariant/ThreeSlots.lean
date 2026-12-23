/-
Sums over the states of three slots.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over three slots

A function on `Fin 3` is the vector `![a, b, d]` of its three values, so a sum over all such
functions is a triple sum.  This is used to compute closed braids on three strands.
-/

namespace QuantumInvariant

/-- A sum over the states of three slots is a sum over the three entries. -/
theorem sum_fin_three_arrow {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (F : (Fin 3 → ι) → M) : ∑ f, F f = ∑ a, ∑ b, ∑ d, F ![a, b, d] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rfl

end QuantumInvariant
