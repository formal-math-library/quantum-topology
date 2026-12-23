/-
Integral elements of a Lie algebra over a field with a valuation ring.
-/
import Canon.Lemmas.StatementNotions.SliceForm.Degree
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Integral elements

Let `L` be a Lie algebra over `k` with a basis `b`, and let `O` be a valuation ring of a field over
`k` that contains `k`.  The elements of the extension of `L` with coordinates in `O` are closed
under the bracket, and the Killing form takes them to `O`.

## Main results

* `StatementNotions.repr_lie_mem`: the bracket.
* `StatementNotions.killingForm_mem_of_repr_mem`: the Killing form.
-/

open LieAlgebra Module TensorProduct

namespace StatementNotions

variable {k K L ι : Type*} [CommRing k] [Field K] [Algebra k K] [LieRing L] [LieAlgebra k L]
  [Fintype ι] {b : Basis ι k L} {O : ValuationSubring K} (hO : ∀ x : k, algebraMap k K x ∈ O)
  {x z : K ⊗[k] L} (hx : ∀ i, (b.baseChange K).repr x i ∈ O)
  (hz : ∀ i, (b.baseChange K).repr z i ∈ O)

include hO hx hz

/-- The bracket of integral elements is integral. -/
theorem repr_lie_mem (l : ι) : (b.baseChange K).repr ⁅x, z⁆ l ∈ O := by
  rw [repr_lie_baseChange]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ mul_mem (mul_mem (hx i) (hz j)) (hO _)

/-- The Killing form of integral elements is integral. -/
theorem killingForm_mem_of_repr_mem : killingForm K (K ⊗[k] L) x z ∈ O := by
  rw [killingForm_baseChange_eq_sum b]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ mul_mem (mul_mem (hx i) (hz j)) (hO _)

end StatementNotions
