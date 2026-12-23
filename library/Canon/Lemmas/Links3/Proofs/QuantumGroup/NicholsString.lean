import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Strings
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# Strings in a Nichols algebra of diagonal type

In the Nichols algebra of the braiding matrix `q` the braided adjoint action of a generator, applied
several times to another generator, gives a string of elements. They are the official iterated
q-commutators.

## Main results

* `string_eq_iteratedQCommutator`: the two notions agree.
-/

namespace Published3.Links

open GarsideBaxter.FiniteGeneration.Pointed

/-- **The strings of generators** of a Nichols algebra are their iterated q-commutators, for the
entries `q i i` and `q i j` of the braiding matrix. -/
theorem string_eq_iteratedQCommutator {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k)
    (i j : ι) (n : ℕ) :
    string q i j n =
      Published3.QuantumGroup.iteratedQCommutator (q i i) (q i j) (gen q i) (gen q j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [string_succ, adQ_apply, scaleQ_string, ih, smul_mul_assoc, mul_comm (q i i ^ n)]
    rfl

end Published3.Links
