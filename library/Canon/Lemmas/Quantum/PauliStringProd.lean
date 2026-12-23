import Canon.Lemmas.Quantum.PauliString
import Canon.Quantum.Pauli
import Mathlib.Data.Finset.Sort

/-!
# Strings as products of single-qubit Pauli operators over a set of qubits

The `x`-string of the bit pattern that is `1` on a finite set `S` of qubits and `0` elsewhere is
the product of the Pauli operators `σˣ` at the qubits of `S`, taken in any order, and likewise
for the `z`-string and the operators `σᶻ`.

## Main results

* `Quantum.pauliXString_indicator_eq_prod`, `Quantum.pauliZString_indicator_eq_prod`: the
  products over the list of the elements of `S`.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The sum of the bit patterns with a single `1`, over the qubits of a set `S`, is the bit
pattern that is `1` on `S` and `0` elsewhere. -/
theorem sum_single_eq_indicator (S : Finset ι) :
    ∑ i ∈ S, (Pi.single i 1 : ι → ZMod 2) = fun i => if i ∈ S then 1 else 0 := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq]

/-- The `x`-string of the bit pattern that is `1` exactly on the set `S` of qubits is the product
of the Pauli operators `σˣ` at the qubits of `S`. -/
theorem pauliXString_indicator_eq_prod (S : Finset ι) :
    pauliXString (fun i => if i ∈ S then (1 : ZMod 2) else 0) = (S.toList.map pauliX).prod := by
  have h : ∀ l : List ι,
      (l.map pauliX).prod = pauliXString (l.map fun i => (Pi.single i 1 : ι → ZMod 2)).sum := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, pauliXString_zero]
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
        pauliX_eq_pauliXString, pauliXString_mul]
  rw [h, Finset.sum_map_toList, sum_single_eq_indicator]

/-- The `z`-string of the bit pattern that is `1` exactly on the set `S` of qubits is the product
of the Pauli operators `σᶻ` at the qubits of `S`. -/
theorem pauliZString_indicator_eq_prod (S : Finset ι) :
    pauliZString (fun i => if i ∈ S then (1 : ZMod 2) else 0) = (S.toList.map pauliZ).prod := by
  have h : ∀ l : List ι,
      (l.map pauliZ).prod = pauliZString (l.map fun i => (Pi.single i 1 : ι → ZMod 2)).sum := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, pauliZString_zero]
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
        pauliZ_eq_pauliZString, pauliZString_mul]
  rw [h, Finset.sum_map_toList, sum_single_eq_indicator]

end Quantum
