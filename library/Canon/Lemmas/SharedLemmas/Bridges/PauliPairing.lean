import Canon.Lemmas.Quantum.SymplecticCode.Cleaning
import Canon.Quantum.PauliCommutation

/-!
# The symplectic pairing of Pauli vectors

The work on stabilizer codes of a finite register uses the symplectic pairing
`Quantum.SymplecticCode.pairing` of Pauli vectors, a bilinear form on all functions. The official
commutation form `Quantum.pauliForm` takes finitely supported Pauli operators on any set of qubits.
On a finite register the two are the same, and on an infinite one the official form of two operators
is the pairing of their restrictions to any finite set of qubits that carries one of them.
-/

namespace SharedLemmas

open Quantum Quantum.SymplecticCode

variable {ι : Type*}

/-- On a finite register the commutation form is the symplectic pairing. -/
theorem pauliForm_eq_pairing [Fintype ι] (P Q : ι →₀ ZMod 2 × ZMod 2) :
    pauliForm P Q = pairing ι P Q := by
  rw [pauliForm, Finsupp.sum_fintype _ _ fun i => by simp, pairing_apply]

/-- Every value of the symplectic pairing is one of the commutation form. -/
theorem pairing_eq_pauliForm [Fintype ι] (u v : ι → ZMod 2 × ZMod 2) :
    pairing ι u v =
      pauliForm (Finsupp.equivFunOnFinite.symm u) (Finsupp.equivFunOnFinite.symm v) := by
  rw [pauliForm_eq_pairing]
  rfl

/-- On any set of qubits the commutation form is the symplectic pairing of the restrictions to a
finite set that carries one of the two operators. -/
theorem pauliForm_eq_pairing_restrict {P : ι →₀ ZMod 2 × ZMod 2} {s : Finset ι}
    (h : P.support ⊆ s) (Q : ι →₀ ZMod 2 × ZMod 2) :
    pauliForm P Q = pairing s (fun i => P i) (fun i => Q i) := by
  rw [pauliForm, Finsupp.sum_of_support_subset _ h _ fun i _ => by simp, pairing_apply]
  exact (Finset.sum_coe_sort s fun i => (P i).1 * (Q i).2 + (P i).2 * (Q i).1).symm

end SharedLemmas
