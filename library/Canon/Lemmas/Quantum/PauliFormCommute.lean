import Canon.Lemmas.Quantum.Stabilizer.PauliBits
import Canon.Quantum.PauliCommutation

/-!
# The commutation form of two Pauli operators

Two finitely supported Pauli operators are, up to phases, Pauli strings on every finite set of
qubits that contains the support of one of them. Exchanging the two strings costs the sign
`(-1)^λ`, where `λ` is the value of the commutation form. The form is therefore `0` exactly when
the operators commute.

## Main results

* `Quantum.pauliString_mul_eq_pauliForm`: the form as the sign of the exchange.
* `Quantum.pauliForm_eq_zero_iff_commute_smul`: the form detects commuting operators.
-/

namespace Quantum

variable {ι : Type*}

/-- The commutation form on a finite set of qubits that contains the support of one operator. -/
theorem pauliForm_eq_dotProduct_add (P Q : ι →₀ ZMod 2 × ZMod 2) {s : Finset ι}
    (hs : P.support ⊆ s) :
    pauliForm P Q = ((fun i : s => (P i).2) ⬝ᵥ fun i => (Q i).1) +
      (fun i : s => (Q i).2) ⬝ᵥ fun i => (P i).1 := by
  rw [pauliForm, P.sum_of_support_subset hs _ (by simp), ← s.sum_coe_sort, dotProduct,
    dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [DecidableEq ι]

/-- Exchanging two Pauli operators costs the sign given by their commutation form. -/
theorem pauliString_mul_eq_pauliForm (P Q : ι →₀ ZMod 2 × ZMod 2) {s : Finset ι}
    (hs : P.support ⊆ s) :
    pauliString (fun i : s => (P i).1) (fun i => (P i).2) *
        pauliString (fun i : s => (Q i).1) (fun i => (Q i).2) =
      bitSign (pauliForm P Q) • (pauliString (fun i : s => (Q i).1) (fun i => (Q i).2) *
        pauliString (fun i : s => (P i).1) fun i => (P i).2) := by
  rw [pauliString_mul_comm, pauliForm_eq_dotProduct_add P Q hs]

/-- The commutation form of two Pauli operators is `0` exactly when the operators commute, whatever
their phases are. -/
theorem pauliForm_eq_zero_iff_commute_smul (P Q : ι →₀ ZMod 2 × ZMod 2) {s : Finset ι}
    (hs : P.support ⊆ s) {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    pauliForm P Q = 0 ↔ Commute (c • pauliString (fun i : s => (P i).1) fun i => (P i).2)
      (c' • pauliString (fun i : s => (Q i).1) fun i => (Q i).2) := by
  rw [commute_smul_pauliString_iff hc hc', pauliForm_eq_dotProduct_add P Q hs]

end Quantum
