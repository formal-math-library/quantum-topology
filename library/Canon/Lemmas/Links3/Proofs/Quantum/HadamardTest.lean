/-
The Hadamard tests of sampling circuits.
-/
import Canon.Lemmas.Quantum.Wire.Sampling
import Canon.Published3.Quantum.HadamardTest

/-!
# Hadamard tests of sampling circuits

A sampling circuit runs a Hadamard test on each of several copies of a register.  Its steps for one
copy act on the state of that copy as the Hadamard test of the matrix that the instructions of the
copy apply.

## Main results

* `Published3.Links.wireHadamardTest_eq`: the matrices of the Hadamard tests are equal.
* `Published3.Links.wireCircuitMatrix_testSteps`: the steps are the Hadamard test of the copy.
-/

open Matrix Kronecker Quantum Quantum.Wire Complexity.CircuitAcceptance

namespace Published3.Links

variable {q : ℕ}

/-- A bit and a string of `q` bits as a string of `q + 1` bits. -/
def bitString (q : ℕ) : Fin 2 × (Fin q → Bool) ≃ (Fin (q + 1) → Bool) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv).trans (consEquiv q))

/-- The bits of the string. -/
theorem bitString_apply (a : Fin 2) (u : Fin q → Bool) :
    bitString q (a, u) = Fin.cons (finTwoEquiv a) u :=
  rfl

/-- The Hadamard gate on the first qubit. -/
private theorem opAt_hadamard :
    opAt Quantum.Register.hadamard (fun _ : Fin 1 => (0 : Fin (q + 1))) =
      reindex (bitString q) (bitString q)
        ((QuantumComputing.unitaryReindex (Equiv.funUnique (Fin 1) (Fin 2))
          QuantumComputing.hadamard : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) := by
  ext x y
  obtain ⟨⟨a, u⟩, rfl⟩ := (bitString q).surjective x
  obtain ⟨⟨b, v⟩, rfl⟩ := (bitString q).surjective y
  have h : (∀ e : Fin (q + 1), (∀ _ : Fin 1, 0 ≠ e) →
      bitString q (a, u) e = bitString q (b, v) e) ↔ u = v :=
    ⟨fun h => funext fun i => h i.succ fun _ => (Fin.succ_ne_zero i).symm, fun h e =>
      Fin.cases (fun he => (he 0 rfl).elim) (fun i _ => congrFun h i) e⟩
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    kroneckerMap_apply, opAt, of_apply]
  by_cases huv : u = v
  · rw [if_pos (h.2 huv), huv, one_apply_eq, mul_one, bitString_apply, bitString_apply]
    fin_cases a <;> fin_cases b <;>
      simp [finTwoEquiv, Quantum.Register.hadamard, QuantumComputing.unitaryReindex,
        QuantumComputing.hadamard]
  · rw [if_neg fun e => huv (h.1 e), one_apply_ne huv, mul_zero]

/-- **Hadamard tests.** The matrices of the Hadamard test of a matrix on strings of bits are
equal. -/
theorem wireHadamardTest_eq (A : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    Quantum.Wire.hadamardTest A =
      reindex (bitString q) (bitString q) (Published3.hadamardTest A) := by
  have h : ctrl A = reindex (bitString q) (bitString q)
      ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
        (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) := by
    ext x y
    obtain ⟨⟨a, u⟩, rfl⟩ := (bitString q).surjective x
    obtain ⟨⟨b, v⟩, rfl⟩ := (bitString q).surjective y
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ctrl,
      fork_apply, bitString_apply, bitString_apply]
    fin_cases a <;> fin_cases b <;> simp [finTwoEquiv, one_apply]
  rw [Quantum.Wire.hadamardTest, Published3.hadamardTest, opAt_hadamard, h]
  simp only [reindex_apply, submatrix_mul_equiv]

/-- **The steps of a Hadamard test.** Let a register hold copies of a register with a control qubit
and `q` other qubits.  The steps of the test of the copy `t`, with the instructions `I`, act on the
state of this copy as the Hadamard test of the matrix that the instructions apply to its `q` other
qubits. -/
theorem wireCircuitMatrix_testSteps {ι : Type*} (C B : ι → Gate) {n base Tn : ℕ} {iH : ι}
    (hH : C iH = hadamardGate) (h : base + Tn * (q + 1) ≤ n) (s : Fin n → Bool) (t : Fin Tn)
    (I : List (ι × ℕ × List ℕ))
    (hI : ∀ x ∈ I, C x.1 = ctrlGate (ctrlGate (B x.1)) ∧ IsValid (B x.1).1 q x.2.2 ∧
      x.2.1 < n ∧ (x.2.1 < base ∨ base + Tn * (q + 1) ≤ x.2.1))
    (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) :
    wireCircuitMatrix C n (testSteps iH (base + t * (q + 1)) I) *ᵥ prodState (copyWire h) s φ =
      prodState (copyWire h) s (Function.update φ t
        (reindex (bitString q) (bitString q)
          (Published3.hadamardTest (testMatrix B q (extend s) I)) *ᵥ φ t)) := by
  rw [← wireHadamardTest_eq]
  exact wireCircuitMatrix_testSteps_mulVec_prodState C B hH h s t I hI φ

end Published3.Links
