import Canon.Lemmas.Quantum.Support.Calculus
import Canon.Quantum.QubitSpace
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Star.Unitary

/-!
# Commutators and the levels of the Clifford hierarchy

In a group with a subgroup `P`, let `C 1 = P` and let `C (j + 2)` consist of the `W` that conjugate
`P` into `C (j + 1)`. Each level is then closed under factors from `P` on both sides, and an element
whose commutators with the elements of `P` lie in one level belongs to the next.

For a register of qubits the first step of this descent is supplied by the fact that a nonzero
operator commuting with every single-qubit Pauli operator up to a scalar is a multiple of a Pauli
string.
-/

namespace Quantum.ProtectedGate

section Group

variable {G : Type*} [Group G] {P : Subgroup G} {C : ℕ → Set G}

/-- The levels over a subgroup are closed under left and right factors from the subgroup. -/
theorem mul_mem_level (h1 : C 1 = P)
    (hsucc : ∀ j, C (j + 2) = {W | ∀ Q ∈ P, W * Q * W⁻¹ ∈ C (j + 1)}) :
    ∀ (j : ℕ) {W Q : G}, W ∈ C (j + 1) → Q ∈ P → Q * W ∈ C (j + 1) ∧ W * Q ∈ C (j + 1)
  | 0, W, Q, hW, hQ => by
    rw [h1] at hW ⊢
    exact ⟨P.mul_mem hQ hW, P.mul_mem hW hQ⟩
  | j + 1, W, Q, hW, hQ => by
    rw [hsucc] at hW ⊢
    refine ⟨fun R hR => ?_, fun R hR => ?_⟩
    · rw [show Q * W * R * (Q * W)⁻¹ = Q * (W * R * W⁻¹ * Q⁻¹) by group]
      exact (mul_mem_level h1 hsucc j (mul_mem_level h1 hsucc j (hW R hR) (P.inv_mem hQ)).2 hQ).1
    · rw [show W * Q * R * (W * Q)⁻¹ = W * (Q * R * Q⁻¹) * W⁻¹ by group]
      exact hW _ (P.mul_mem (P.mul_mem hQ hR) (P.inv_mem hQ))

/-- An element whose commutators with the subgroup lie in one level lies in the next. -/
theorem mem_level_succ (h1 : C 1 = P)
    (hsucc : ∀ j, C (j + 2) = {W | ∀ Q ∈ P, W * Q * W⁻¹ ∈ C (j + 1)}) {j : ℕ} {K : G}
    (hK : ∀ Q ∈ P, Q⁻¹ * K * Q * K⁻¹ ∈ C (j + 1)) : K ∈ C (j + 2) := by
  rw [hsucc]
  intro Q hQ
  rw [show K * Q * K⁻¹ = Q * (Q⁻¹ * K * Q * K⁻¹) by group]
  exact (mul_mem_level h1 hsucc j (hK Q hQ) hQ).1

end Group

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero scalar by which an involution commutes past a nonzero operator is a sign. -/
theorem exists_bitSign_eq {K A : QubitSpace ι →L[ℂ] QubitSpace ι} (hK : K ≠ 0) (hA : A * A = 1)
    {c : ℂ} (h : A * K = c • (K * A)) : ∃ t : ZMod 2, bitSign t = c := by
  have h2 : K = (c * c) • K := by
    calc K = A * (A * K) := by rw [← mul_assoc, hA, one_mul]
      _ = (c * c) • (K * (A * A)) := by
        rw [h, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc K]
      _ = (c * c) • K := by rw [hA, mul_one]
  have h3 : c * c = 1 := smul_left_injective ℂ hK (by simp only [← h2, one_smul])
  rcases mul_self_eq_one_iff.mp h3 with rfl | rfl
  · exact ⟨0, bitSign_zero⟩
  · exact ⟨1, bitSign_one⟩

/-- A nonzero operator that commutes up to a scalar with each single-qubit Pauli operator `σˣ` and
`σᶻ` is a multiple of a Pauli string. -/
theorem exists_eq_smul_pauliString {K : QubitSpace ι →L[ℂ] QubitSpace ι} (hK : K ≠ 0)
    (hX : ∀ i, ∃ c : ℂ, pauliX i * K = c • (K * pauliX i))
    (hZ : ∀ i, ∃ c : ℂ, pauliZ i * K = c • (K * pauliZ i)) :
    ∃ (c : ℂ) (e z : ι → ZMod 2), K = c • pauliString e z := by
  choose cx hcx using hX
  choose cz hcz using hZ
  choose z hz using fun i => exists_bitSign_eq hK (pauliX_mul_self i) (hcx i)
  choose e he using fun i => exists_bitSign_eq hK (pauliZ_mul_self i) (hcz i)
  have key : ∀ (A : QubitSpace ι →L[ℂ] QubitSpace ι) (t : ZMod 2),
      pauliString e z * A = bitSign t • (A * pauliString e z) →
      A * K = bitSign t • (K * A) → Commute A (pauliString e z * K) := by
    intro A t h1 h2
    rw [Commute, SemiconjBy, ← mul_assoc, mul_assoc (pauliString e z) K A]
    have h1' : A * pauliString e z = bitSign t • (pauliString e z * A) := by
      rw [h1, smul_smul, bitSign_mul_self, one_smul]
    rw [h1', smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul, bitSign_mul_self, one_smul]
  obtain ⟨c, hc⟩ := (supportedOn_empty_iff _).mp <|
    (supportedOn_iff_commute ∅ (pauliString e z * K)).mpr fun i _ =>
      ⟨key _ _ (pauliString_mul_pauliX e z i) (by rw [hz, hcx i]),
        key _ _ (pauliString_mul_pauliZ e z i) (by rw [he, hcz i])⟩
  refine ⟨bitSign (z ⬝ᵥ e) * c, e, z, ?_⟩
  calc K = bitSign (z ⬝ᵥ e) • (pauliString e z * (pauliString e z * K)) := by
        rw [← mul_assoc, pauliString_mul_self, smul_mul_assoc, one_mul, smul_smul,
          bitSign_mul_self, one_smul]
    _ = _ := by rw [hc, mul_smul_comm, mul_one, smul_smul]

end Quantum.ProtectedGate
