import Canon.Lemmas.Checks.Quantum.Circuit
import Canon.Lemmas.Quantum.Register.Standard

/-!
# Universal gate sets approximate all unitary matrices

Rowell and Wang, *Mathematics of topological quantum computing*, Theorem 3.2: the gate set of the
Hadamard gate, the `π/8` gate and the controlled NOT gate is universal, and every unitary matrix is
approximated by its circuits up to an overall phase.

## Main results

* `Quantum.isUniversalGateSet_standard`: the set of these three gates is universal, and so is every
  gate set that contains them (`Quantum.isUniversalGateSet_of_standard`).
* `Quantum.isUniversalGateSet_iff_approximates`: a gate set is universal exactly when its circuits
  approximate every unitary matrix up to an overall phase.
-/

namespace Quantum

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} {G : ι → Gate}

/-- **The standard gate set is universal.** A gate set is universal as soon as it contains the
Hadamard gate, the `π/8` gate and the controlled NOT gate. -/
theorem isUniversalGateSet_of_standard
    (h : ∀ j, ∃ i, (⟨(G i).1, (G i).2.1⟩ : Σ k : ℕ, Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      Register.standard j) : IsUniversalGateSet G := by
  intro n
  refine (Register.specialUnitaryGroup_subset_closure_standard n).trans (closure_mono ?_)
  rintro _ ⟨z, U, hU, hz, rfl⟩
  have h1 : Register.placed Register.standard n ⊆
      {M | ∃ (i : ι) (p q : ℕ) (h : p + (G i).1 + q = n),
        M = Checks.QuantumCircuit.tensorId h (G i).2.1} := by
    rintro _ ⟨j, p, hp, rfl⟩
    obtain ⟨i, hi⟩ := h j
    revert hp
    rw [← hi]
    intro hp
    have hp' : p + (G i).1 ≤ n := hp
    exact ⟨i, p, n - (p + (G i).1), by omega,
      (Checks.QuantumCircuit.tensorId_eq_placeGate _ _).symm⟩
  have h2 := Submonoid.closure_mono h1 hU
  rw [← SetLike.mem_coe, ← Checks.QuantumCircuit.range_circuitMatrix] at h2
  obtain ⟨c, rfl⟩ := h2
  exact ⟨z, c, hz, rfl⟩

/-- The Hadamard, `π/8` and controlled NOT matrices are unitary. -/
theorem Register.standard_mem_unitaryGroup (j : Fin 3) :
    (standard j).2 ∈ unitaryGroup (Fin (standard j).1 → Bool) ℂ := by
  fin_cases j
  · have h : star hadamard = hadamard := by
      ext x y
      rw [star_apply, hadamard, of_apply, of_apply, Bool.and_comm]
      split_ifs <;> simp
    exact mem_unitaryGroup_iff.2 (h.symm ▸ hadamard_mul_self)
  · refine mem_unitaryGroup_iff.2 ?_
    change piEighth * star piEighth = 1
    rw [piEighth, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext x
    rw [Pi.star_apply, ← starRingEnd_apply, Complex.mul_conj']
    split_ifs
    · rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
    · rw [norm_one, Complex.ofReal_one, one_pow]
  · have h : star cnot = cnot := by
      ext x y
      rw [star_apply, cnot, of_apply, of_apply, apply_ite star, star_one, star_zero]
      congr 1
      refine propext ⟨fun h => ⟨h.1.symm, ?_⟩, fun h => ⟨h.1.symm, ?_⟩⟩ <;>
        rw [h.2, h.1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    exact mem_unitaryGroup_iff.2 (h.symm ▸ cnot_mul_self)

/-- The gate set of the Hadamard gate, the `π/8` gate and the controlled NOT gate is universal. -/
theorem isUniversalGateSet_standard : IsUniversalGateSet fun j =>
    (⟨(Register.standard j).1, (Register.standard j).2, Register.standard_mem_unitaryGroup j⟩ :
      Gate) :=
  isUniversalGateSet_of_standard fun j => ⟨j, rfl⟩

/-- **Universal gate sets approximate all unitary matrices.** A gate set is universal if and only if
for every unitary matrix `U` on `n` qubits and every `ε > 0` there is an `n`-qubit circuit whose
matrix times a complex number of absolute value `1` differs from `U` by less than `ε` in every
entry. -/
theorem isUniversalGateSet_iff_approximates : IsUniversalGateSet G ↔
    ∀ (n : ℕ), ∀ U ∈ unitaryGroup (Fin n → Bool) ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ (z : ℂ) (c : List (ι × ℕ)), ‖z‖ = 1 ∧
        ∀ x y, ‖(z • circuitMatrix G n c) x y - U x y‖ < ε := by
  constructor
  · intro h n U hU ε hε
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (U.det)⁻¹ (Fintype.card_pos (α := Fin n → Bool))
    have hd : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU)
    have hd0 : U.det ≠ 0 := norm_ne_zero_iff.1 (hd.symm ▸ one_ne_zero)
    have hw1 : ‖w‖ = 1 := by
      have h1 := congrArg norm hw
      rw [norm_pow, norm_inv, hd, inv_one] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) Fintype.card_ne_zero).1 h1
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw1.symm ▸ one_ne_zero)
    have hwU : w • U ∈ specialUnitaryGroup (Fin n → Bool) ℂ := by
      rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_smul, hw, inv_mul_cancel₀ hd0]
      refine ⟨?_, rfl⟩
      rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 hU, ← starRingEnd_apply,
        Complex.mul_conj', hw1, Complex.ofReal_one, one_pow, one_smul]
    obtain ⟨_, ⟨z, c, hz, rfl⟩, hc⟩ := (Metric.mem_closure_iff (α := Matrix _ _ ℂ)).1 (h n hwU) ε hε
    refine ⟨w⁻¹ * z, c, by rw [norm_mul, norm_inv, hw1, hz, inv_one, one_mul], fun x y => ?_⟩
    rw [dist_comm, dist_eq_norm, Matrix.norm_lt_iff hε] at hc
    have h1 : ((w⁻¹ * z) • circuitMatrix G n c) x y - U x y =
        w⁻¹ * (z • circuitMatrix G n c - w • U) x y := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp
    rw [h1, norm_mul, norm_inv, hw1, inv_one, one_mul]
    exact hc x y
  · intro h n U hU
    refine (Metric.mem_closure_iff (α := Matrix _ _ ℂ)).2 fun ε hε => ?_
    obtain ⟨z, c, hz, hc⟩ := h n U (mem_specialUnitaryGroup_iff.1 hU).1 ε hε
    refine ⟨_, ⟨z, c, hz, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, Matrix.norm_lt_iff hε]
    exact hc

end Quantum
