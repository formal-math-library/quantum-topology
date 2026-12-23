import Canon.Computability.Quantum.Circuit
import Canon.Lemmas.Quantum.Register.Standard

/-!
# Gates on registers of bits

The proof that the Hadamard, `π/8` and controlled NOT matrices are universal uses matrices indexed
by bit strings with values in `Bool`. Up to this index set they are the official gates, and the
matrices `Id_p ⊗ g ⊗ Id_q` of the proof are the official placements of the gates.

## Main definitions

* `Published3.Links.QuantumRegister.bitMatrix M`: the matrix `M` on bit strings of Booleans.

## Main results

* `Published3.Links.QuantumRegister.bitMatrix_hadamard`
* `Published3.Links.QuantumRegister.bitMatrix_tGate`
* `Published3.Links.QuantumRegister.bitMatrix_cnot`
* `Published3.Links.QuantumRegister.range_standard`
* `Published3.Links.QuantumRegister.placed_eq_range`
-/

namespace Published3.Links.QuantumRegister

open Quantum.Register

/-- Bit strings of Booleans and of elements of `Fin 2`. -/
def bits (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- A matrix on `n` qubits, indexed by bit strings of Booleans. -/
def bitMatrix {n : ℕ} (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  M.submatrix (bits n) (bits n)

/-- An official gate as a matrix indexed by bit strings of Booleans. -/
def gateMatrix (g : QuantumComputing.Gate) : Σ k : ℕ, Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  ⟨g.1, bitMatrix g.2⟩

/-- **The Hadamard gate** of the proofs is the official one. -/
theorem bitMatrix_hadamard : bitMatrix (QuantumComputing.hadamard : Matrix _ _ ℂ) = hadamard := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, bitMatrix, bits, QuantumComputing.hadamard,
    QuantumComputing.unitaryReindex, hadamard, finTwoEquiv]

/-- **The `T` gate**: the `π/8` matrix of the proofs is the official one. -/
theorem bitMatrix_tGate : bitMatrix (QuantumComputing.tGate : Matrix _ _ ℂ) = piEighth := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, bitMatrix, bits, QuantumComputing.tGate,
    QuantumComputing.unitaryReindex, piEighth, finTwoEquiv, Matrix.diagonal_apply, funext_iff]

/-- **The controlled NOT gate** of the proofs is the official one. -/
theorem bitMatrix_cnot : bitMatrix (QuantumComputing.cnot : Matrix _ _ ℂ) = cnot := by
  ext x y
  revert x y
  have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := rfl
  have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := rfl
  have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 := rfl
  have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := rfl
  simp [forall_fin_two_bool, bitMatrix, bits, QuantumComputing.cnot,
    QuantumComputing.unitaryReindex, cnot, finTwoEquiv, h00, h01, h10, h11]

/-- **The standard gate set.** The family of the proofs consists of the official gates. -/
theorem range_standard : Set.range standard = gateMatrix '' QuantumComputing.standardGateSet := by
  have h1 : gateMatrix ⟨1, QuantumComputing.hadamard⟩ = ⟨1, hadamard⟩ :=
    congrArg (Sigma.mk 1) bitMatrix_hadamard
  have h2 : gateMatrix ⟨1, QuantumComputing.tGate⟩ = ⟨1, piEighth⟩ :=
    congrArg (Sigma.mk 1) bitMatrix_tGate
  have h3 : gateMatrix ⟨2, QuantumComputing.cnot⟩ = ⟨2, cnot⟩ :=
    congrArg (Sigma.mk 2) bitMatrix_cnot
  rw [QuantumComputing.standardGateSet, Set.image_insert_eq, Set.image_pair, h1, h2, h3, standard,
    Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]

/-- The entries of a placed official gate. -/
private theorem toMatrix_apply {S : QuantumComputing.GateSet} {n : ℕ}
    (P : QuantumComputing.GatePlacement S n) (x y : Fin n → Fin 2) :
    P.toMatrix x y = if (P.split x).1.1 = (P.split y).1.1 ∧ (P.split x).2 = (P.split y).2 then
      (P.gate.1.2 : Matrix _ _ ℂ) (P.split x).1.2 (P.split y).1.2 else 0 := by
  have h : P.toMatrix x y = (1 : Matrix _ _ ℂ) (P.split x).1.1 (P.split y).1.1 *
    (P.gate.1.2 : Matrix _ _ ℂ) (P.split x).1.2 (P.split y).1.2 *
      (1 : Matrix _ _ ℂ) (P.split x).2 (P.split y).2 := rfl
  rw [h, Matrix.one_apply, Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul, ite_mul, zero_mul,
    mul_ite, mul_one, mul_zero]

/-- Two bit strings agree on the parts of a placement before and after the gate exactly when they
agree outside the qubits of the gate. -/
private theorem split_eq_iff {S : QuantumComputing.GateSet} {n : ℕ}
    (P : QuantumComputing.GatePlacement S n) (x y : Fin n → Bool) :
    ((P.split (bits n x)).1.1 = (P.split (bits n y)).1.1 ∧
      (P.split (bits n x)).2 = (P.split (bits n y)).2) ↔
      ∀ i : Fin n, (i : ℕ) < P.offset ∨ P.offset + (P.gate.1.1 : ℕ) ≤ i → x i = y i := by
  refine ⟨fun ⟨h1, h2⟩ i hi => finTwoEquiv.symm.injective ?_, fun h =>
    ⟨funext fun i => congrArg finTwoEquiv.symm (h _ (Or.inl i.isLt)),
      funext fun i => congrArg finTwoEquiv.symm (h _ (Or.inr (Nat.le_add_right _ _)))⟩⟩
  rcases hi with hi | hi
  · exact congrFun h1 ⟨i, hi⟩
  · have hfits := P.fits
    obtain ⟨i, hin⟩ := i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact congrFun h2 ⟨j, by omega⟩

/-- A placed official gate is the placed matrix of the gate. -/
theorem bitMatrix_toMatrix {S : QuantumComputing.GateSet} {n : ℕ}
    (P : QuantumComputing.GatePlacement S n) :
    bitMatrix P.toMatrix = place (gateMatrix P.gate).2 n P.offset (Nat.le.intro P.fits) :=
  Matrix.ext fun x y => (toMatrix_apply P _ _).trans (if_congr (split_eq_iff P x y) rfl rfl)

/-- **Placed gates.** When a family `G` consists of the gates of a set `S`, the matrices
`Id_p ⊗ g ⊗ Id_q` of the proofs on `n` qubits are the official placements of the gates. -/
theorem placed_eq_range {ι : Type*} {G : ι → Σ k : ℕ, Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    {S : QuantumComputing.GateSet} (hG : Set.range G = gateMatrix '' S) (n : ℕ) :
    placed G n = Set.range fun P : QuantumComputing.GatePlacement S n => bitMatrix P.toMatrix := by
  have key : ∀ a b : Σ k : ℕ, Matrix (Fin k → Bool) (Fin k → Bool) ℂ, a = b → ∀ p h h',
      place a.2 n p h = place b.2 n p h' := by
    rintro a _ rfl p h h'
    rfl
  ext M
  constructor
  · rintro ⟨i, p, h, rfl⟩
    obtain ⟨g, hg, hgi⟩ : G i ∈ gateMatrix '' S := hG ▸ Set.mem_range_self i
    have h' : p + (g.1 : ℕ) ≤ n := (congrArg (fun a => p + a.1) hgi).trans_le h
    exact ⟨⟨⟨g, hg⟩, p, n - (p + g.1), Nat.add_sub_cancel' h'⟩,
      (bitMatrix_toMatrix _).trans (key _ _ hgi _ _ _)⟩
  · rintro ⟨P, rfl⟩
    obtain ⟨i, hi⟩ : gateMatrix P.gate ∈ Set.range G := hG ▸ Set.mem_image_of_mem _ P.gate.2
    have h : P.offset + (G i).1 ≤ n :=
      (congrArg (fun a => P.offset + a.1) hi).trans_le (Nat.le.intro P.fits)
    exact ⟨i, P.offset, h, (bitMatrix_toMatrix P).trans (key _ _ hi.symm _ _ _)⟩

end Published3.Links.QuantumRegister
