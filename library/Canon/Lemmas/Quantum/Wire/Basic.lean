import Canon.Lemmas.Complexity.CircuitAcceptance.Copies
import Canon.Lemmas.Complexity.CircuitAcceptance.Soundness

/-!
# Circuits whose gates are applied to arbitrary wires

A circuit of `Quantum.circuitMatrix` places each gate on consecutive qubits. Here a step names
the wires of its gate one by one, in any order and anywhere in the register.

* `Quantum.Wire.IsValid k n ws`: the list `ws` names `k` distinct wires of a register of `n`
  qubits.
* `Quantum.wireStepMatrix H n (i, ws)`: the gate `H i` applied to the wires `ws`.
* `Quantum.wireCircuitMatrix H n c`: the composite of the steps of `c`, the first step of the
  list being applied first.
* `Quantum.Wire.moveMatrix σ`: the matrix that moves the content of each wire `i` to the wire
  `σ i`; conjugation by it renames the wires of a gate (`moveMatrix_mul_opAt_mul`).
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

/-- The list `ws` names the wires of a gate on `k` qubits in a register of `n` qubits: it has
`k` members, they are distinct, and each of them is a wire of the register. -/
def IsValid (k n : ℕ) (ws : List ℕ) : Prop :=
  ws.length = k ∧ ws.Nodup ∧ ∀ a ∈ ws, a < n

instance IsValid.instDecidable (k n : ℕ) (ws : List ℕ) : Decidable (IsValid k n ws) := by
  unfold IsValid
  infer_instance

/-- The wires of a valid list, as a map from the qubits of the gate to the wires of the
register: the qubit `m` of the gate goes to the wire `ws[m]`. -/
def toFun {k n : ℕ} {ws : List ℕ} (h : IsValid k n ws) : Fin k → Fin n :=
  fun m => ⟨ws[m.1]'(by rw [h.1]; exact m.2), h.2.2 _ (List.getElem_mem _)⟩

/-- The value of the map of a valid list of wires. -/
theorem toFun_val {k n : ℕ} {ws : List ℕ} (h : IsValid k n ws) (m : Fin k) :
    (toFun h m : ℕ) = ws[m.1]'(by rw [h.1]; exact m.2) :=
  rfl

/-- The map of a valid list of wires is injective. -/
theorem toFun_injective {k n : ℕ} {ws : List ℕ} (h : IsValid k n ws) :
    Function.Injective (toFun h) := by
  intro m m' hmm
  have h1 : ws[m.1]'(by rw [h.1]; exact m.2) = ws[m'.1]'(by rw [h.1]; exact m'.2) :=
    congrArg Fin.val hmm
  exact Fin.ext ((List.Nodup.getElem_inj_iff h.2.1).1 h1)

end Wire

/-- The matrix of one step `(i, ws)` of a wire circuit on `n` qubits over the gates `H`: the
gate `H i` applied to the wires `ws[0], ws[1], …` of the register, the qubit `m` of the gate
being the wire `ws[m]`. A step whose list of wires is not valid for its gate is the identity. -/
noncomputable def wireStepMatrix {ι : Type*} (H : ι → Gate) (n : ℕ) (s : ι × List ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if h : Wire.IsValid (H s.1).1 n s.2 then opAt (H s.1).2.1 (Wire.toFun h) else 1

/-- The matrix of a wire circuit on `n` qubits over the gates `H`: the composite of the matrices
of its steps, the first step of the list being applied first. -/
noncomputable def wireCircuitMatrix {ι : Type*} (H : ι → Gate) (n : ℕ) :
    List (ι × List ℕ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | s :: c => wireCircuitMatrix H n c * wireStepMatrix H n s

section Circuit

variable {ι : Type*} (H : ι → Gate) (n : ℕ)

/-- The wire circuit without steps is the identity. -/
theorem wireCircuitMatrix_nil : wireCircuitMatrix H n [] = 1 :=
  rfl

/-- The first step of a wire circuit is applied first. -/
theorem wireCircuitMatrix_cons (s : ι × List ℕ) (c : List (ι × List ℕ)) :
    wireCircuitMatrix H n (s :: c) = wireCircuitMatrix H n c * wireStepMatrix H n s :=
  rfl

/-- The matrix of a concatenation of wire circuits: the first part is applied first. -/
theorem wireCircuitMatrix_append (c c' : List (ι × List ℕ)) :
    wireCircuitMatrix H n (c ++ c') = wireCircuitMatrix H n c' * wireCircuitMatrix H n c := by
  induction c with
  | nil => simp [wireCircuitMatrix]
  | cons s c ih => simp only [List.cons_append, wireCircuitMatrix, ih, mul_assoc]

/-- The matrix of a valid wire step. -/
theorem wireStepMatrix_of_isValid {s : ι × List ℕ} (h : Wire.IsValid (H s.1).1 n s.2) :
    wireStepMatrix H n s = opAt (H s.1).2.1 (Wire.toFun h) :=
  dif_pos h

end Circuit

namespace Wire

variable {n : ℕ}

/-- The matrix that moves the content of each wire `i` of a register to the wire `σ i`: it sends
the basis state of a bit string `y` to the basis state of `y ∘ σ⁻¹`. -/
def moveMatrix (σ : Equiv.Perm (Fin n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => if x = y ∘ σ.symm then 1 else 0

/-- Moving the wires by the identity does nothing. -/
theorem moveMatrix_one : moveMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  have h : y ∘ ((1 : Equiv.Perm (Fin n)).symm : Fin n → Fin n) = y := rfl
  simp [moveMatrix, Matrix.one_apply, h]

/-- A product with a move of the wires on the left: the row is read after the move. -/
theorem moveMatrix_mul_apply (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (moveMatrix σ * A) x y = A (x ∘ σ) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ)]
  · have : x = (x ∘ σ) ∘ σ.symm := by
      funext i
      simp
    simp [moveMatrix, ← this]
  · intro z _ hz
    have : x ≠ z ∘ σ.symm := by
      rintro rfl
      apply hz
      funext i
      simp
    simp [moveMatrix, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A product with a move of the wires on the right: the column is read before the move. -/
theorem mul_moveMatrix_apply (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (A * moveMatrix σ) x y = A x (y ∘ σ.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ σ.symm)]
  · simp [moveMatrix]
  · intro z _ hz
    simp [moveMatrix, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Moving the wires by a product of permutations: the right factor moves first. -/
theorem moveMatrix_mul (σ τ : Equiv.Perm (Fin n)) :
    moveMatrix (σ * τ) = moveMatrix σ * moveMatrix τ := by
  ext x y
  rw [moveMatrix_mul_apply]
  simp only [moveMatrix, Matrix.of_apply]
  have : x = y ∘ (σ * τ).symm ↔ x ∘ σ = y ∘ τ.symm := by
    constructor
    · rintro rfl
      funext i
      simp [Equiv.Perm.mul_def]
    · intro h
      funext i
      have := congrFun h (σ.symm i)
      simpa [Equiv.Perm.mul_def] using this
  simp only [this]

/-- Moving the wires and moving them back does nothing. -/
theorem moveMatrix_mul_inv (σ : Equiv.Perm (Fin n)) :
    moveMatrix σ * moveMatrix σ⁻¹ = 1 := by
  rw [← moveMatrix_mul, mul_inv_cancel, moveMatrix_one]

/-- Conjugation by a move of the wires renames the wires of a gate: moving the wires back by
`σ`, applying a gate to the wires `ι m` and moving the wires by `σ` applies the gate to the
wires `σ (ι m)`. -/
theorem moveMatrix_mul_opAt_mul {k : ℕ} (σ : Equiv.Perm (Fin n))
    (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (w : Fin k → Fin n) :
    moveMatrix σ * opAt g w * moveMatrix σ⁻¹ = opAt g (fun m => σ (w m)) := by
  ext x y
  rw [mul_moveMatrix_apply, moveMatrix_mul_apply, opAt_apply, opAt_apply]
  have hsymm : (σ⁻¹ : Equiv.Perm (Fin n)).symm = σ := rfl
  rw [hsymm]
  have hiff : (∀ e : Fin n, (∀ m, w m ≠ e) → (x ∘ σ) e = (y ∘ σ) e) ↔
      ∀ e : Fin n, (∀ m, σ (w m) ≠ e) → x e = y e := by
    constructor
    · intro h e he
      have := h (σ.symm e) fun m hm => he m (by rw [hm]; simp)
      simpa using this
    · intro h e he
      exact h (σ e) fun m hm => he m (σ.injective hm)
  by_cases hc : ∀ e : Fin n, (∀ m, σ (w m) ≠ e) → x e = y e
  · rw [if_pos hc, if_pos (hiff.2 hc)]
    rfl
  · rw [if_neg hc, if_neg fun h' => hc (hiff.1 h')]

end Wire

end Quantum
