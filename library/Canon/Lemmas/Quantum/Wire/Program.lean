import Canon.Lemmas.Quantum.Wire.Classical

/-!
# Programs as permutations of the basis states of a register

A program, a list of controlled negations on wires of a register of `n` qubits, permutes the bit
strings of the register (`Wire.opsFun`); the program in the reverse order is the inverse
permutation. The wire circuit of the program sends the basis state of a bit string to the basis
state of its image, and the probability of a set of outcomes after the program is the
probability, before it, of the outcomes that the program sends into the set.
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

variable {n : ℕ}

/-- The values of all the wires `0, 1, …` given by a bit string of a register of `n` qubits:
the wires beyond the register hold `false`. -/
def extend (y : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then y ⟨i, h⟩ else false

/-- The value of a wire of the register. -/
theorem extend_val (y : Fin n → Bool) (i : Fin n) : extend y i = y i := by
  unfold extend
  rw [dif_pos i.2]

/-- The value of a wire of the register, given by its number. -/
theorem extend_of_lt (y : Fin n → Bool) {i : ℕ} (h : i < n) : extend y i = y ⟨i, h⟩ := by
  unfold extend
  rw [dif_pos h]

/-- The wires beyond the register hold `false`. -/
theorem extend_of_le (y : Fin n → Bool) {i : ℕ} (h : n ≤ i) : extend y i = false := by
  unfold extend
  rw [dif_neg (by omega)]

/-- The values of the wires of the register determine the bit string. -/
theorem extend_restrict (s : ℕ → Bool) (hs : ∀ i, n ≤ i → s i = false) :
    extend (fun i : Fin n => s i) = s := by
  funext i
  by_cases h : i < n
  · rw [extend_of_lt _ h]
  · rw [extend_of_le _ (by omega), hs i (by omega)]

/-- The effect of a program on the bit strings of a register of `n` qubits. -/
def opsFun (n : ℕ) (ops : List (List ℕ)) (y : Fin n → Bool) : Fin n → Bool :=
  fun i => runOps ops (extend y) i

/-- A program whose wires lie in the register leaves the wires beyond the register `false`. -/
theorem runOps_extend_of_le {ops : List (List ℕ)} (hops : ∀ op ∈ ops, ∀ a ∈ op, a < n)
    (y : Fin n → Bool) {i : ℕ} (h : n ≤ i) : runOps ops (extend y) i = false := by
  rw [runOps_of_forall_ne ops _ fun op hop c hc hic => ?_, extend_of_le y h]
  have := hops op hop c (List.mem_of_getLast? hc)
  omega

/-- The values of all the wires after a program whose wires lie in the register. -/
theorem extend_opsFun {ops : List (List ℕ)} (hops : ∀ op ∈ ops, ∀ a ∈ op, a < n)
    (y : Fin n → Bool) : extend (opsFun n ops y) = runOps ops (extend y) :=
  extend_restrict _ fun _ h => runOps_extend_of_le hops y h

/-- A program with distinct wires in each controlled negation is undone by the program in the
reverse order. -/
theorem runOps_reverse_runOps {ops : List (List ℕ)} (hops : ∀ op ∈ ops, op.Nodup)
    (s : ℕ → Bool) : runOps ops.reverse (runOps ops s) = s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.reverse_cons, runOps_append, runOps_cons op ops s,
      ih (fun op' h' => hops op' (List.mem_cons_of_mem _ h')), runOps_cons, runOps_nil,
      applyOp_applyOp (hops op List.mem_cons_self)]

/-- The program in the reverse order undoes the program on the bit strings of the register. -/
theorem opsFun_reverse_opsFun {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a < n) (y : Fin n → Bool) :
    opsFun n ops.reverse (opsFun n ops y) = y := by
  funext i
  unfold opsFun
  have h := extend_opsFun (fun op hop => (hops op hop).2) y
  unfold opsFun at h
  rw [h, runOps_reverse_runOps fun op hop => (hops op hop).1, extend_val]

/-- The program undoes the program in the reverse order on the bit strings of the register. -/
theorem opsFun_opsFun_reverse {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a < n) (y : Fin n → Bool) :
    opsFun n ops (opsFun n ops.reverse y) = y := by
  have h := opsFun_reverse_opsFun (ops := ops.reverse)
    (fun op hop => hops op (List.mem_reverse.1 hop)) y
  rwa [List.reverse_reverse] at h

/-- The permutation of the bit strings of a register made by a program. -/
def opsEquiv (n : ℕ) (ops : List (List ℕ)) (hops : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a < n) :
    Equiv.Perm (Fin n → Bool) where
  toFun := opsFun n ops
  invFun := opsFun n ops.reverse
  left_inv := opsFun_reverse_opsFun hops
  right_inv := opsFun_opsFun_reverse hops

section Circuit

variable {ι : Type*} (C : ι → Gate) (idx : ℕ → ι)

/-- The wire circuit of a program sends a state to the state whose amplitude at a bit string is
the former amplitude at the bit string from which the program leads to it. -/
theorem wireCircuitMatrix_ops_mulVec_apply (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k)
    (ops : List (List ℕ))
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (φ : (Fin n → Bool) → ℂ) (y : Fin n → Bool) :
    (wireCircuitMatrix C n (ops.map fun op => (idx op.length, op))).mulVec φ y =
      φ (opsFun n ops.reverse y) := by
  have h := wireCircuitMatrix_ops_mulVec C idx hidx n ops hops φ (extend y)
  have hy : (fun i : Fin n => extend y i) = y := funext fun i => extend_val y i
  rw [hy] at h
  exact h

/-- The wire circuit of a program sends the basis state of a bit string to the basis state of
its image under the program. -/
theorem wireCircuitMatrix_ops_mulVec_single (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k)
    (ops : List (List ℕ))
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (y₀ : Fin n → Bool) :
    (wireCircuitMatrix C n (ops.map fun op => (idx op.length, op))).mulVec (Pi.single y₀ 1) =
      Pi.single (opsFun n ops y₀) 1 := by
  have hops' : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a < n := fun op hop =>
    ⟨(hops op hop).2.2.1, (hops op hop).2.2.2⟩
  funext y
  rw [wireCircuitMatrix_ops_mulVec_apply C idx hidx ops hops, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [← h, opsFun_opsFun_reverse hops']
  · rw [h, opsFun_reverse_opsFun hops']

/-- The probability of a set of outcomes after a program: the sum, over the bit strings that the
program sends into the set, of the squared absolute values of the amplitudes before the
program. -/
theorem sum_indicator_normSq_ops_mulVec (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k)
    (ops : List (List ℕ))
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (φ : (Fin n → Bool) → ℂ) (A : Set (Fin n → Bool)) :
    (∑ y, A.indicator (fun y => Complex.normSq
      ((wireCircuitMatrix C n (ops.map fun op => (idx op.length, op))).mulVec φ y)) y) =
      ∑ y, (opsFun n ops ⁻¹' A).indicator (fun y => Complex.normSq (φ y)) y := by
  have hops' : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a < n := fun op hop =>
    ⟨(hops op hop).2.2.1, (hops op hop).2.2.2⟩
  rw [← Equiv.sum_comp (opsEquiv n ops hops')]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (opsEquiv n ops hops') y = opsFun n ops y := rfl
  rw [h1]
  by_cases hy : opsFun n ops y ∈ A
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ opsFun n ops ⁻¹' A from hy),
      wireCircuitMatrix_ops_mulVec_apply C idx hidx ops hops, opsFun_reverse_opsFun hops']
  · rw [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (show y ∉ opsFun n ops ⁻¹' A from hy)]

end Circuit

end Wire

end Quantum
