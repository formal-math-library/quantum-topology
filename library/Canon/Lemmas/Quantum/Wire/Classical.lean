import Canon.Lemmas.Quantum.Wire.Basic

/-!
# Reversible programs on the wires of a register

A classical reversible program is a list of controlled negations. A controlled negation is given
by the list of its wires: the last wire is negated when all the others hold `true`. So `[c]`
is a NOT, `[a, c]` a controlled NOT and `[a, b, c]` a Toffoli gate.

* `Quantum.Wire.applyOp op s`, `Quantum.Wire.runOps ops s`: the effect of a controlled negation
  and of a program on the values `s : ℕ → Bool` of all the wires.
* `Quantum.Wire.mcxPerm k`, `Quantum.Wire.mcxGate k`: the negation of the last of `k + 1` qubits
  controlled by the `k` others, as a permutation of bit strings and as a gate.
* `Quantum.Wire.wireCircuitMatrix_ops_mulVec`: the wire circuit of a program sends a state to
  the state whose amplitude at the values `s` is the former amplitude at the values from which
  the program leads to `s`.
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

/-- The effect of a controlled negation on the values of the wires: the last wire of the list
`op` is negated when all the other wires of the list hold `true`; the empty list does nothing. -/
def applyOp (op : List ℕ) (s : ℕ → Bool) : ℕ → Bool :=
  match op.getLast? with
  | none => s
  | some c => Function.update s c (xor (s c) (op.dropLast.all s))

/-- The effect of a program, a list of controlled negations, on the values of the wires: the
first member of the list acts first. -/
def runOps (ops : List (List ℕ)) (s : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun s op => applyOp op s) s

/-- The empty program does nothing. -/
@[simp]
theorem runOps_nil (s : ℕ → Bool) : runOps [] s = s :=
  rfl

/-- The first controlled negation of a program acts first. -/
@[simp]
theorem runOps_cons (op : List ℕ) (ops : List (List ℕ)) (s : ℕ → Bool) :
    runOps (op :: ops) s = runOps ops (applyOp op s) :=
  rfl

/-- The first part of a concatenated program acts first. -/
theorem runOps_append (ops ops' : List (List ℕ)) (s : ℕ → Bool) :
    runOps (ops ++ ops') s = runOps ops' (runOps ops s) := by
  simp [runOps, List.foldl_append]

/-- A NOT on the wire `c`. -/
theorem applyOp_singleton (c : ℕ) (s : ℕ → Bool) :
    applyOp [c] s = Function.update s c (!s c) := by
  simp [applyOp]

/-- A controlled NOT with the control `a` and the target `c`. -/
theorem applyOp_pair (a c : ℕ) (s : ℕ → Bool) :
    applyOp [a, c] s = Function.update s c (xor (s c) (s a)) := by
  simp [applyOp]

/-- A controlled negation changes no wire but its last one. -/
theorem applyOp_of_ne {op : List ℕ} (s : ℕ → Bool) {i : ℕ} (hi : ∀ c ∈ op.getLast?, i ≠ c) :
    applyOp op s i = s i := by
  unfold applyOp
  cases h : op.getLast? with
  | none => rfl
  | some c =>
    have : i ≠ c := hi c (by rw [h]; exact rfl)
    simp [Function.update_of_ne this]

/-- A controlled negation changes no wire outside its list. -/
theorem applyOp_of_notMem {op : List ℕ} (s : ℕ → Bool) {i : ℕ} (hi : i ∉ op) :
    applyOp op s i = s i :=
  applyOp_of_ne s fun _ hc h => hi (h ▸ List.mem_of_getLast? hc)

/-- The value of the last wire after a controlled negation. -/
theorem applyOp_getLast {op : List ℕ} (h : op ≠ []) (s : ℕ → Bool) :
    applyOp op s (op.getLast h) = xor (s (op.getLast h)) (op.dropLast.all s) := by
  unfold applyOp
  rw [List.getLast?_eq_some_getLast h]
  simp

/-- A program changes no wire that is not the last wire of one of its controlled negations. -/
theorem runOps_of_forall_ne (ops : List (List ℕ)) (s : ℕ → Bool) {i : ℕ}
    (hi : ∀ op ∈ ops, ∀ c ∈ op.getLast?, i ≠ c) : runOps ops s i = s i := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [runOps_cons, ih _ fun op' h' => hi op' (List.mem_cons_of_mem _ h'),
      applyOp_of_ne s (hi op List.mem_cons_self)]

/-- A controlled negation with distinct wires, done twice, does nothing. -/
theorem applyOp_applyOp {op : List ℕ} (hnd : op.Nodup) (s : ℕ → Bool) :
    applyOp op (applyOp op s) = s := by
  rcases List.eq_nil_or_concat op with rfl | ⟨l, c, rfl⟩
  · rfl
  · have hc : c ∉ l := by
      rw [List.concat_eq_append] at hnd
      intro h
      exact (List.disjoint_of_nodup_append hnd) h (List.mem_singleton_self c)
    have hall : ∀ t : ℕ → Bool, (∀ a ∈ l, t a = s a) → l.all t = l.all s := by
      intro t ht
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun a ha => by rw [ht a ha]
    funext i
    simp only [applyOp, List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat]
    by_cases hi : i = c
    · subst hi
      rw [Function.update_self, Function.update_self,
        hall (Function.update s i (xor (s i) (l.all s))) fun a ha =>
          Function.update_of_ne (fun h : a = i => hc (h ▸ ha)) _ _]
      cases s i <;> cases l.all s <;> rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- The negation of the last of `k + 1` qubits when the `k` others hold `true`, as a permutation
of the bit strings. For `k = 0, 1, 2` it is the NOT, the controlled NOT and the Toffoli gate. -/
def mcxPerm (k : ℕ) : Equiv.Perm (Fin (k + 1) → Bool) :=
  Function.Involutive.toPerm
    (fun x => Function.update x (Fin.last k)
      (xor (x (Fin.last k)) (decide (∀ j : Fin k, x j.castSucc = true))))
    (fun x => by
      funext i
      have hctl : ∀ (v : Bool) (j : Fin k),
          Function.update x (Fin.last k) v j.castSucc = x j.castSucc := fun v j =>
        Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _
      by_cases hi : i = Fin.last k
      · subst hi
        simp only [Function.update_self, hctl]
        cases x (Fin.last k) <;> cases decide (∀ j : Fin k, x j.castSucc = true) <;> rfl
      · simp only [Function.update_of_ne hi])

/-- The value of the controlled negation of `k + 1` qubits on a bit string. -/
theorem mcxPerm_apply (k : ℕ) (x : Fin (k + 1) → Bool) :
    mcxPerm k x = Function.update x (Fin.last k)
      (xor (x (Fin.last k)) (decide (∀ j : Fin k, x j.castSucc = true))) :=
  rfl

/-- The controlled negation of `k + 1` qubits is its own inverse. -/
theorem mcxPerm_symm (k : ℕ) : (mcxPerm k).symm = mcxPerm k :=
  rfl

/-- The gate that negates the last of `k + 1` qubits when the `k` others hold `true`. -/
def mcxGate (k : ℕ) : Gate := permGate (mcxPerm k)

/-- One controlled negation: the gate applied to the wires of the list `op` sends a state to the
state whose amplitude at the values `s` of the wires is the former amplitude at the values
`applyOp op s`. -/
theorem opAt_mcxPerm_mulVec {k n : ℕ} {op : List ℕ} (h : IsValid (k + 1) n op)
    (φ : (Fin n → Bool) → ℂ) (s : ℕ → Bool) :
    (opAt (permMatrix (mcxPerm k)) (toFun h)).mulVec φ (fun i => s i) =
      φ fun i => applyOp op s i := by
  rw [opAt_permMatrix_mulVec _ (toFun_injective h), mcxPerm_symm]
  congr 1
  have hne : op ≠ [] := by
    intro h0
    have := h.1
    rw [h0] at this
    simp at this
  have hlast : (toFun h (Fin.last k) : ℕ) = op.getLast hne := by
    rw [toFun_val, List.getLast_eq_getElem]
    congr 1
    simp [h.1]
  have hall : (decide (∀ j : Fin k, s (toFun h j.castSucc) = true)) = op.dropLast.all s := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
    constructor
    · intro hj a ha
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem ha
      have hjk : j < k := by
        have := h.1
        simp only [List.length_dropLast] at hj'
        omega
      have := hj ⟨j, hjk⟩
      rw [List.getElem_dropLast]
      exact this
    · intro ha j
      apply ha
      have hj' : (j : ℕ) < op.dropLast.length := by
        simp only [List.length_dropLast, h.1]
        exact j.2
      have : (toFun h j.castSucc : ℕ) = op.dropLast[(j : ℕ)] := by
        rw [List.getElem_dropLast]
        rfl
      rw [this]
      exact List.getElem_mem hj'
  funext i
  by_cases hi : ∃ m, toFun h m = i
  · obtain ⟨m, rfl⟩ := hi
    rw [override_apply (toFun_injective h), mcxPerm_apply]
    by_cases hm : m = Fin.last k
    · subst hm
      rw [Function.update_self, hlast, applyOp_getLast hne, ← hlast, hall]
    · rw [Function.update_of_ne hm]
      refine (applyOp_of_ne s fun c hc hmc => hm ?_).symm
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hc
      exact toFun_injective h (Fin.ext (by rw [hmc, hlast, hc]))
  · rw [override_of_forall_ne _ _ fun m hm => hi ⟨m, hm⟩]
    refine (applyOp_of_notMem s fun hmem => hi ?_).symm
    obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hmem
    exact ⟨⟨j, by rw [← h.1]; exact hj⟩, Fin.ext hji⟩

/-- The wire circuit of a program: over gates `C` in which the controlled negation of `k + 1`
qubits has the index `idx (k + 1)`, for `k + 1 ≤ 3`, the wire circuit with the step
`(idx op.length, op)` for each member `op` of the program sends a state to the state whose
amplitude at the values `s` of the wires is the former amplitude at the values from which the
program leads to `s`, that is the values `runOps ops.reverse s`. -/
theorem wireCircuitMatrix_ops_mulVec {ι : Type*} (C : ι → Gate) (idx : ℕ → ι)
    (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k) (n : ℕ) (ops : List (List ℕ))
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (φ : (Fin n → Bool) → ℂ) (s : ℕ → Bool) :
    (wireCircuitMatrix C n (ops.map fun op => (idx op.length, op))).mulVec φ (fun i => s i) =
      φ fun i => runOps ops.reverse s i := by
  induction ops generalizing φ s with
  | nil => simp [wireCircuitMatrix]
  | cons op ops ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hops op List.mem_cons_self
    obtain ⟨k, hk⟩ : ∃ k, op.length = k + 1 :=
      ⟨op.length - 1, by have := List.length_pos_iff.2 h1; omega⟩
    have hC : C (idx op.length) = mcxGate k := by
      rw [hk]
      exact hidx k (by omega)
    have hvalid : IsValid (k + 1) n op := ⟨hk, h3, h4⟩
    have hstep : wireStepMatrix C n (idx op.length, op) =
        opAt (permMatrix (mcxPerm k)) (toFun hvalid) := by
      have key : ∀ g : Gate, g = mcxGate k →
          (if h : IsValid g.1 n op then opAt g.2.1 (toFun h) else 1) =
            opAt (permMatrix (mcxPerm k)) (toFun hvalid) := by
        rintro g rfl
        rw [dif_pos (show IsValid (mcxGate k).1 n op from hvalid)]
        rfl
      exact key _ hC
    rw [List.map_cons, wireCircuitMatrix_cons, ← Matrix.mulVec_mulVec,
      ih (fun op' h' => hops op' (List.mem_cons_of_mem _ h')), hstep, opAt_mcxPerm_mulVec,
      List.reverse_cons, runOps_append]
    rfl

end Wire

end Quantum
