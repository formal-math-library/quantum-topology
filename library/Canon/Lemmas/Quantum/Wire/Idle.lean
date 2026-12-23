import Canon.Lemmas.Quantum.Wire.Control

/-!
# Wire circuits over gates with an idle qubit

When every gate `H i` of a wire circuit is the gate `C i` with an idle first qubit
(`Wire.idleGate`), and every step puts the idle qubit on one wire `z` that holds `false` and that
no step uses otherwise, the circuit acts on the states in which `z` holds `false` as the wire
circuit over the gates `C` without the wire `z` (`wireCircuitMatrix_idle_mulVec`).
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

variable {ι : Type*} (H C : ι → Gate) {n z : ℕ}

/-- A list of wires of the register, with a further wire of the register put in front, is
valid for a gate with one more qubit. -/
theorem IsValid.cons {k : ℕ} {ws : List ℕ} (h : IsValid k n ws) (hz : z < n) (hzs : z ∉ ws) :
    IsValid (k + 1) n (z :: ws) :=
  ⟨by rw [List.length_cons, h.1], List.nodup_cons.2 ⟨hzs, h.2.1⟩, fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hz
    · exact h.2.2 a ha⟩

/-- The first wire of a list with a wire put in front. -/
theorem toFun_cons_zero {k : ℕ} {ws : List ℕ} (h : IsValid (k + 1) n (z :: ws)) (hz : z < n) :
    toFun h 0 = ⟨z, hz⟩ :=
  Fin.ext rfl

/-- The other wires of a list with a wire put in front. -/
theorem toFun_cons_succ {k : ℕ} {ws : List ℕ} (h : IsValid (k + 1) n (z :: ws))
    (h' : IsValid k n ws) (m : Fin k) : toFun h m.succ = toFun h' m :=
  Fin.ext rfl

/-- One step of a wire circuit over gates with an idle qubit on the wire `z`: on a state in
which `z` holds `false` it is the step without the idle qubit. -/
theorem wireStepMatrix_idle_mulVec (hz : z < n) {s : ι × List ℕ}
    (hH : H s.1 = idleGate (C s.1)) (hv : IsValid (C s.1).1 n s.2) (hzs : z ∉ s.2)
    {φ : (Fin n → Bool) → ℂ} (hφ : ∀ y, y ⟨z, hz⟩ ≠ false → φ y = 0) :
    (wireStepMatrix H n (s.1, z :: s.2)).mulVec φ = (wireStepMatrix C n s).mulVec φ := by
  have hv' : IsValid ((C s.1).1 + 1) n (z :: s.2) := hv.cons hz hzs
  have key : ∀ g : Gate, g = idleGate (C s.1) →
      (if h : IsValid g.1 n (z :: s.2) then opAt g.2.1 (toFun h) else 1).mulVec φ =
        (opAt (C s.1).2.1 (toFun hv)).mulVec φ := by
    rintro g rfl
    rw [dif_pos (show IsValid (idleGate (C s.1)).1 n (z :: s.2) from hv')]
    have h1 := opAt_idle_mulVec (C s.1).2.1 (toFun_injective hv') (φ := φ) (by
      rw [toFun_cons_zero hv' hz]
      exact hφ)
    have h2 : (fun m : Fin (C s.1).1 => toFun hv' m.succ) = toFun hv :=
      funext fun m => toFun_cons_succ hv' hv m
    rw [h2] at h1
    exact h1
  rw [wireStepMatrix_of_isValid C n hv]
  exact key _ hH

/-- A wire circuit over gates with an idle qubit, all idle qubits on the wire `z`: on a state in
which `z` holds `false` it is the wire circuit without the idle qubits. -/
theorem wireCircuitMatrix_idle_mulVec (hz : z < n) (c : List (ι × List ℕ))
    (hc : ∀ s ∈ c, H s.1 = idleGate (C s.1) ∧ IsValid (C s.1).1 n s.2 ∧ z ∉ s.2)
    {φ : (Fin n → Bool) → ℂ} (hφ : ∀ y, y ⟨z, hz⟩ ≠ false → φ y = 0) :
    (wireCircuitMatrix H n (c.map fun s => (s.1, z :: s.2))).mulVec φ =
      (wireCircuitMatrix C n c).mulVec φ := by
  induction c generalizing φ with
  | nil => rfl
  | cons s c ih =>
    obtain ⟨hH, hv, hzs⟩ := hc s List.mem_cons_self
    have hstep := wireStepMatrix_idle_mulVec H C hz hH hv hzs hφ
    have hφ' : ∀ y, y ⟨z, hz⟩ ≠ false → (wireStepMatrix C n s).mulVec φ y = 0 := by
      rw [wireStepMatrix_of_isValid C n hv]
      refine opAt_mulVec_eq_zero_of_ne _ (toFun_injective hv) (fun m hm => hzs ?_) hφ
      have h1 : (toFun hv m : ℕ) = z := congrArg Fin.val hm
      rw [← h1, toFun_val]
      exact List.getElem_mem _
    rw [List.map_cons, wireCircuitMatrix_cons, wireCircuitMatrix_cons, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hstep,
      ih (fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')) hφ']

end Wire

end Quantum
