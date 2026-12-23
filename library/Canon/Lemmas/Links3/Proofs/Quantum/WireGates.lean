import Canon.Lemmas.Quantum.Wire.Classical
import Canon.Lemmas.Quantum.Wire.Control
import Canon.Published3.Quantum.ControlledGate
import Canon.Published3.Quantum.GateOnWires
import Canon.Published3.Quantum.ReversibleCircuit

/-!
# Gates on the wires of a register

Proofs in the library apply gates to the wires of a register that are named in a list, and write
reversible programs as lists of controlled negations, each of them a list of wires whose last member
is the target. These gates and programs are the official ones.

## Main results

In the namespace `Published3.Links.WireGates`:

* `fork_eq`, `ctrl_eq`, `ctrlGate_eq`: quantum multiplexors and controlled gates.
* `wireStepMatrix_eq`, `gateOnWires_eq`: a gate applied to chosen wires.
* `mcxPerm_eq`, `mcxGate_eq`: the controlled NOT gates with several controls.
* `applyOp_eq`, `runOps_eq`: reversible programs; no controlled negation has its target among its
  controls there (`injective_applyOp_iff`).
-/

open Quantum Quantum.Wire Complexity.CircuitAcceptance

namespace Published3.Links.WireGates

section Control

variable {k : ℕ}

/-- **Quantum multiplexors**: a matrix that reads its first qubit is the official multiplexor. -/
theorem fork_eq (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    fork g₀ g₁ = Published3.Quantum.multiplexor g₀ g₁ :=
  Matrix.ext fun x y => fork_apply g₀ g₁ x y

/-- **Controlled operators** are the official ones. -/
theorem ctrl_eq (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    ctrl g = Published3.Quantum.controlled g :=
  fork_eq 1 g

/-- **Controlled gates** are the official ones. -/
theorem ctrlGate_eq (g : Gate) : ctrlGate g = Published3.Quantum.controlledGate g :=
  congrArg (Sigma.mk (g.1 + 1)) (Subtype.ext (ctrl_eq g.2.1))

end Control

section Wires

variable {ι : Type*} (H : ι → Gate) {n : ℕ}

/-- **Gates on chosen wires**: a step with a valid list of wires is the official operator that
applies the gate to these wires. -/
theorem wireStepMatrix_eq {i : ι} {ws : List ℕ} (h : IsValid (H i).1 n ws) :
    wireStepMatrix H n (i, ws) =
      Published3.Quantum.gateOnWires ⟨toFun h, toFun_injective h⟩ (H i).2.1 := by
  rw [wireStepMatrix_of_isValid H n (s := (i, ws)) h]
  ext x y
  rw [opAt, Published3.Quantum.gateOnWires, Matrix.of_apply, Matrix.of_apply]
  congr!

/-- A step with a list of wires that is not valid does nothing. -/
theorem wireStepMatrix_eq_one {i : ι} {ws : List ℕ} (h : ¬IsValid (H i).1 n ws) :
    wireStepMatrix H n (i, ws) = 1 :=
  dif_neg h

/-- Every official operator that applies a gate to chosen wires is a step with a list of wires. -/
theorem gateOnWires_eq (i : ι) (w : Fin (H i).1 ↪ Fin n) :
    Published3.Quantum.gateOnWires w (H i).2.1 =
      wireStepMatrix H n (i, List.ofFn fun j => (w j : ℕ)) := by
  have h : IsValid (H i).1 n (List.ofFn fun j => (w j : ℕ)) :=
    ⟨List.length_ofFn, List.nodup_ofFn.2 (Fin.val_injective.comp w.injective), fun a ha => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact (w j).isLt⟩
  rw [wireStepMatrix_eq H h]
  congr 1
  exact Function.Embedding.ext fun j => Fin.ext (by simp [toFun_val])

end Wires

/-- **The controlled NOT with several controls**, on bit strings. -/
theorem mcxPerm_eq (k : ℕ) : mcxPerm k = Published3.Quantum.multiControlledNot k := by
  refine Equiv.ext fun x => ?_
  have h : (∀ j : Fin k, x j.castSucc = true) ↔
      ∀ i ∈ Finset.univ.erase (Fin.last k), x i = true :=
    ⟨fun h i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.ne_of_mem_erase hi)
      exact h j, fun h j => h _ (Finset.mem_erase.2
        ⟨(Fin.castSucc_lt_last j).ne, Finset.mem_univ _⟩)⟩
  refine (mcxPerm_apply k x).trans (congrArg (Function.update x _ ∘ xor _) ?_)
  exact decide_eq_decide.2 h

/-- **The controlled NOT gate with several controls.** -/
theorem mcxGate_eq (k : ℕ) : mcxGate k = Published3.Quantum.multiControlledNotGate k := by
  refine congrArg (Sigma.mk (k + 1)) (Subtype.ext (Matrix.ext fun x y => ?_))
  rw [← mcxPerm_eq]
  refine Eq.trans ?_ (PEquiv.toMatrix_apply (mcxPerm k)⁻¹.toPEquiv x y).symm
  exact if_congr (by rw [Equiv.toPEquiv_apply, Option.mem_some_iff, Equiv.Perm.inv_eq_iff_eq])
    rfl rfl

/-- **Controlled negations**: a controlled negation whose target is none of its controls is the
official generalized Toffoli gate. -/
theorem applyOp_eq {l : List ℕ} {c : ℕ} (h : c ∉ l) (s : ℕ → Bool) :
    applyOp (l ++ [c]) s = Published3.Quantum.generalizedToffoli l.toFinset c s := by
  rw [applyOp, List.getLast?_concat, List.dropLast_concat]
  refine congrArg (Function.update s c ∘ xor (s c)) ?_
  rw [Finset.erase_eq_of_notMem (by simpa using h), Bool.eq_iff_iff, List.all_eq_true,
    decide_eq_true_iff]
  simp

/-- A controlled negation whose target is one of its controls is not reversible. -/
theorem injective_applyOp_iff {l : List ℕ} {c : ℕ} :
    Function.Injective (applyOp (l ++ [c])) ↔ c ∉ l := by
  refine ⟨fun h hc => ?_, fun h s s' hs => ?_⟩
  · have h₁ := @h (fun _ => true) (Function.update (fun _ => true) c false) (by
      have h₂ : l.all (Function.update (fun _ => true) c false) = false :=
        List.all_eq_false.2 ⟨c, hc, by simp⟩
      have h₃ : (l.all fun _ => true) = true := List.all_eq_true.2 fun _ _ => rfl
      simp [applyOp, h₂, h₃])
    simpa using congrFun h₁ c
  · rw [applyOp_eq h, applyOp_eq h] at hs
    exact (Published3.Quantum.generalizedToffoli l.toFinset c).injective hs

/-- **Reversible programs**: a program whose controlled negations have their targets outside their
controls computes the official permutation of bit strings. -/
theorem runOps_eq (c : List (List ℕ × ℕ)) (h : ∀ g ∈ c, g.2 ∉ g.1) (s : ℕ → Bool) :
    runOps (c.map fun g => g.1 ++ [g.2]) s =
      Published3.Quantum.reversibleCircuit (c.map fun g => (g.1.toFinset, g.2)) s := by
  induction c generalizing s with
  | nil => rfl
  | cons g c ih =>
    rw [List.map_cons, runOps_cons, ih fun g' h' => h g' (List.mem_cons_of_mem _ h'),
      applyOp_eq (h g List.mem_cons_self)]
    rfl

end Published3.Links.WireGates
