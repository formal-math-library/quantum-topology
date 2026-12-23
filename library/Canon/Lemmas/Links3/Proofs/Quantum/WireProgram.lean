import Canon.Lemmas.Quantum.Wire.Program
import Canon.Published3.Quantum.ReversibleCircuit

/-!
# Programs on wires as reversible circuits

The proofs write a reversible circuit as a list of controlled negations, each given by the list of
its wires with the target at the end.  Read as generalized Toffoli gates, they are a circuit in the
sense of `Published3.Quantum.reversibleCircuit`, with the same permutation of the bit strings.

## Main definitions

* `WireProgram.gates n ops`: the program `ops` as a list of generalized Toffoli gates.

## Main results

* `WireProgram.opsEquiv_eq`
-/

open Quantum

namespace Published3.Links.WireProgram

/-- The generalized Toffoli gates of a program: a controlled negation has its last wire as target
and the others as controls, and the empty one, which does nothing, is left out. -/
def gates (n : ℕ) (ops : List (List ℕ)) : List (Finset (Fin n) × Fin n) :=
  ops.filterMap fun op => op.getLast?.bind fun c =>
    if h : c < n then some (Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ op.dropLast, ⟨c, h⟩)
    else none

variable {n : ℕ}

/-- A controlled negation is a generalized Toffoli gate, or nothing. -/
theorem opsFun_singleton {op : List ℕ} (hop : op.Nodup ∧ ∀ a ∈ op, a < n) (y : Fin n → Bool) :
    Wire.opsFun n [op] y = Quantum.reversibleCircuit (gates n [op]) y := by
  rcases List.eq_nil_or_concat' op with rfl | ⟨l, c, rfl⟩
  · exact funext fun i => Wire.extend_val y i
  have hc : c < n := hop.2 c (by simp)
  have hcl : c ∉ l := fun h => (List.nodup_append.1 hop.1).2.2 c h c (by simp) rfl
  have hg : gates n [l ++ [c]] =
      [(Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ l, ⟨c, hc⟩)] := by simp [gates, hc]
  have hall : l.all (Wire.extend y) = true ↔ ∀ j ∈ (Finset.univ.filter fun i : Fin n =>
      (i : ℕ) ∈ l).erase ⟨c, hc⟩, y j = true := by
    refine List.all_eq_true.trans ⟨fun h j hj => ?_, fun h a ha => ?_⟩
    · rw [← Wire.extend_val y j]
      exact h j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2
    · have han : a < n := hop.2 a (by simp [ha])
      rw [Wire.extend_of_lt y han]
      refine h ⟨a, han⟩ (Finset.mem_erase.2 ⟨fun e => hcl ?_, by simpa using ha⟩)
      rwa [← Fin.mk.inj e]
  rw [hg]
  funext i
  refine Eq.trans ?_ (congrArg (fun b => Function.update y ⟨c, hc⟩ (y ⟨c, hc⟩ ^^ b) i)
    ((Bool.decide_coe _).symm.trans (decide_eq_decide.2 hall)))
  by_cases hi : i = ⟨c, hc⟩
  · subst hi
    simp [Wire.opsFun, Wire.applyOp, Wire.extend_of_lt y hc]
  · have hi' : (i : ℕ) ≠ c := fun e => hi (Fin.ext e)
    simp [Wire.opsFun, Wire.applyOp, Wire.extend_val, hi, hi']

/-- The permutation of the bit strings made by a program is that of its circuit. -/
theorem opsEquiv_eq {ops : List (List ℕ)} (hops : ∀ op ∈ ops, op.Nodup ∧ ∀ a ∈ op, a < n) :
    Wire.opsEquiv n ops hops = Quantum.reversibleCircuit (gates n ops) := by
  refine Equiv.ext fun y => ?_
  change Wire.opsFun n ops y = _
  induction ops generalizing y with
  | nil => exact funext fun i => Wire.extend_val y i
  | cons op ops ih =>
    have h1 := hops op List.mem_cons_self
    have h2 : Wire.opsFun n (op :: ops) y = Wire.opsFun n ops (Wire.opsFun n [op] y) := by
      funext i
      unfold Wire.opsFun
      rw [Wire.runOps_cons]
      refine congrArg (fun s => Wire.runOps ops s i) ?_
      exact (Wire.extend_opsFun (ops := [op]) (by simpa using h1.2) y).symm
    have h3 : ∀ c d : List (Finset (Fin n) × Fin n), Quantum.reversibleCircuit (c ++ d) =
        Quantum.reversibleCircuit d * Quantum.reversibleCircuit c := fun c d => by
      induction c with
      | nil => rw [List.nil_append, Quantum.reversibleCircuit, mul_one]
      | cons g c ih =>
        rw [List.cons_append, Quantum.reversibleCircuit, ih, mul_assoc, Quantum.reversibleCircuit]
    have h4 : gates n (op :: ops) = gates n [op] ++ gates n ops :=
      List.filterMap_append (l := [op]) (l' := ops) ..
    rw [h2, ih (fun op' h => hops op' (List.mem_cons_of_mem _ h)), opsFun_singleton h1, h4, h3]
    rfl

end Published3.Links.WireProgram
