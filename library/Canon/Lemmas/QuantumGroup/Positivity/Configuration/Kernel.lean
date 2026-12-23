/-
Kernel sets of flag configurations.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Defs

/-!
# Kernel sets of flag configurations

The kernel set of a node depends only on the choices at the nodes before it.  Choices that meet
the conditions of the first nodes of a valid configuration extend to choices that meet all of
them as soon as some choice does, so the inclusions and cardinalities of a valid configuration
hold for them.

## Main results

* `HodgeRiemann.Configuration.kernel_eq`, `HodgeRiemann.Configuration.kernel_congr`
* `HodgeRiemann.Configuration.IsValid.exists_extension`
* `HodgeRiemann.Configuration.kernel_subset_blockSet`
-/

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)

/-- The choices meet the conditions at the nodes before the `n`-th. -/
def IsPickBelow (n : ℕ) (pick : Fin c.numNodes → X) : Prop :=
  ∀ r : Fin c.numNodes, (r : ℕ) < n →
    pick r ∈ c.upSet pick (c.nodeBlock r) (c.up r) \ c.lowSet pick (c.low r)

theorem isPickBelow_all {pick : Fin c.numNodes → X}
    (h : ∀ r, pick r ∈ c.upSet pick (c.nodeBlock r) (c.up r) \ c.lowSet pick (c.low r)) (n : ℕ) :
    c.IsPickBelow n pick := fun r _ => h r

theorem IsPickBelow.mono {c : Configuration X V} {m n : ℕ} {pick : Fin c.numNodes → X}
    (h : c.IsPickBelow n pick) (hmn : m ≤ n) : c.IsPickBelow m pick :=
  fun r hr => h r (hr.trans_le hmn)

theorem kernel_eq (pick : Fin c.numNodes → X) (r : Fin c.numNodes) :
    c.kernel pick r = (c.upSet pick (c.nodeBlock r) (c.up r)).erase (pick r) := by
  rw [kernel]
  rcases hu : c.up r with _ | t <;> simp [upSet]

theorem kernel_congr {pick pick' : Fin c.numNodes → X} :
    ∀ r : Fin c.numNodes, (∀ s ≤ r, pick s = pick' s) → c.kernel pick r = c.kernel pick' r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro h
    have hs : ∀ s < r, c.kernel pick s = c.kernel pick' s := fun s hs =>
      ih s hs fun t ht => h t (ht.trans hs.le)
    have hup : c.upSet pick (c.nodeBlock r) (c.up r) = c.upSet pick' (c.nodeBlock r) (c.up r) := by
      rcases hl : c.up r with _ | s
      · rfl
      · exact hs s (c.up_lt r s hl)
    rw [kernel_eq, kernel_eq, hup, h r le_rfl]

/-- The kernel set of an optional node depends on the choices at and before it. -/
theorem lowSet_congr {pick pick' : Fin c.numNodes → X} {o : Option (Fin c.numNodes)}
    (h : ∀ u, o = some u → ∀ s ≤ u, pick s = pick' s) :
    c.lowSet pick o = c.lowSet pick' o := by
  cases o with
  | none => rfl
  | some u => exact c.kernel_congr u (h u rfl)

/-- The kernel set of an optional node depends on the choices at and before it. -/
theorem upSet_congr {pick pick' : Fin c.numNodes → X} (v : V) {o : Option (Fin c.numNodes)}
    (h : ∀ u, o = some u → ∀ s ≤ u, pick s = pick' s) :
    c.upSet pick v o = c.upSet pick' v o := by
  cases o with
  | none => rfl
  | some u => exact c.kernel_congr u (h u rfl)

theorem mem_blockSet {v : V} {x : X} : x ∈ c.blockSet v ↔ c.block x = v := by
  simp [blockSet]

/-- Choices below `n` that agree on the nodes below `n` are valid together. -/
theorem IsPickBelow.congr {c : Configuration X V} {n : ℕ} {pick pick' : Fin c.numNodes → X}
    (h : c.IsPickBelow n pick) (he : ∀ s : Fin c.numNodes, (s : ℕ) < n → pick s = pick' s) :
    c.IsPickBelow n pick' := fun r hr => by
  have hle : ∀ s, s ≤ r → pick s = pick' s := fun s hs => he s (lt_of_le_of_lt hs hr)
  rw [← hle r le_rfl, ← c.upSet_congr (c.nodeBlock r) fun u hu s hs =>
      hle s (hs.trans (c.up_lt r u hu).le),
    ← c.lowSet_congr fun u hu s hs => hle s (hs.trans (c.low_lt r u hu).le)]
  exact h r hr

/-- The cardinalities of the kernel sets are those of any other choice. -/
theorem card_kernel_eq {pick pick' : Fin c.numNodes → X} {n : ℕ} (h : c.IsPickBelow n pick)
    (h' : c.IsPickBelow n pick') :
    ∀ r : Fin c.numNodes, (r : ℕ) < n → (c.kernel pick r).card = (c.kernel pick' r).card := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro hr
    have hu := h r hr
    have hu' := h' r hr
    rw [kernel_eq, kernel_eq, card_erase_of_mem (mem_sdiff.1 hu).1,
      card_erase_of_mem (mem_sdiff.1 hu').1]
    rcases hl : c.up r with _ | s
    · rfl
    · simp only [upSet]
      rw [ih s (c.up_lt r s hl) (lt_trans (c.up_lt r s hl) hr)]

namespace IsValid

variable {c} (hc : c.IsValid) {pick p₀ : Fin c.numNodes → X}
  (hp₀ : ∀ r, p₀ r ∈ c.upSet p₀ (c.nodeBlock r) (c.up r) \ c.lowSet p₀ (c.low r))

include hc hp₀

/-- Choices for the first nodes extend to all nodes when some choice exists. -/
theorem exists_extension {n : ℕ} (h : c.IsPickBelow n pick) :
    ∃ q : Fin c.numNodes → X, (∀ r : Fin c.numNodes, (r : ℕ) < n → q r = pick r) ∧
      ∀ r, q r ∈ c.upSet q (c.nodeBlock r) (c.up r) \ c.lowSet q (c.low r) := by
  have step : ∀ m, n ≤ m → ∃ q : Fin c.numNodes → X,
      (∀ r : Fin c.numNodes, (r : ℕ) < n → q r = pick r) ∧
      c.IsPickBelow m q := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨pick, fun _ _ => rfl, h⟩
    | succ m hm ih =>
      obtain ⟨q, hq, hqv⟩ := ih
      by_cases hmN : m < c.numNodes
      · let r : Fin c.numNodes := ⟨m, hmN⟩
        have hlow : (c.lowSet q (c.low r)).card = (c.lowSet p₀ (c.low r)).card := by
          rcases hl : c.low r with _ | s
          · rfl
          · exact c.card_kernel_eq hqv (c.isPickBelow_all hp₀ m) s (c.low_lt r s hl)
        have hup : (c.upSet q (c.nodeBlock r) (c.up r)).card =
            (c.upSet p₀ (c.nodeBlock r) (c.up r)).card := by
          rcases hl : c.up r with _ | s
          · rfl
          · exact c.card_kernel_eq hqv (c.isPickBelow_all hp₀ m) s (c.up_lt r s hl)
        have hlt : (c.lowSet p₀ (c.low r)).card < (c.upSet p₀ (c.nodeBlock r) (c.up r)).card :=
          card_lt_card <| (ssubset_iff_subset_not_subset).2
            ⟨hc.low_subset_up p₀ r hp₀, fun hs => (mem_sdiff.1 (hp₀ r)).2
              (hs (mem_sdiff.1 (hp₀ r)).1)⟩
        obtain ⟨x, hx⟩ : ((c.upSet q (c.nodeBlock r) (c.up r)) \ c.lowSet q (c.low r)).Nonempty :=
          card_pos.1 (lt_of_lt_of_le (by omega) (le_card_sdiff _ _))
        have hagree : ∀ s : Fin c.numNodes, (s : ℕ) < m → Function.update q r x s = q s :=
          fun s hs => Function.update_of_ne (fun e => by simp [e, r] at hs) _ _
        refine ⟨Function.update q r x,
          fun s hs => (hagree s (hs.trans_le hm)).trans (hq s hs), fun s hs => ?_⟩
        rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hsm | hsm
        · exact hqv.congr (fun s hs => (hagree s hs).symm) s hsm
        · obtain rfl : s = r := Fin.ext hsm
          rw [Function.update_self, c.upSet_congr _ fun u hu t ht =>
              hagree t (lt_of_le_of_lt ht (c.up_lt r u hu)),
            c.lowSet_congr fun u hu t ht => hagree t (lt_of_le_of_lt ht (c.low_lt r u hu))]
          exact hx
      · exact ⟨q, hq, fun s hs => hqv s (lt_of_lt_of_le s.isLt (by omega))⟩
  obtain ⟨q, hq, hqv⟩ := step (max n c.numNodes) (le_max_left _ _)
  exact ⟨q, hq, fun r => hqv r (lt_of_lt_of_le r.isLt (le_max_right _ _))⟩

/-- The `low` kernel set of a node is inside its `up` one for choices at the nodes before it. -/
theorem lowSet_subset_upSet {r : Fin c.numNodes} (h : c.IsPickBelow r pick) :
    c.lowSet pick (c.low r) ⊆ c.upSet pick (c.nodeBlock r) (c.up r) := by
  obtain ⟨q, hq, hqv⟩ := hc.exists_extension hp₀ h
  rw [c.lowSet_congr fun u hu s hs => (hq s (lt_of_le_of_lt hs (c.low_lt r u hu))).symm,
    c.upSet_congr _ fun u hu s hs => (hq s (lt_of_le_of_lt hs (c.up_lt r u hu))).symm]
  exact hc.low_subset_up q r hqv

end IsValid

variable {c} in
/-- Kernel sets lie in their blocks. -/
theorem kernel_subset_blockSet (hc : c.IsValid) (pick : Fin c.numNodes → X)
    (r : Fin c.numNodes) : c.kernel pick r ⊆ c.blockSet (c.nodeBlock r) := by
  rw [kernel_eq]
  refine (erase_subset _ _).trans ?_
  rcases h : c.up r with _ | s
  · exact subset_rfl
  · rw [← hc.up_block r s h]
    exact kernel_subset_blockSet hc pick s
termination_by r.val
decreasing_by exact c.up_lt r s h

variable {c} in
/-- The kernel set of the node below lies in that of the node. -/
theorem lowSet_subset_kernel {pick : Fin c.numNodes → X} (h : c.IsValid) (hpick : c.IsPick pick)
    (r : Fin c.numNodes) :
    c.lowSet pick (c.low r) ⊆ c.kernel pick r := fun a ha => by
  rw [kernel_eq, Finset.mem_erase]
  exact ⟨fun e => (Finset.mem_sdiff.1 (hpick r)).2 (e ▸ ha), h.low_subset_up pick r hpick ha⟩

end HodgeRiemann.Configuration
