import Canon.Other.Proofs.Lemmas.Floer.Grid.Commutation
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The active rows of a grid diagram

Across a column exactly one row stops being active and exactly one becomes active, so every line
crosses the same number of active rows.
-/

namespace Canon.GridDiagram

open Finset

variable {n : ℕ} (G : GridDiagram n)

theorem val_finRotate (t : Fin n) :
    (finRotate n t).val = if t.val + 1 = n then 0 else t.val + 1 := by
  obtain _ | m := n
  · exact t.elim0
  · rw [coe_finRotate]
    simp [Fin.ext_iff]

theorem O_symm_ne_X_symm (r : Fin n) : G.O.symm r ≠ G.X.symm r := fun h ↦
  G.O_ne_X (G.O.symm r) (by rw [G.O.apply_symm_apply, h, G.X.apply_symm_apply])

/-- The lines that cross a row: from just right of its `O` to just left of its `X`. -/
theorem isActive_iff (t r : Fin n) : G.IsActive t r ↔
    t ≠ G.O.symm r ∧ (t - G.O.symm r).val ≤ (G.X.symm r - G.O.symm r).val := by
  have h := G.O_symm_ne_X_symm r
  have := t.isLt
  simp only [IsActive, InOpenArc, val_sub_eq, Fin.le_def, ne_eq, Fin.ext_iff] at h ⊢
  split_ifs <;> omega

@[simp]
theorem mem_activeRows {t r : Fin n} : r ∈ G.activeRows t ↔ G.IsActive t r := by
  simp [activeRows]

/-- The row that ends in a column is active on the line left of it. -/
theorem X_mem_activeRows (t : Fin n) : G.X t ∈ G.activeRows t :=
  G.mem_activeRows.2 (Or.inr (G.X.symm_apply_apply t).symm)

/-- The row that begins in a column is not active on the line left of it. -/
theorem O_notMem_activeRows (t : Fin n) : G.O t ∉ G.activeRows t := by
  simp [isActive_iff]

/-- Across a column a row stays active unless it ends there, and the row born there becomes
active. -/
theorem mem_activeRows_finRotate {t r : Fin n} : r ∈ G.activeRows (finRotate n t) ↔
    r = G.O t ∨ r ≠ G.X t ∧ r ∈ G.activeRows t := by
  have hO : r = G.O t ↔ G.O.symm r = t := (Equiv.symm_apply_eq _).symm
  have hX : r = G.X t ↔ G.X.symm r = t := (Equiv.symm_apply_eq _).symm
  have h := G.O_symm_ne_X_symm r
  have := t.isLt
  have := (G.O.symm r).isLt
  have := (G.X.symm r).isLt
  simp only [mem_activeRows, isActive_iff, hO, ne_eq, hX, val_sub_eq, Fin.le_def, val_finRotate,
    Fin.ext_iff] at h ⊢
  split_ifs <;> omega

theorem activeRows_finRotate (t : Fin n) :
    G.activeRows (finRotate n t) = insert (G.O t) ((G.activeRows t).erase (G.X t)) := by
  ext r
  simp only [mem_insert, mem_erase, mem_activeRows_finRotate]

theorem card_activeRows_finRotate (t : Fin n) :
    (G.activeRows (finRotate n t)).card = (G.activeRows t).card := by
  rw [activeRows_finRotate, card_insert_of_notMem fun h ↦
    G.O_notMem_activeRows t (mem_of_mem_erase h), card_erase_of_mem (G.X_mem_activeRows t)]
  exact Nat.sub_add_cancel (card_pos.2 ⟨_, G.X_mem_activeRows t⟩)

/-- Every line crosses as many active rows as there are strands. -/
theorem card_activeRows (t : Fin n) : (G.activeRows t).card = G.numStrands := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega), ← G.card_activeRows_finRotate ⟨k, by omega⟩,
      show finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ from Fin.ext (by
        rw [val_finRotate, if_neg (by simp only; omega)])]

theorem numStrands_pos : 0 < G.numStrands :=
  card_pos.2 ⟨_, G.X_mem_activeRows ⟨0, G.pos⟩⟩

theorem jumpSource_lt (t : Fin n) : G.jumpSource t < G.numStrands := by
  rw [← G.card_activeRows t]
  refine card_lt_card (filter_ssubset.2 ⟨G.X t, G.X_mem_activeRows t, lt_irrefl _⟩)

theorem jumpTarget_lt (t : Fin n) : G.jumpTarget t < G.numStrands := by
  rw [← G.card_activeRows t]
  exact card_lt_card (filter_ssubset.2 ⟨G.X t, G.X_mem_activeRows t, fun h ↦ h.1 rfl⟩)

theorem mem_jumps_lt {p : ℕ × ℕ} (h : p ∈ G.jumps) : p.1 < G.numStrands ∧ p.2 < G.numStrands := by
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 h
  exact ⟨G.jumpSource_lt t, G.jumpTarget_lt t⟩

@[simp]
theorem length_jumps : G.jumps.length = n := List.length_ofFn

theorem Realizes.length_eq {b : ℕ} {l : List (ℕ × ℕ)} (h : G.Realizes b l) : l.length = n := by
  rw [← h.2, length_jumps]

end Canon.GridDiagram
