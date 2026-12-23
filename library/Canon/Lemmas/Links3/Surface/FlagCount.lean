import Canon.Lemmas.Links3.Surface.FlagCells
import Mathlib.Data.Finset.Range

/-!
# Counting the cells of an explicit surface

* `Published3.FlagSurface.card_cell_of_turn`: the number of cells, from a name for the cell of every
  flag and from a flag for every name that is reached by turning round the cell.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- **The number of cells** of dimension `k` is the number of names, if `f` names the cell of every
flag, `r` gives a flag of every cell, and `n` turns with the two switches that keep the cell lead
from every flag to that one.  The switches are given as functions `s`, with which `decide` can
compute. -/
theorem card_cell_of_turn {S : FlagSurface Φ} {s : Fin 3 → Φ → Φ} (hs : ∀ k x, S.switch k x = s k x)
    {k : Fin 3} (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) {V : Type*} (f : Φ → V)
    (r : V → Φ) (hr : ∀ v, f (r v) = v) (hf : ∀ x, f (s i x) = f x ∧ f (s j x) = f x) (n : ℕ)
    (h : ∀ x, ∃ m ∈ Finset.range n,
      (s i ∘ s j)^[m] x = r (f x) ∨ s j ((s i ∘ s j)^[m] x) = r (f x)) :
    Nat.card (S.Cell k) = Nat.card V := by
  have hi' : ∀ x, S.cellOf k (s i x) = S.cellOf k x := fun x => hs i x ▸ cellOf_switch hi x
  have hj' : ∀ x, S.cellOf k (s j x) = S.cellOf k x := fun x => hs j x ▸ cellOf_switch hj x
  have hit : ∀ m x, S.cellOf k ((s i ∘ s j)^[m] x) = S.cellOf k x := fun m x => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.comp_apply, hi', hj', ih]
  have hrep : ∀ x, S.cellOf k x = S.cellOf k (r (f x)) := fun x => by
    obtain ⟨m, -, h | h⟩ := h x
    · rw [← h, hit]
    · rw [← h, hj', hit]
  refine card_cell_of_name f (fun v => ⟨r v, hr v⟩) (fun l hl x => ?_) fun x y hxy => by
    rw [hrep x, hrep y, hxy]
  obtain rfl | rfl : l = i ∨ l = j := by omega
  · exact hs l x ▸ (hf x).1
  · exact hs l x ▸ (hf x).2

end Published3.FlagSurface
