/-
Inserting an element into a cycle of a permutation.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Inserting an element into a cycle of a permutation

`Equiv.Perm.decomposeFin.symm (i.succ, ν)` is the permutation of `Fin (k + 1)` that comes from the
permutation `ν` of `Fin k` when `0` is inserted before `i` in its cycle.  The other cycles stay as
they were.

## Main results

* `Published5.sameCycle_insert_iff`: two elements lie in one cycle exactly when they did so before,
  with `0` in the place of `i`.
-/

open Equiv

namespace Published5

/-- A map that sends neighbours in the cycles of `σ` into one cycle of `τ` sends every cycle of `σ`
into one cycle of `τ`. -/
theorem sameCycle_map {α β : Type*} {σ : Perm α} {τ : Perm β} {f : α → β}
    (h : ∀ x, τ.SameCycle (f x) (f (σ x))) {x y : α} (hxy : σ.SameCycle x y) :
    τ.SameCycle (f x) (f y) := by
  obtain ⟨n, rfl⟩ := hxy
  induction n using Int.induction_on with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    have := h ((σ ^ (n : ℤ)) x)
    rw [← Perm.mul_apply, ← zpow_one_add, add_comm] at this
    exact ih.trans this
  | pred n ih =>
    have := h ((σ ^ (-(n : ℤ) - 1)) x)
    rw [← Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
    exact ih.trans this.symm

variable {k : ℕ} (ν : Perm (Fin k)) (i : Fin k)

/-- When `0` is inserted before `i` in a cycle of `ν`, two elements lie in one cycle exactly when
they did so before, with `0` in the place of `i`. -/
theorem sameCycle_insert_iff (x y : Fin (k + 1)) :
    (Perm.decomposeFin.symm (i.succ, ν)).SameCycle x y ↔
      ν.SameCycle ((Fin.cons i id : Fin (k + 1) → Fin k) x)
        ((Fin.cons i id : Fin (k + 1) → Fin k) y) := by
  set σ := Perm.decomposeFin.symm (i.succ, ν) with hσ
  have h0 : σ 0 = i.succ := Perm.decomposeFin_symm_apply_zero _ _
  have hs : ∀ j : Fin k, σ j.succ = swap 0 i.succ (ν j).succ :=
    fun j => Perm.decomposeFin_symm_apply_succ _ _ _
  have hs' : ∀ j : Fin k, ν j = i → σ j.succ = 0 := fun j hj => by rw [hs, hj, swap_apply_right]
  have hs'' : ∀ j : Fin k, ν j ≠ i → σ j.succ = (ν j).succ := fun j hj => by
    rw [hs, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h => hj (Fin.succ_injective _ h)]
  constructor
  · refine fun h => sameCycle_map (f := (Fin.cons i id : Fin (k + 1) → Fin k)) (fun x => ?_) h
    induction x using Fin.cases with
    | zero => rw [h0]; exact Perm.SameCycle.refl _ _
    | succ j =>
      by_cases hj : ν j = i
      · rw [hs' j hj]
        exact ⟨1, by simpa using hj⟩
      · rw [hs'' j hj]
        exact ⟨1, by simp⟩
  · have hcollapse : ∀ x,
        σ.SameCycle x ((Fin.cons i id : Fin (k + 1) → Fin k) x).succ := fun x => by
      induction x using Fin.cases with
      | zero => exact ⟨1, by simpa using h0⟩
      | succ j => exact Perm.SameCycle.refl _ _
    refine fun h => (hcollapse x).trans
      ((sameCycle_map (f := Fin.succ) (fun j => ?_) h).trans (hcollapse y).symm)
    by_cases hj : ν j = i
    · exact ⟨2, by
        rw [zpow_two, Perm.mul_apply, hs' j hj, h0, hj]⟩
    · exact ⟨1, by simpa using hs'' j hj⟩

end Published5
