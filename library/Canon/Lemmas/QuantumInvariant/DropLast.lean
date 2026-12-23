/-
The permutation of the first points obtained from a permutation by skipping the last point.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Skipping the last point of a permutation

A permutation `σ` of `Fin (m + 1)` gives a permutation of `Fin m`: follow `σ`, and once more if
this leads to the last point.  On the cycle of the last point this removes that point, and the
other cycles do not change.  If all points lie on one cycle of `σ`, the same holds for the new
permutation.

## Main definitions

* `Equiv.Perm.dropLast σ`: the permutation of `Fin m` that skips the last point of the
  permutation `σ` of `Fin (m + 1)`.

## Main results

* `Equiv.Perm.castSucc_dropLast`: the values of `dropLast σ`.
* `Equiv.Perm.sameCycle_dropLast`: if all points lie on one cycle of `σ`, then all points lie
  on one cycle of `dropLast σ`.
-/

namespace Equiv.Perm

variable {m : ℕ}

/-- The permutation of `Fin m` obtained from a permutation `σ` of `Fin (m + 1)` by skipping the
last point: a point whose image under `σ` is the last point goes to the image of the last
point. -/
def dropLast (σ : Perm (Fin (m + 1))) : Perm (Fin m) :=
  Equiv.removeNone ((finSuccEquivLast.symm.trans σ).trans finSuccEquivLast)

/-- The values of `dropLast σ`: those of `σ`, except at the point that `σ` sends to the last
point, which goes to the image of the last point. -/
theorem castSucc_dropLast (σ : Perm (Fin (m + 1))) (j : Fin m) :
    (dropLast σ j).castSucc =
      if σ j.castSucc = Fin.last m then σ (Fin.last m) else σ j.castSucc := by
  have key : some (dropLast σ j) =
      finSuccEquivLast (if σ j.castSucc = Fin.last m then σ (Fin.last m) else σ j.castSucc) := by
    split_ifs with h
    · refine (Equiv.removeNone_none _ ?_).trans ?_
      · simp [h]
      · simp
    · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr h
      refine (Equiv.removeNone_some _ ⟨k, ?_⟩).trans ?_
      · simp [← hk]
      · simp
  rw [← finSuccEquivLast_symm_some, key, Equiv.symm_apply_apply]

/-- A permutation of at least two points that all lie on one cycle moves the last point. -/
theorem apply_last_ne_last {σ : Perm (Fin (m + 2))} (h : ∀ j k, σ.SameCycle j k) :
    σ (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
  intro hfix
  obtain ⟨i, hi⟩ := h (Fin.last (m + 1)) 0
  rw [zpow_apply_eq_self_of_apply_eq_self hfix] at hi
  exact absurd (congrArg Fin.val hi) (by rw [Fin.val_last, Fin.val_zero]; omega)

/-- If all points lie on one cycle of a permutation, then all points lie on one cycle of the
permutation that skips the last point. -/
theorem sameCycle_dropLast {σ : Perm (Fin (m + 1))} (h : ∀ j k, σ.SameCycle j k)
    (j k : Fin m) : (dropLast σ).SameCycle j k := by
  have key : ∀ (i : ℕ) (j : Fin m), (σ ^ i) j.castSucc = k.castSucc →
      (dropLast σ).SameCycle j k := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro j hj
      rcases i with _ | i
      · rw [pow_zero, one_apply] at hj
        rw [Fin.castSucc_injective _ hj]
      · rw [pow_succ, mul_apply] at hj
        have hd := castSucc_dropLast σ j
        by_cases hlast : σ j.castSucc = Fin.last m
        · rw [if_pos hlast] at hd
          rw [hlast] at hj
          rcases i with _ | i
          · rw [pow_zero, one_apply] at hj
            exact absurd hj.symm (Fin.castSucc_lt_last k).ne
          · rw [pow_succ, mul_apply, ← hd] at hj
            exact sameCycle_apply_left.mp (ih i (by omega) _ hj)
        · rw [if_neg hlast] at hd
          rw [← hd] at hj
          exact sameCycle_apply_left.mp (ih i (by omega) _ hj)
  obtain ⟨i, -, hi⟩ := (h j.castSucc k.castSucc).exists_pow_eq'
  exact key i j hi

end Equiv.Perm
