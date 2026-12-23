import Mathlib.Algebra.BigOperators.Fin

/-!
# Weights of matrices with one entry

Matrices `a` and `b` with `n + 1` rows act on the matrices of this size by `x ↦ a x b⁻¹`.  This is
the upper right block for the Levi subgroup of two equal blocks, so the weight of the matrix with
one entry is a sum of consecutive simple roots.

## Main definitions and results

* `MainEquivalence.pairWeight`: the weight of the matrix with one entry.
* `MainEquivalence.map_pairWeight`: if the simple roots are differences of neighbours, so is this.
-/

namespace MainEquivalence

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {n : ℕ}

/-- The weight of the matrix with one entry at `p`. -/
def pairWeight (β' : Fin (2 * n + 1) → X) (p : Fin (n + 1) × Fin (n + 1)) : X :=
  ∑ l ∈ Finset.univ.filter fun l : Fin (2 * n + 1) => (p.1 : ℕ) ≤ l ∧ (l : ℕ) < n + 1 + p.2, β' l

/-- A sum of consecutive differences. -/
theorem sum_castSucc_sub_succ {m : ℕ} (e : Fin (m + 1) → Y) {i j : Fin (m + 1)} (h : i ≤ j) :
    ∑ l ∈ Finset.univ.filter fun l : Fin m => (i : ℕ) ≤ l ∧ (l : ℕ) < j,
      (e l.castSucc - e l.succ) = e i - e j := by
  induction j using Fin.induction with
  | zero => simp [Fin.le_zero_iff.1 h]
  | succ j ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [sub_self]
      refine Finset.sum_eq_zero fun l hl => ?_
      have := (Finset.mem_filter.1 hl).2
      omega
    · have h' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 h
      rw [← sub_add_sub_cancel (e i) (e j.castSucc), ← ih h']
      refine Eq.trans ?_ ((Finset.sum_insert (a := j) (by simp)).trans (add_comm _ _))
      refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
      have : (i : ℕ) ≤ j := h'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]
      omega

/-- The weight of a matrix with one entry, if the simple roots are differences of neighbours. -/
theorem map_pairWeight {β' : Fin (2 * n + 1) → X} {f : X →+ Y} {e : Fin (2 * n + 1 + 1) → Y}
    (h : ∀ l, f (β' l) = e l.castSucc - e l.succ) (p : Fin (n + 1) × Fin (n + 1)) :
    f (pairWeight β' p) = e ⟨p.1, by omega⟩ - e ⟨n + 1 + p.2, by omega⟩ := by
  rw [pairWeight, map_sum, ← sum_castSucc_sub_succ e (Fin.mk_le_mk.2 (by omega))]
  exact Finset.sum_congr rfl fun l _ => h l

end MainEquivalence
