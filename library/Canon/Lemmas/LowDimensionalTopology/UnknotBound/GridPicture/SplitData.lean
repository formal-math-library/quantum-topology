/-
The centres of a grid diagram with a split row.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.GridData
import Canon.Lemmas.Grid.StabilizationSlide

/-!
# Corner data of a split diagram

In a diagram with the row `j` split at `q`, the link runs through the old columns as before, and
through the new column between those of the `O` and the `X` of the row `j`.  So the centres met
from a column next to the split are those of the old diagram in the same orders, with the centres
of the new column put in.

## Main results

* `LowDimensionalTopology.GridPicture.next_pow_succAbove`: the old columns in the split diagram.
* `LowDimensionalTopology.GridPicture.split_parts`, `split_parts_next`: the parts from the column of the
  `X` and from the column after it.
-/

open Grid Grid.Diagram

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {G : Grid.Diagram n} {j x : Fin n} {rO rX q : Fin (n + 1)}
  {D : Grid.Diagram (n + 1)}

/-- The split keeps the order of the rows if the split row goes to one of the new rows. -/
theorem strictMono_splitRow {t : Fin (n + 1)} (ht : t = j.castSucc ∨ t = j.succ) :
    StrictMono (splitRow j t) := by
  intro r r' h
  have key : ∀ u : Fin n, (splitRow j t u : ℕ) =
      if (u : ℕ) = j then (t : ℕ) else if (u : ℕ) < j then (u : ℕ) else u + 1 := fun u => by
    rcases lt_trichotomy u j with g | rfl | g
    · simp [splitRow, g.ne, g, Fin.val_ne_of_ne g.ne]
    · simp [splitRow]
    · simp [splitRow, g.ne', g.not_gt, Fin.val_ne_of_ne g.ne']
  rw [Fin.lt_def, key, key]
  rw [Fin.lt_def] at h
  rcases ht with rfl | rfl <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega

/-- From a column outside the split row the link runs as before. -/
theorem next_succAbove (hD : G.IsSplitAt j rO rX q D) {c : Fin n} (hc : G.O c ≠ j) :
    D.next (q.succAbove c) = q.succAbove (G.next c) := by
  refine D.X.injective ?_
  rw [D.X_next, hD.1, hD.2.1, G.X_next]
  simp [splitRow, hc]

/-- The link runs on into the new column from that of the `O` of the split row, and on to that of
its `X`. -/
theorem next_split (hD : G.IsSplitAt j rO rX q D) (hx : G.X x = j) {c : Fin n} (hc : G.O c = j) :
    D.next (q.succAbove c) = q ∧ D.next q = q.succAbove x := by
  constructor <;> refine D.X.injective ?_
  · rw [D.X_next, hD.1, hD.2.2.2, hc]
    simp [splitRow]
  · rw [D.X_next, hD.2.1, hD.2.2.1, hx]
    simp [splitRow]

/-- As long as the split row is not left, the parts are the old ones. -/
theorem next_pow_succAbove (hD : G.IsSplitAt j rO rX q D) {c : Fin n} :
    ∀ t : ℕ, (∀ u < t, G.O ((G.next ^ u) c) ≠ j) →
      (D.next ^ t) (q.succAbove c) = q.succAbove ((G.next ^ t) c)
  | 0, _ => rfl
  | t + 1, h => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      next_pow_succAbove hD t fun u hu => h u (hu.trans t.lt_succ_self),
      next_succAbove hD (h t t.lt_succ_self), pow_succ', Equiv.Perm.mul_apply]

/-- **The parts from the column of the `X`.** -/
theorem split_parts (hD : G.IsSplitAt j rO rX q D) (hx : G.X x = j)
    (hper : Function.minimalPeriod G.next x = n) :
    (∀ t : ℕ, t < n → (D.next ^ t) (q.succAbove x) = q.succAbove ((G.next ^ t) x)) ∧
      (D.next ^ n) (q.succAbove x) = q := by
  have old : ∀ t : ℕ, t < n → (D.next ^ t) (q.succAbove x) = q.succAbove ((G.next ^ t) x) :=
    fun t ht => next_pow_succAbove hD t fun u hu e => by
      have h1 : (G.next ^ ((u : ℤ) + 1)) x = (G.next ^ (0 : ℤ)) x := by
        rw [next_zpow_add_one, zpow_natCast, zpow_zero, Equiv.Perm.one_apply]
        exact G.X.injective (by rw [G.X_next, e, hx])
      have := Int.eq_zero_of_abs_lt_dvd ((zpow_eq_iff hper _ _).1 h1)
        (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  refine ⟨old, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.pos; omega⟩
  rw [pow_succ', Equiv.Perm.mul_apply, old m (by omega)]
  refine (next_split hD hx ?_).1
  show G.O _ = j
  rw [← G.X_next, ← Equiv.Perm.mul_apply (G.next), ← pow_succ']
  have : (G.next ^ ((m + 1 : ℕ) : ℤ)) x = (G.next ^ (0 : ℤ)) x :=
    (zpow_eq_iff hper _ _).2 ⟨1, by ring⟩
  rw [zpow_natCast, zpow_zero, Equiv.Perm.one_apply] at this
  rw [this, hx]

/-- **The parts from the column after that of the `X`.** -/
theorem split_parts_next (hD : G.IsSplitAt j rO rX q D) (hx : G.X x = j)
    (hper : Function.minimalPeriod G.next x = n) :
    (∀ t : ℕ, t + 1 < n →
        (D.next ^ t) (q.succAbove (G.next x)) = q.succAbove ((G.next ^ t) (G.next x))) ∧
      (D.next ^ (n - 1)) (q.succAbove (G.next x)) = q ∧
      (D.next ^ n) (q.succAbove (G.next x)) = q.succAbove x := by
  obtain ⟨old, last⟩ := split_parts hD hx hper
  have hn2 : 2 ≤ n := by
    by_contra hn
    have := x.is_lt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X x (Subsingleton.elim _ _)
  have step : D.next (q.succAbove x) = q.succAbove (G.next x) :=
    next_succAbove hD fun e => G.O_ne_X x (e.trans hx.symm)
  have shift : ∀ t : ℕ, (D.next ^ t) (q.succAbove (G.next x)) =
      (D.next ^ (t + 1)) (q.succAbove x) := fun t => by
    rw [pow_succ, Equiv.Perm.mul_apply, step]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [shift, old (t + 1) ht, pow_succ, Equiv.Perm.mul_apply]
  · rw [shift, show n - 1 + 1 = n by omega, last]
  · rw [shift, pow_succ', Equiv.Perm.mul_apply, last]
    exact (next_split hD hx (c := G.O.symm j) (G.O.apply_symm_apply j)).2

end LowDimensionalTopology.GridPicture
