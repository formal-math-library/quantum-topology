/-
Sums over a box of integer indices.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Sums over a box of indices

A sum over the integer vectors with entries from `0` to `N - 1` is an iterated sum over the natural
numbers below `N`.

## Main results

* `Published3.sum_box_one`, `Published3.sum_box_two`, `Published3.sum_box_three`: the sums over the
  vectors with one, two and three entries.
-/

open Finset

namespace Published3

variable {M : Type*} [AddCommMonoid M]

/-- A sum over the integers from `0` to `N - 1` is a sum over the natural numbers below `N`. -/
theorem sum_Ico_natCast (N : ℕ) (f : ℤ → M) :
    ∑ a ∈ Ico 0 (N : ℤ), f a = ∑ k ∈ range N, f k := by
  refine sum_nbij' Int.toNat (fun k => (k : ℤ)) (fun a ha => ?_) (fun k hk => ?_) (fun a ha => ?_)
    (fun k _ => Int.toNat_natCast k) (fun a ha => ?_)
  · have := mem_Ico.1 ha
    exact mem_range.2 (by omega)
  · have := mem_range.1 hk
    exact mem_Ico.2 (by omega)
  · exact Int.toNat_of_nonneg (mem_Ico.1 ha).1
  · rw [Int.toNat_of_nonneg (mem_Ico.1 ha).1]

/-- A sum over a box of vectors, by the first entry. -/
theorem sum_piFinset_succ {n : ℕ} (s : Finset ℤ) (f : (Fin (n + 1) → ℤ) → M) :
    ∑ r ∈ Fintype.piFinset fun _ => s, f r =
      ∑ a ∈ s, ∑ r ∈ Fintype.piFinset fun _ => s, f (Matrix.vecCons a r) := by
  rw [← sum_product' s (Fintype.piFinset fun _ => s) fun a r => f (Matrix.vecCons a r)]
  refine sum_nbij' (fun r => (Matrix.vecHead r, Matrix.vecTail r))
    (fun p => Matrix.vecCons p.1 p.2) (fun r hr => ?_) (fun p hp => ?_)
    (fun r _ => Matrix.cons_head_tail r) (fun p _ => rfl) fun r _ => ?_
  · have := Fintype.mem_piFinset.1 hr
    exact mem_product.2 ⟨this 0, Fintype.mem_piFinset.2 fun i => this i.succ⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact Fintype.mem_piFinset.2 (Fin.cases h1 fun i => Fintype.mem_piFinset.1 h2 i)
  · rw [Matrix.cons_head_tail]

variable (N : ℕ)

/-- A sum over the vectors with one entry. -/
theorem sum_box_one (f : (Fin 1 → ℤ) → M) :
    ∑ r ∈ Fintype.piFinset fun _ => Ico 0 (N : ℤ), f r = ∑ k ∈ range N, f ![(k : ℤ)] := by
  rw [sum_piFinset_succ, sum_Ico_natCast]
  exact sum_congr rfl fun k _ => sum_eq_single_of_mem ![] (Fintype.mem_piFinset.2 finZeroElim)
    fun r _ h => (h (Subsingleton.elim _ _)).elim

/-- A sum over the vectors with two entries. -/
theorem sum_box_two (f : (Fin 2 → ℤ) → M) :
    ∑ r ∈ Fintype.piFinset fun _ => Ico 0 (N : ℤ), f r =
      ∑ k ∈ range N, ∑ l ∈ range N, f ![(k : ℤ), l] := by
  rw [sum_piFinset_succ, sum_Ico_natCast]
  exact sum_congr rfl fun k _ => sum_box_one N fun r => f (Matrix.vecCons (k : ℤ) r)

/-- A sum over the vectors with three entries. -/
theorem sum_box_three (f : (Fin 3 → ℤ) → M) :
    ∑ r ∈ Fintype.piFinset fun _ => Ico 0 (N : ℤ), f r =
      ∑ k ∈ range N, ∑ l ∈ range N, ∑ m ∈ range N, f ![(k : ℤ), l, m] := by
  rw [sum_piFinset_succ, sum_Ico_natCast]
  exact sum_congr rfl fun k _ => sum_box_two N fun r => f (Matrix.vecCons (k : ℤ) r)

end Published3
