import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sums over repeated entries

A combination with natural multiples is the sum over the list that repeats each term as often as
its multiple says.  Checks for the kernel use this form, since it runs through both lists once.

## Main results

* `FarTopology.Subf.sum_map_flatten_zipWith_replicate`: the sum over repeated entries.
-/

open Finset

namespace FarTopology.Subf

/-- The sum over repeated entries is the weighted sum. -/
theorem sum_map_flatten_zipWith_replicate {α R : Type*} [CommSemiring R] {f : α → R} {z : α}
    (hz : f z = 0) : ∀ (n : ℕ) (r : List ℕ) (y : List α),
      ((((r.take n).zipWith List.replicate y).flatten).map f).sum =
        ∑ i ∈ range n, (r.getD i 0 : R) * f (y.getD i z)
  | 0, r, y => by simp
  | n + 1, [], y => by simp
  | n + 1, a :: r, [] => by simp [hz]
  | n + 1, a :: r, v :: y => by
    rw [sum_range_succ', List.take_succ_cons, List.zipWith_cons_cons, List.flatten_cons,
      List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      sum_map_flatten_zipWith_replicate hz n r y]
    simp [add_comm]

end FarTopology.Subf
