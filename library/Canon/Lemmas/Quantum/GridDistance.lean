import Canon.Quantum.LatticeDist
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The distance on a grid as a metric

The `ℓ∞` distance on the grid `{0, …, L - 1}^D` is the restriction of Mathlib's distance on `ℕ^D`.

## Main results

* `Quantum.gridDist_eq_dist`
-/

namespace Quantum

/-- The distance on the grid is that of the points of `ℕ^D`, the supremum over the coordinates. -/
theorem gridDist_eq_dist {D L : ℕ} (a b : Fin D → Fin L) :
    (gridDist a b : ℝ) = dist (fun i => (a i : ℕ)) fun i => (b i : ℕ) := by
  have h (m n : ℕ) : (Nat.dist m n : ℝ) = dist m n := by
    rw [Nat.dist_eq]
    rcases le_total m n with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by simpa using h)]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]
  refine le_antisymm ((Nat.cast_le.2 (Finset.sup_le fun i _ => Nat.le_floor ?_)).trans
    (Nat.floor_le dist_nonneg)) ((dist_pi_le_iff (Nat.cast_nonneg _)).2 fun i => ?_)
  · exact (h _ _).trans_le (dist_le_pi_dist (fun i => (a i : ℕ)) (fun i => (b i : ℕ)) i)
  · exact (h _ _).symm.trans_le (Nat.cast_le.2 (Finset.le_sup (f := fun i => Nat.dist (a i) (b i))
      (Finset.mem_univ i)))

end Quantum
