/-
A closed disc of the plane with a row of round holes.
-/
import Canon.GoldmanTuraev.PlanarSurface

/-!
# A disc with a row of holes

For every `n` there is a planar surface with `n` holes.

## Main definitions

* `Supplements.rowOfHoles n`: a disc with `n` holes in a row.
-/

noncomputable section

namespace Supplements

open GoldmanTuraev

/-- The disc of radius `n + 1` about `0` without the discs of radius `1 / 4` about the points
`(i, 0)` for `0 ≤ i < n`. -/
def rowOfHoles (n : ℕ) : PlanarSurface n where
  centre := 0
  radius := n + 1
  holeCentre i := !₂[(i : ℝ), 0]
  holeRadius _ := 1 / 4
  baseAngle := 0
  radius_pos := by positivity
  holeRadius_pos _ := by norm_num
  subset_ball i := by
    refine Metric.closedBall_subset_ball' ?_
    have e : ‖(!₂[(i : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = i := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    rw [dist_zero_right, e]
    linarith
  disjoint i j h := by
    refine Metric.closedBall_disjoint_closedBall ?_
    have e : dist (!₂[(i : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(j : ℝ), 0] = |(i : ℝ) - j| := by
      simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rw [le_abs]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact Or.inr (by linarith)
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact Or.inl (by linarith)
    rw [e]
    linarith

end Supplements

end
