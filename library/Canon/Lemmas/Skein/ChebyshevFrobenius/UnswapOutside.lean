/-
In each of the three moves which undo the swap, the rest of the picture misses the cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapHeightTwo
import Canon.Lemmas.Skein.Kink.SkewLine
import Canon.Lemmas.Skein.Pictures

/-!
# The rest of the picture misses the cells which undo the swap

The smoothing of the corner model is obtained from the standard crossing by three moves of one
band inside a cell (`Canon/Lemmas/Skein/ChebyshevFrobenius/UnswapModel.lean`).  In each move the
band which does not move has to stay outside the cell.  This file shows it for the three moves:
the lower band of the crossing is below the floor of the first cell, the arch is above the
ceiling of the second cell, and the second strand of the smoothing is below the floor of the
third cell.

## Main statements

* `Skein.KCF.underStrip_notMem_unswapCellOne`: the lower band of the standard crossing misses
  the cell of the first move.
* `Skein.KCF.unswapArchStrip_notMem_unswapCellTwo`: the arch misses the cell of the second move.
* `Skein.KCF.cornerStrandTwo_notMem_unswapCellThree`: the second strand of the smoothing misses
  the cell of the third move.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam
open Skein.DiscArc (plateau plateau_nonneg plateau_le_one plateau_of_le plateau_of_ge
  plateau_of_mem)

noncomputable section

namespace Skein.KCF

/-- In the first move the lower band of the standard crossing is below the floor of the cell:
the hill is at least `1/2` across the band. -/
theorem underStrip_notMem_unswapCellOne (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    underStrip (t, s) ∉ triangularChart unswapAxisPlan unswapHeightOne '' standardBall := by
  rw [mem_unswapCellOne_image]
  rintro ⟨-, -, h, -⟩
  rw [underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two, unswapFloorOne] at h
  have h1 : 1 / 2 ≤ hill (s / 4) := Skein.Kink.half_le_hill (by
    have := abs_le.1 hs
    nlinarith [this.1, this.2])
  have h2 := hill_nonneg t
  simp only at h
  linarith

/-- In the second move the arch is above the ceiling of the cell: under the arch the ceiling is
half the height of the arch, and `-1/100` where the arch has come down. -/
theorem unswapArchStrip_notMem_unswapCellTwo (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    unswapArchStrip (t, s) ∉ triangularChart unswapTurnPlan unswapHeightTwo '' standardBall := by
  rw [mem_unswapCellTwo_image]
  rintro ⟨-, -, -, h⟩
  have hs' := abs_le.1 hs
  simp only [unswapArchStrip, unswapCeilTwo, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  rw [plateau_of_mem (by norm_num) (by norm_num) (by linarith) (by linarith)] at h
  by_cases hL : |unswapLength t| ≤ 14 / 5
  · rw [unswapArch_of_abs_le hL] at h
    have := plateau_le_one (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) (unswapLength t)
    linarith
  · have hL' : 14 / 5 ≤ |unswapLength t| := (not_le.1 hL).le
    have h0 : plateau (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) (unswapLength t) = 0 := by
      rcases le_abs.1 hL' with h' | h'
      · exact plateau_of_ge (by norm_num) h'
      · exact plateau_of_le (by norm_num) (by linarith)
    have := unswapArch_nonneg (unswapLength t)
    rw [h0] at h
    linarith

/-- In the third move the second strand of the smoothing is below the floor of the cell. -/
theorem cornerStrandTwo_notMem_unswapCellThree {m s : ℝ} (hs : |s| ≤ 1) :
    cornerStrandTwo (m, s) ∉ triangularChart unswapAxisPlan unswapHeightThree '' standardBall := by
  rw [mem_unswapCellThree_image]
  rintro ⟨-, -, h, -⟩
  exact absurd h (not_le.2 (cornerStrandTwo_lt_unswapSep hs))

end Skein.KCF
