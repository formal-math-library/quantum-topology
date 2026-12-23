/-
The second strand of the `0`-smoothing of the corner model is an immersion.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The second strand of the `0`-smoothing of the corner model is an immersion

The strand `Skein.KCF.cornerZeroTwo` is glued from five pieces: two bands of the smoothing of
the old crossing, the sag run through backwards, the corner in the chart of the new crossing,
and the finger.  Each piece is an immersion on the closed strip of its transverse parameter, and
the clocks of the pieces have non-zero speed, so the strand is an immersion
(`Skein.KCF.injective_fderiv_cornerZeroTwo`).
-/

open scoped Topology

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- The second strand of the `0`-smoothing of the corner model is an immersion on the closed
strip `|s| ≤ 1`. -/
theorem injective_fderiv_cornerZeroTwo (m : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective (fderiv ℝ cornerZeroTwo (m, s)) := by
  have hs2 : |((m, s) : ℝ × ℝ).2| < 2 := lt_of_le_of_lt hs (by norm_num)
  rcases lt_or_ge m (-20) with h | h
  · -- the band of the old smoothing from the east to the south
    have hα : HasDerivAt (fun m : ℝ => (m + 815 / 4) / 80) (1 / 80) m :=
      ((hasDerivAt_id' m).add_const (815 / 4)).div_const 80
    rw [(cornerZeroTwo_eventuallyEq_east hs2 (show ((m, s) : ℝ × ℝ).1 < -(31 / 4) by
      show m < _; linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := smoothingStrip (axis 0) (axis 3))
      (α := fun m : ℝ => (m + 815 / 4) / 80)
      ((contDiff_smoothingStrip _ _).differentiable (by simp) _) hα.differentiableAt
      (by rw [hα.deriv]; norm_num) (injective_fderiv_smoothingStrip (Or.inr (by decide)) hs)
  rcases lt_or_ge m (-2) with h' | h'
  · -- the sag, backwards
    have hα : HasDerivAt (fun m : ℝ => (1 / 4 - m) / 4) (-1 / 4) m :=
      ((hasDerivAt_id' m).const_sub (1 / 4)).div_const 4
    rw [(cornerZeroTwo_eventuallyEq_sag hs2 (show -(255 / 4) < ((m, s) : ℝ × ℝ).1 by
      show _ < m; linarith) (show ((m, s) : ℝ × ℝ).1 < -(7 / 4) by show m < _; linarith)).fderiv_eq]
    exact injective_fderiv_clock_neg (Q := cornerSag) (α := fun m : ℝ => (1 / 4 - m) / 4)
      (contDiff_cornerSag.differentiable (by simp) _) hα.differentiableAt
      (by rw [hα.deriv]; norm_num) (injective_fderiv_cornerSag _ _)
  rcases lt_or_ge m 2 with h'' | h''
  · -- the corner in the chart of the new crossing
    rw [(cornerZeroTwo_eventuallyEq_cross hs2 (show -(23 / 4) < ((m, s) : ℝ × ℝ).1 by
      show _ < m; linarith) (show ((m, s) : ℝ × ℝ).1 < 23 / 4 by show m < _; linarith)).fderiv_eq]
    exact injective_fderiv_cornerArc (Or.inr (by decide)) hs
  rcases lt_or_ge m 20 with h3 | h3
  · -- the finger
    have hα : HasDerivAt (fun m : ℝ => (m + 1 / 4) / 4) (1 / 4) m :=
      ((hasDerivAt_id' m).add_const (1 / 4)).div_const 4
    rw [(cornerZeroTwo_eventuallyEq_finger hs2 (show 7 / 4 < ((m, s) : ℝ × ℝ).1 by
      show _ < m; linarith) (show ((m, s) : ℝ × ℝ).1 < 255 / 4 by show m < _; linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := cornerFinger) (α := fun m : ℝ => (m + 1 / 4) / 4)
      (contDiff_cornerFinger.differentiable (by simp) _) hα.differentiableAt
      (by rw [hα.deriv]; norm_num) (injective_fderiv_cornerFinger _ _)
  · -- the band of the old smoothing from the west to the north
    have hα : HasDerivAt (fun m : ℝ => (m - 815 / 4) / 80) (1 / 80) m :=
      ((hasDerivAt_id' m).sub_const (815 / 4)).div_const 80
    rw [(cornerZeroTwo_eventuallyEq_north hs2 (show 31 / 4 < ((m, s) : ℝ × ℝ).1 by
      show _ < m; linarith)).fderiv_eq]
    exact injective_fderiv_clock (Q := smoothingStrip (axis 2) (axis 1))
      (α := fun m : ℝ => (m - 815 / 4) / 80)
      ((contDiff_smoothingStrip _ _).differentiable (by simp) _) hα.differentiableAt
      (by rw [hα.deriv]; norm_num) (injective_fderiv_smoothingStrip (Or.inr (by decide)) hs)

end Skein.KCF
