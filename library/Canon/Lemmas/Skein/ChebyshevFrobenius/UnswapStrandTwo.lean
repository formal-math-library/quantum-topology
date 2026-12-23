/-
The second strand of the smoothed corner model as a strand of the cell of the second move.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapHeightTwo

/-!
# The second strand in the cell of the second move

The second move of the chain which undoes the swap of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapModel`) carries the lower band of the standard
crossing, inside the cell `triangularChart unswapTurnPlan unswapHeightTwo`, to the second strand
`Skein.KCF.cornerStrandTwo` of the `∞`-smoothing of the new crossing.  This file shows that the
strand, run through with the clock `Skein.KCF.unswapClock` of the cell, is a strand with a good
plan in that cell (`Skein.KCF.IsPlanStrand`): it is the flat strip of the cell near its two
ends, it lies in the cell, its plan is injective, it is an immersion seen from above, and its
core never runs against the first axis of the cell, which points northwards.

## Main statements

* `Skein.KCF.cornerStrandTwo_unswapClock`: the two ends of the strand in the parameter of the
  cell.
* `Skein.KCF.isPlanStrand_cornerStrandTwo`: the strand has a good plan in the cell of the second
  move.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

/-- Near the two ends of the cell of the second move the second strand is its flat strip: the
southern and the northern arm of the cross. -/
theorem cornerStrandTwo_unswapClock {t s : ℝ} (ht : 2 ≤ |t|) (hs : |s| < 2) :
    cornerStrandTwo (unswapClock t, s) = !₂[-(s / 4), unswapLength t, 0] := by
  rcases le_abs'.1 ht with h | h
  · rw [cornerStrandTwo_of_le (q := (unswapClock t, s)) hs
      (by rw [unswapClock_of_le h]; linarith), unswapClock_of_le h, unswapLength_of_le h]
    ext i
    fin_cases i
    · rfl
    · show -(14 / 5) + (8 * t + 33 / 4 - 1 / 4) / 80 = -3 + (t + 3) / 10
      ring
    · rfl
  · rw [cornerStrandTwo_of_ge (q := (unswapClock t, s)) hs
      (by rw [unswapClock_of_ge h]; linarith), unswapClock_of_ge h, unswapLength_of_ge h]
    ext i
    fin_cases i
    · rfl
    · show (8 * t + 1599 / 4 + 1 / 4) / 80 - 23 / 10 = 3 - (3 - t) / 10
      ring
    · rfl

/-- **The second strand has a good plan in the cell of the second move.** -/
theorem isPlanStrand_cornerStrandTwo :
    IsPlanStrand unswapTurnPlan unswapHeightTwo
      (fun q => cornerStrandTwo (unswapClock q.1, q.2)) (1 / 4) := by
  have hd : ∀ t s : ℝ, DifferentiableAt ℝ cornerStrandTwo (unswapClock t, s) := fun t s =>
    contDiff_cornerStrandTwo.differentiable (by simp) _
  have hα : ∀ t : ℝ, DifferentiableAt ℝ unswapClock t := fun t =>
    (hasDerivAt_unswapClock t).differentiableAt
  have hpos : ∀ t : ℝ, 0 < deriv unswapClock t := fun t =>
    lt_of_lt_of_le (by norm_num) (deriv_unswapClock_ge t)
  refine
    { pos := by norm_num
      contDiff := contDiff_cornerStrandTwo.comp
        ((contDiff_unswapClock.comp contDiff_fst).prodMk contDiff_snd)
      flat := fun t s ht _ hs => ?_
      mem := fun t ht s hs => ?_
      inj := fun t _ t' _ s hs s' hs' h => ?_
      injective_fderiv := fun t _ s hs => ?_
      vel := fun t _ q _ => ?_
      left := fun t _ => ?_
      plan_inj := fun t₁ _ t₂ _ e0 e1 => ?_ }
  · rw [unswapCellTwo_flat ht]
    exact cornerStrandTwo_unswapClock ht (by linarith)
  · refine cornerStrandTwo_mem_unswapCellTwo ?_ (abs_le.2 hs)
    rw [← unswapClock_image]
    exact mem_image_of_mem _ ht
  · have h2 := cornerStrandTwo_plan_inj (q := (unswapClock t, s)) (q' := (unswapClock t', s'))
      (abs_le.2 hs) (abs_le.2 hs') (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact ⟨strictMono_unswapClock.injective h3, h4⟩
  · exact injective_fderiv_clock (Q := cornerStrandTwo) (α := unswapClock) (hd t s) (hα t)
      (hpos t).ne' (injective_fderiv_cornerStrandTwo (abs_le.2 hs))
  · rw [(fderiv_unswapTurnPlan q).1, (fderiv_unswapTurnPlan q).2]
    have hx := deriv_core_comp_clock (Q := cornerStrandTwo) (α := unswapClock) (hd t 0) (hα t) 0
    have hy := deriv_core_comp_clock (Q := cornerStrandTwo) (α := unswapClock) (hd t 0) (hα t) 1
    have hL : 0 < deriv unswapLength q.1 :=
      lt_of_lt_of_le (by norm_num) (deriv_unswapLength_ge q.1)
    show 0 < deriv (fun τ => cornerStrandTwo (unswapClock τ, 0) 0) t * 0 -
          deriv (fun τ => cornerStrandTwo (unswapClock τ, 0) 1) t * -1 ∨
        0 * deriv (fun τ => cornerStrandTwo (unswapClock τ, 0) 1) t -
          deriv unswapLength q.1 * deriv (fun τ => cornerStrandTwo (unswapClock τ, 0) 0) t ≠ 0
    rw [hx, hy]
    rcases cornerStrandTwo_vel (unswapClock t) with hv | hv
    · refine Or.inl ?_
      have := mul_pos (hpos t) hv
      linarith
    · refine Or.inr ?_
      rw [zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hL.ne' (mul_ne_zero (hpos t).ne' hv)
  · have hx := deriv_core_comp_clock (Q := cornerStrandTwo) (α := unswapClock) (hd t 0) (hα t) 0
    have hy := deriv_core_comp_clock (Q := cornerStrandTwo) (α := unswapClock) (hd t 0) (hα t) 1
    show 0 < deriv (fun τ => cornerStrandTwo (unswapClock τ, 0) 0) t *
          fderiv ℝ (fun q : ℝ × ℝ => cornerStrandTwo (unswapClock q.1, q.2)) (t, 0) (0, 1) 1 -
        deriv (fun τ => cornerStrandTwo (unswapClock τ, 0) 1) t *
          fderiv ℝ (fun q : ℝ × ℝ => cornerStrandTwo (unswapClock q.1, q.2)) (t, 0) (0, 1) 0
    rw [hx, hy, fderiv_transverse_comp_clock (hd t 0) (hα t)]
    have := mul_pos (hpos t) (cornerStrandTwo_left (unswapClock t))
    linarith
  · have h2 := cornerStrandTwo_plan_inj (q := (unswapClock t₁, 0)) (q' := (unswapClock t₂, 0))
      (by norm_num) (by norm_num) e0 e1
    exact strictMono_unswapClock.injective (Prod.mk.inj h2).1

end Skein.KCF
