/-
The first strand of the infinity-smoothing of the corner model in the cell of the third move.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapHeightOne

/-!
# The first strand of the `∞`-smoothing in the cell of the third move

The third of the moves which undo the swap of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapModel`) lowers the arch to the first strand
`Skein.KCF.cornerStrandOne` of the `∞`-smoothing of the new crossing, inside the slab between
the floor `Skein.KCF.unswapSep` and the ceiling `Skein.KCF.unswapCeilThree`.  This file shows
that the strand, run through with the clock `Skein.KCF.unswapClock` of the cell, is a strand
with a good plan of that cell (`Skein.KCF.IsPlanStrand`): it is the flat strip of the cell over
the two ends of the square, it lies in the cell, it is an injective immersion, its plan is
injective, its core never heads west, and it is seen from above.

## Main statement

* `Skein.KCF.isPlanStrand_cornerStrandOne`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

/-- **The first strand of the `∞`-smoothing of the corner model is a strand with a good plan of
the cell of the third move**, in the clock of the cell. -/
theorem isPlanStrand_cornerStrandOne :
    IsPlanStrand unswapAxisPlan unswapHeightThree
      (fun q => cornerStrandOne (unswapClock q.1, q.2)) (1 / 4) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => cornerStrandOne (unswapClock q.1, q.2) :=
    contDiff_cornerStrandOne.comp ((contDiff_unswapClock.comp contDiff_fst).prodMk contDiff_snd)
  have hclock : ∀ t : ℝ, DifferentiableAt ℝ unswapClock t := fun t =>
    (hasDerivAt_unswapClock t).differentiableAt
  have hpos : ∀ t : ℝ, 0 < deriv unswapClock t := fun t =>
    lt_of_lt_of_le (by norm_num) (deriv_unswapClock_ge t)
  have hQ : ∀ q, DifferentiableAt ℝ cornerStrandOne q := fun q =>
    contDiff_cornerStrandOne.differentiable (by simp) q
  refine
    { pos := by norm_num
      contDiff := hσ
      flat := ?_
      mem := ?_
      inj := ?_
      injective_fderiv := ?_
      vel := ?_
      left := ?_
      plan_inj := ?_ }
  · intro t s ht ht3 hs
    have hs' : |s| ≤ 5 / 4 := by linarith
    have hs2 : |s| < 2 := by linarith
    rw [unswapCellThree_flat ht hs']
    show cornerStrandOne (unswapClock t, s) = _
    rcases le_abs.1 ht with h | h
    · rw [cornerStrandOne_of_ge (q := (unswapClock t, s)) hs2
        (by rw [unswapClock_of_ge h]; linarith), unswapClock_of_ge h, unswapLength_of_ge h]
      ext i
      fin_cases i
      · show (8 * t + 1599 / 4 + 1 / 4) / 80 - 23 / 10 = 3 - (3 - t) / 10
        ring
      · rfl
      · rfl
    · have h' : t ≤ -2 := by linarith
      rw [cornerStrandOne_of_le (q := (unswapClock t, s)) hs2
        (by rw [unswapClock_of_le h']; linarith), unswapClock_of_le h', unswapLength_of_le h']
      ext i
      fin_cases i
      · show -(14 / 5) + (8 * t + 33 / 4 - 1 / 4) / 80 = -3 + (t + 3) / 10
        ring
      · rfl
      · rfl
  · intro t ht s hs
    exact cornerStrandOne_mem_unswapCellThree (unswapClock_image ▸ mem_image_of_mem _ ht)
      (abs_le.2 hs)
  · intro t ht t' ht' s hs s' hs' h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (cornerStrandOne_inj (q := (unswapClock t, s))
      (q' := (unswapClock t', s')) (abs_le.2 hs) (abs_le.2 hs') h)
    exact ⟨strictMono_unswapClock.injective e1, e2⟩
  · intro t ht s hs
    exact injective_fderiv_clock (hQ _) (hclock t) (hpos t).ne'
      (injective_fderiv_cornerStrandOne (q := (unswapClock t, s)) (abs_le.2 hs))
  · intro t ht q hq
    obtain ⟨e1, e2⟩ := fderiv_unswapAxisPlan q
    have hL : 0 < deriv unswapLength q.1 :=
      lt_of_lt_of_le (by norm_num) (deriv_unswapLength_ge q.1)
    rw [e1, e2]
    beta_reduce
    rw [deriv_core_comp_clock (hQ _) (hclock t) 0, deriv_core_comp_clock (hQ _) (hclock t) 1]
    simp only [mul_one, mul_zero, zero_mul, sub_zero]
    rcases cornerStrandOne_vel (unswapClock t) with hv | hv
    · exact Or.inl (mul_pos (hpos t) hv)
    · exact Or.inr (mul_ne_zero hL.ne' (mul_ne_zero (hpos t).ne' hv))
  · intro t ht
    rw [← planDet_eq_deriv (hσ.differentiable (by simp) _), planDet_comp_clock (hQ _) (hclock t)]
    exact mul_pos (hpos t) (planDet_cornerStrandOne_pos _)
  · intro t₁ h₁ t₂ h₂ e0 e1
    obtain ⟨e, -⟩ := Prod.mk.inj (cornerStrandOne_plan_inj (q := (unswapClock t₁, 0))
      (q' := (unswapClock t₂, 0)) (by simp) (by simp) e0 e1)
    exact strictMono_unswapClock.injective e

end Skein.KCF
