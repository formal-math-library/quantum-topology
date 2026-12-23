/-
The time of the round closure of a drawn closed braid.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The time of a drawing

The turn as a function of the height, one turn backwards over the height `4`: the coupons stand in
the lower half of the cube, the word in its upper half, and the rest of the turn is short.

## Main results

* `ShortProofs.SurgeryHQFT.exists_drawnTime`: such a time exists.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A time that runs linearly from `3/16` down to `-3/16` on the lower half of the unit interval
and has reached `-25/32` at its end. -/
theorem exists_drawnTime : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ u, deriv τ u < 0) ∧
    (∀ u, τ (u + 4) = τ u - 1) ∧ (∀ u ∈ Icc (0 : ℝ) (1 / 2), τ u = 3 / 16 - 3 / 4 * u) ∧
    τ 1 = -25 / 32 := by
  let φ : ℝ → ℝ := fun x => 3 * x + 7 / 32 * smoothStep (5 / 32) (1 / 4) x
  have hab : (5 / 32 : ℝ) < 1 / 4 := by norm_num
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_smoothStep _ _))
  have hφ0 : φ 0 = 0 := by
    simp only [φ, mul_zero, smoothStep_of_le hab (by norm_num : (0 : ℝ) ≤ 5 / 32), zero_add]
  have hφ1 : φ (1 / 4) = 31 / 32 := by
    simp only [φ, smoothStep_of_ge hab le_rfl]
    norm_num
  obtain ⟨σ, hσ, hpos, heq, c', d', hc', hd', hl, hr⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (φ := φ) (a := 0) (b := 1 / 4) (c := -1 / 64)
      (d := 63 / 64) hφ (fun x _ => by
        have h := ((hasDerivAt_id x).const_mul (3 : ℝ)).add
          (((contDiff_smoothStep (5 / 32) (1 / 4)).differentiable (by simp) x).hasDerivAt.const_mul
            (7 / 32 : ℝ))
        rw [show deriv φ x = _ from h.deriv]
        linarith [deriv_smoothStep_nonneg hab x])
      (by norm_num) (by norm_num) (by norm_num) (by rw [hφ0]; norm_num) (by rw [hφ1]; norm_num)
  obtain ⟨ρ, hρ, hρpos, hρper, hρeq⟩ :=
    SmoothReparam.exists_periodic_of_eq_id hσ hpos hc' (by linarith) hl hr
  refine ⟨fun u => 3 / 16 - ρ (u / 4), contDiff_const.sub (hρ.comp (contDiff_id.div_const 4)),
    fun u => ?_, fun u => ?_, fun u hu => ?_, ?_⟩
  · have h := ((hρ.differentiable (by simp) (u / 4)).hasDerivAt.comp u
      ((hasDerivAt_id u).div_const 4)).const_sub (3 / 16 : ℝ)
    rw [show deriv (fun u => 3 / 16 - ρ (u / 4)) u = _ from h.deriv]
    linarith [hρpos (u / 4)]
  · show 3 / 16 - ρ ((u + 4) / 4) = 3 / 16 - ρ (u / 4) - 1
    rw [show (u + 4) / 4 = u / 4 + 1 by ring, hρper]
    ring
  · show 3 / 16 - ρ (u / 4) = _
    rw [hρeq _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      heq _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    simp only [φ, smoothStep_of_le hab (show u / 4 ≤ 5 / 32 by linarith [hu.2])]
    ring
  · show 3 / 16 - ρ (1 / 4) = _
    rw [hρeq _ ⟨by norm_num, by norm_num⟩, heq _ ⟨by norm_num, le_rfl⟩, hφ1]
    norm_num

end ShortProofs.SurgeryHQFT

end
