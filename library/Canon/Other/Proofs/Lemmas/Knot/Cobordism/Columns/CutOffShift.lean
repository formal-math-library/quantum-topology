import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Shift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Cutting off a shift at one time

Multiplied by a function of the time that vanishes near one time and is one a little away from
it, a shift becomes one of comparable size that fixes the space at that time.

## Main results

* `IsSmallShift.exists_cutOff`.
-/

noncomputable section

open Set Function Metric
open scoped ContDiff Topology

namespace Canon

/-- A shift is cut off at a time at the cost of a factor in its size. -/
theorem IsSmallShift.exists_cutOff (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (1 : ℝ), ∀ ε w, IsSmallShift ε w → ∃ w', IsSmallShift (C * ε) w' ∧
      (∀ z, w' (z, t) = 0) ∧ (∀ p, η ≤ |p.2 - t| → w' p = w p) ∧ ∀ p, w p = 0 → w' p = 0 := by
  let b : ContDiffBump t := ⟨η / 2, η, by linarith, by linarith⟩
  have hb : ∀ n : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ n b x‖ ≤ M := fun n =>
    ((b.contDiff (n := (n : ℕ∞))).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
      (HasCompactSupport.iteratedFDeriv b.hasCompactSupport n)
  choose M hM using hb
  set f : SpaceTime → ℝ := fun p => 1 - b p.2
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (b.contDiff.comp contDiff_snd)
  have hfb : ∀ n : ℕ, ∀ p, ‖iteratedFDeriv ℝ n f p‖ ≤ 1 + max (M n) 0 := fun n p => by
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]
      refine le_trans ?_ (le_add_of_nonneg_right (le_max_right _ _))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> simp only [f] <;> linarith [b.nonneg (x := p.2), b.le_one (x := p.2)]
    · have hc : iteratedFDeriv ℝ (n + 1) f p =
          -iteratedFDeriv ℝ (n + 1) ((b : ℝ → ℝ) ∘ ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin 3)) ℝ) p := by
        show iteratedFDeriv ℝ (n + 1) ((fun _ => (1 : ℝ)) - (b : ℝ → ℝ) ∘
          ⇑(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p = _
        rw [iteratedFDeriv_sub_apply contDiff_const.contDiffAt
          ((b.contDiff (n := ((n + 1 : ℕ) : ℕ∞))).comp
            (ContinuousLinearMap.contDiff _)).contDiffAt,
          iteratedFDeriv_const_of_ne n.succ_ne_zero]
        simp
      rw [hc, norm_neg, ContinuousLinearMap.iteratedFDeriv_comp_right _ b.contDiff _
        (mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
          simpa using norm_snd_le q)).trans ?_
      linarith [hM (n + 1) (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ p),
        le_max_left (M (n + 1)) 0, le_max_right (M (n + 1)) 0]
  set C := 4 + max (M 0) 0 + 2 * max (M 1) 0 + max (M 2) 0
  refine ⟨C, by linarith [le_max_right (M 0) 0, le_max_right (M 1) 0, le_max_right (M 2) 0],
    fun ε w hw => ⟨fun p => f p • w p, ?_, fun z => ?_, fun p hp => ?_, fun p hp => by simp [hp]⟩⟩
  · have hjet : ∀ j ≤ 2, ∀ p, ‖iteratedFDeriv ℝ j (fun p => f p • w p) p‖ ≤ C * ε := by
      intro j hj p
      have hw' : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i w p‖ ≤ ε := fun i hi => by
        interval_cases i
        · rw [norm_iteratedFDeriv_zero]; exact hw.norm_le p
        · rw [norm_iteratedFDeriv_one]; exact hw.norm_fderiv_le p
        · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
          exact hw.norm_fderiv_fderiv_le p
      refine (norm_iteratedFDeriv_smul_le hf hw.contDiff p (mod_cast le_top)).trans ?_
      calc ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (j - i) w p‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (1 + max (M i) 0) * ε := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul
              (mul_le_mul_of_nonneg_left (hfb i p) (Nat.cast_nonneg _)) (hw' _ (by omega))
              (norm_nonneg _) (by positivity)
        _ ≤ C * ε := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hw.nonneg
            interval_cases j <;> simp [Finset.sum_range_succ, C] <;>
              linarith [le_max_right (M 0) 0, le_max_right (M 1) 0, le_max_right (M 2) 0]
    refine ⟨hf.smul hw.contDiff, fun x => by simp [hw.apply_zero], fun x => by simp [hw.apply_one],
      fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simpa using hjet 0 (by norm_num) p
    · simpa [norm_iteratedFDeriv_one] using hjet 1 (by norm_num) p
    · simpa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] using hjet 2 le_rfl p
  · simp [f, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
  · simp [f, b.zero_of_le_dist (x := p.2) (by rw [Real.dist_eq]; exact hp)]

end Canon

end
