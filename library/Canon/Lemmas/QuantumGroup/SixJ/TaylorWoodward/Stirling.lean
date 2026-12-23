import Canon.Lemmas.SixJ.GammaBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stirling's formula in the right half-plane

The logarithm of `Γ` on `0 < re z` given by Stirling's formula, with bounds on its remainder
`SixJ.stirlingRem`, its analyticity and a bound on its variation.
-/

noncomputable section

open Filter Topology Complex SixJ

namespace QuantumGroup.SixJAsymptotic

/-- A logarithm of `Γ` in the right half-plane. -/
def stirlingLogGamma (z : ℂ) : ℂ :=
  (z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + stirlingRem z

/-- Right of the imaginary axis a point lies off the cut. -/
theorem mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ slitPlane := Or.inl hz

/-- The remainder satisfies the first-order recursion. -/
theorem stirlingRem_eq {z : ℂ} (hz : 0 < z.re) :
    stirlingRem z = stirlingStep z + stirlingRem (z + 1) := by
  rw [stirlingRem, (summable_stirlingStep (mem_slitPlane_of_re_pos hz)).tsum_eq_zero_add,
    stirlingRem, Nat.cast_zero, add_zero]
  congr 1
  exact tsum_congr fun n => by rw [Nat.cast_add_one, add_assoc, add_comm (1 : ℂ)]

/-- The step is analytic on the right half-plane. -/
theorem differentiableAt_stirlingStep {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ stirlingStep z :=
  ((differentiableAt_id.add_const _).mul
    (((differentiableAt_id.add_const _).clog (mem_slitPlane_of_re_pos (by simp; linarith))).sub
      (differentiableAt_log (mem_slitPlane_of_re_pos hz)))).sub_const _

/-- Far to the right the remainder is small. -/
theorem norm_stirlingRem_le {z : ℂ} (hz : 2 ≤ z.re) :
    ‖stirlingRem z‖ ≤ 4 / z.re := by
  have hle : ∀ n : ℕ, ‖stirlingStep (z + n)‖ ≤
      2 * (1 / (z.re + n - 1) - 1 / (z.re + n)) := fun n => by
    have h0 : z.re + n ≤ ‖z + n‖ := le_trans (le_of_eq (by simp)) (re_le_norm _)
    have hn := Nat.cast_nonneg (α := ℝ) n
    refine (norm_stirlingStep_le (mem_slitPlane_of_re_pos (by simp; linarith)) (by linarith)).trans ?_
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    have : 0 < z.re + n - 1 := by linarith
    have h1 : 2 * ((1 * (z.re + n) - (z.re + n - 1) * 1) / ((z.re + n - 1) * (z.re + n))) =
        2 / ((z.re + n - 1) * (z.re + n)) := by ring
    rw [h1]
    gcongr
    nlinarith
  have hsum : HasSum (fun n : ℕ => 2 * (1 / (z.re + n - 1) - 1 / (z.re + n)))
      (2 * (1 / (z.re - 1))) := by
    refine HasSum.mul_left 2 ?_
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (z.re + n - 1) - 1 / (z.re + n)) =
          1 / (z.re - 1) - 1 / (z.re + N - 1) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]
          ring_nf
      simp only [this]
      have h0 : Tendsto (fun N : ℕ => 1 / (z.re + N - 1)) atTop (𝓝 0) := by
        simp only [one_div, add_sub_right_comm]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := 1 / (z.re - 1))).sub h0
    · intro n
      have hn := Nat.cast_nonneg (α := ℝ) n
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine (tsum_of_norm_bounded hsum hle).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The remainder is analytic on the right half-plane. -/
theorem differentiableAt_stirlingRem {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ stirlingRem z := by
  have hfar : DifferentiableOn ℂ stirlingRem {w : ℂ | 2 < w.re} := by
    refine differentiableOn_tsum_of_summable_norm
      (Real.summable_one_div_nat_pow.2 one_lt_two |>.comp_injective
        (add_left_injective 1) |>.mul_left 2) (fun n => ?_) (isOpen_lt continuous_const continuous_re)
      fun n w hw => ?_
    · intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      have hn := Nat.cast_nonneg (α := ℝ) n
      exact ((differentiableAt_stirlingStep (z := w + n) (by simp; linarith)).comp w
        (differentiableAt_id.add_const _)).differentiableWithinAt
    · simp only [Set.mem_ofPred_eq] at hw
      have h0 : w.re + n ≤ ‖w + n‖ := le_trans (le_of_eq (by simp)) (re_le_norm _)
      have hn := Nat.cast_nonneg (α := ℝ) n
      refine (norm_stirlingStep_le (mem_slitPlane_of_re_pos (by simp; linarith)) (by linarith)).trans ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      rw [mul_one_div]
      gcongr
      linarith
  have step : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ stirlingRem (w + 1) →
      DifferentiableAt ℂ stirlingRem w := fun w hw h => by
    have : DifferentiableAt ℂ (fun v => stirlingStep v + stirlingRem (v + 1)) w :=
      (differentiableAt_stirlingStep hw).add (h.comp w (differentiableAt_id.add_const _))
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with v hv
    exact stirlingRem_eq hv
  refine step z hz (step _ (by simp; linarith) ?_)
  exact hfar.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
    (by simp; linarith))

/-- The remainder is `O (1 / re z)` on `1/2 ≤ re z`. -/
theorem exists_norm_stirlingRem_le :
    ∃ C, 0 < C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → ‖stirlingRem z‖ ≤ C / z.re := by
  refine ⟨200, by norm_num, fun z hz => ?_⟩
  rcases le_or_gt 2 z.re with h | h
  · exact (norm_stirlingRem_le h).trans (by gcongr; norm_num)
  have hterm : ∀ w : ℂ, 1 / 2 ≤ w.re → ‖stirlingStep w‖ ≤ 16 := fun w hw => by
    rcases le_or_gt 2 ‖w‖ with h2 | h2
    · refine (norm_stirlingStep_le (mem_slitPlane_of_re_pos (by linarith)) h2).trans ((div_le_div_of_nonneg_left zero_le_two
        (by norm_num : (0 : ℝ) < 2 ^ 2) (by gcongr)).trans (by norm_num))
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) ((re_le_norm w))
    have hinv : ‖1 / w‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ hw0]
      nlinarith [re_le_norm w]
    have hre : 1 ≤ (1 + 1 / w).re := by
      rw [add_re, one_re, one_div, inv_re]
      have : 0 ≤ w.re / normSq w := div_nonneg (by linarith) (normSq_nonneg _)
      linarith
    have h1 : ‖1 + 1 / w‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hlog : ‖log (1 + 1 / w)‖ ≤ 5.5 := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      have hn : 1 ≤ ‖1 + 1 / w‖ := hre.trans (re_le_norm _)
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ‖1 + 1 / w‖ by linarith)
      have h4 : |arg (1 + 1 / w)| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 (by linarith)
      have h5 := Real.pi_le_four
      rw [abs_of_nonneg (Real.log_nonneg hn)]
      linarith
    have hwh : ‖w + 1 / 2‖ ≤ 2.5 := (norm_add_le _ _).trans (by norm_num; linarith)
    calc ‖stirlingStep w‖ ≤ ‖(w + 1 / 2) * log (1 + 1 / w)‖ + ‖(1 : ℂ)‖ := by
          rw [stirlingStep, log_add_one_sub_log (mem_slitPlane_of_re_pos (by linarith)), one_div w]
          exact norm_sub_le _ _
      _ ≤ 2.5 * 5.5 + 1 := by rw [norm_mul, norm_one]; gcongr
      _ ≤ 16 := by norm_num
  have e : stirlingRem z =
      stirlingStep z + (stirlingStep (z + 1) + stirlingRem (z + 1 + 1)) := by
    rw [stirlingRem_eq (by linarith), stirlingRem_eq (z := z + 1) (by simp; linarith)]
  have h3 : ‖stirlingRem (z + 1 + 1)‖ ≤ 2 :=
    (norm_stirlingRem_le (by simp; linarith)).trans (by
      rw [div_le_iff₀ (by simp; linarith)]; simp; linarith)
  have : ‖stirlingRem z‖ ≤ 34 := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine le_trans (add_le_add (hterm z hz) ((norm_add_le _ _).trans
      (add_le_add (hterm _ (by simp; linarith)) h3))) (by norm_num)
  refine this.trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The remainder varies by at most a multiple of the distance over the square of the real part. -/
theorem exists_norm_stirlingRem_sub_le :
    ∃ C, 0 < C ∧ ∀ σ : ℝ, 1 ≤ σ → ∀ a b : ℂ, σ ≤ a.re → σ ≤ b.re →
      ‖stirlingRem a - stirlingRem b‖ ≤ C / σ ^ 2 * ‖a - b‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_stirlingRem_le
  refine ⟨4 * C, by positivity, fun σ hσ a b ha hb => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := {w : ℂ | σ ≤ w.re})
    (fun w hw => differentiableAt_stirlingRem (lt_of_lt_of_le (by linarith) hw))
    (fun w hw => ?_) (convex_halfSpace_re_ge σ) hb ha
  simp only [Set.mem_ofPred_eq] at hw
  have hwp : 0 < w.re := by linarith
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (R := w.re / 2) (C := C / (w.re / 2))
    (by linarith) ?_ ?_).trans ?_
  · refine (DifferentiableOn.diffContOnCl fun v hv => ?_)
    rw [closure_ball _ (by linarith : w.re / 2 ≠ 0), Metric.mem_closedBall, dist_eq] at hv
    have := (abs_re_le_norm (v - w)).trans hv
    rw [sub_re, abs_le] at this
    exact (differentiableAt_stirlingRem (by linarith)).differentiableWithinAt
  · intro v hv
    rw [Metric.mem_sphere, dist_eq] at hv
    have := (abs_re_le_norm (v - w)).trans hv.le
    rw [sub_re, abs_le] at this
    refine (hbd v (by linarith)).trans ?_
    gcongr
    linarith
  · rw [div_div]
    calc C / (w.re / 2 * (w.re / 2)) = 4 * C / w.re ^ 2 := by field_simp; ring
      _ ≤ 4 * C / σ ^ 2 := by gcongr

/-- The exponential of the logarithm is `Γ`. -/
theorem exp_stirlingLogGamma {z : ℂ} (hz : z ∈ slitPlane) : exp (stirlingLogGamma z) = Gamma z := by
  rw [Gamma_eq_stirling hz, stirlingMain, stirlingLogGamma, exp_add,
    exp_add, ← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  ring_nf

end QuantumGroup.SixJAsymptotic
