/-
Sums of the samples of a function of class C¹ against the sixth roots of unity.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A sine sum

The factors `sin (π s / 3)` have period six and sum zero, so the samples of a function of class `C¹`
cancel in the interior of the unit interval, and half of each end is left.

* `StatementNotions.Berger.tendsto_sum_sin_mul`: the limit is `(√3 / 2) (f 0 + f 1)`.
-/

open Filter Finset Real
open scoped Topology

noncomputable section

namespace StatementNotions.Berger

/-- The second differences of a function of class `C¹` are small compared with the step. -/
theorem exists_forall_abs_secondDifference_le {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x h : ℝ, 0 ≤ x → 0 < h → h < δ → x + 2 * h ≤ 1 →
      |f (x + 2 * h) - 2 * f (x + h) + f x| ≤ ε * h := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (derivWithin f (Set.Icc 0 1) x) x := fun x hx =>
    (hf.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)) ε hε
  refine ⟨δ / 2, half_pos hδ, fun x h hx hh hhδ hx1 => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_hasDerivAt_eq_slope f _ (show x < x + h by linarith)
    (hf.continuousOn.mono (Set.Icc_subset_Icc hx (by linarith)))
    fun y hy => hd y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨b, hb, hb'⟩ := exists_hasDerivAt_eq_slope f _ (show x + h < x + 2 * h by linarith)
    (hf.continuousOn.mono (Set.Icc_subset_Icc (by linarith) hx1))
    fun y hy => hd y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdist : dist b a < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [ha.2, hb.1])]
    linarith [ha.1, hb.2]
  have hab := hu b ⟨by linarith [hb.1], by linarith [hb.2]⟩ a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ hdist
  rw [eq_div_iff (by linarith)] at ha' hb'
  have hval : f (x + 2 * h) - 2 * f (x + h) + f x =
      (derivWithin f (Set.Icc 0 1) b - derivWithin f (Set.Icc 0 1) a) * h := by
    linear_combination ha' - hb'
  rw [hval, abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right hab.le hh.le

/-- Summation by parts, six samples at a time. -/
theorem sum_sin_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ s ∈ range (6 * m + 3), sin (π * s / 3) * g s = √3 / 4 * (g 1 + g 2 + g (6 * m + 1) +
      g (6 * m + 2) + ∑ j ∈ range m, ((g (6 * j + 7) - 2 * g (6 * j + 4) + g (6 * j + 1)) +
        (g (6 * j + 8) - 2 * g (6 * j + 5) + g (6 * j + 2)))) := by
  have h1 : sin (π * 1 / 3) = √3 / 2 := by rw [mul_one, sin_pi_div_three]
  have h2 : sin (π * 2 / 3) = √3 / 2 := by
    rw [← sin_pi_div_three, ← sin_pi_sub]
    ring_nf
  have hsin : ∀ r : ℝ, sin (π * (r + 3) / 3) = -sin (π * r / 3) := fun r => by
    rw [← Real.sin_add_pi]
    ring_nf
  induction m with
  | zero => norm_num [sum_range_succ, h1, h2]; ring
  | succ m ih =>
    have hm : ∀ r : ℝ, sin (π * (6 * m + r) / 3) = sin (π * r / 3) := fun r => by
      rw [← Real.sin_add_nat_mul_two_pi (π * r / 3) m]
      ring_nf
    have h3 : sin (π * ((6 * m + 3 : ℕ) : ℝ) / 3) = 0 := by
      push_cast
      rw [hm, mul_div_cancel_right₀ _ three_ne_zero, sin_pi]
    have h4 : sin (π * ((6 * m + 4 : ℕ) : ℝ) / 3) = -(√3 / 2) := by
      push_cast
      rw [hm, ← h1, ← hsin]
      norm_num
    have h5 : sin (π * ((6 * m + 5 : ℕ) : ℝ) / 3) = -(√3 / 2) := by
      push_cast
      rw [hm, ← h2, ← hsin]
      norm_num
    have hnat : ∀ n : ℕ, sin (π * ((n + 3 : ℕ) : ℝ) / 3) = -sin (π * n / 3) := fun n => by
      rw [← hsin]
      push_cast
      rfl
    have e : range (6 * (m + 1) + 3) = range (6 * m + 3 + 1 + 1 + 1 + 1 + 1 + 1) := rfl
    rw [e, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ, h3, h4, h5, hnat (6 * m + 3), hnat (6 * m + 4),
      hnat (6 * m + 5), h3, h4, h5]
    ring_nf

/-- **A sine sum.** Against the values of `sin (π s / 3)` the samples of a function of class `C¹` on
the unit interval, at the inner multiples of `1 / (12 n + 3)`, cancel up to the values at the
ends. -/
theorem tendsto_sum_sin_mul {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ => ∑ s ∈ Icc 1 (12 * n + 2), sin (π * s / 3) * f (s / (12 * n + 3))) atTop
      (𝓝 (√3 / 2 * (f 0 + f 1))) := by
  let u : ℕ → ℝ := fun n => (12 * n + 3 : ℝ)⁻¹
  have hpos : ∀ n : ℕ, 0 < (12 * n + 3 : ℝ) := fun n => by positivity
  have hu0 : ∀ n, 0 < u n := fun n => inv_pos.2 (hpos n)
  have hu : ∀ n, (12 * n + 3) * u n = 1 := fun n => mul_inv_cancel₀ (hpos n).ne'
  have hu3 : ∀ n, 3 * u n ≤ 1 := fun n => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hu0 n).le
    linarith [hu n]
  have hu1 : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  -- the ends
  have hend : ∀ (a b : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → (∀ n, a + b * u n ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun n => f (a + b * u n)) atTop (𝓝 (f a)) := fun a b ha hb =>
    (hf.continuousOn _ ha).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa using (hu1.const_mul b).const_add a, Eventually.of_forall hb⟩)
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA := (((hend 0 1 h01 fun n => ⟨by linarith [hu0 n], by linarith [hu3 n, hu0 n]⟩).add
    (hend 0 2 h01 fun n => ⟨by linarith [hu0 n], by linarith [hu3 n, hu0 n]⟩)).add
    (hend 1 (-2) h11 fun n => ⟨by linarith [hu3 n, hu0 n], by linarith [hu0 n]⟩)).add
    (hend 1 (-1) h11 fun n => ⟨by linarith [hu3 n, hu0 n], by linarith [hu0 n]⟩)
  -- the second differences
  have hB : Tendsto (fun n : ℕ => ∑ j ∈ range (2 * n),
      ((f ((6 * j + 1) * u n + 2 * (3 * u n)) - 2 * f ((6 * j + 1) * u n + 3 * u n) +
        f ((6 * j + 1) * u n)) + (f ((6 * j + 2) * u n + 2 * (3 * u n)) -
        2 * f ((6 * j + 2) * u n + 3 * u n) + f ((6 * j + 2) * u n)))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := exists_forall_abs_secondDifference_le hf (half_pos hε)
    filter_upwards [(hu1.const_mul 3).eventually_lt_const (show 3 * (0 : ℝ) < δ by simpa)] with n hn
    rw [dist_zero_right]
    have h3 : 0 < 3 * u n := by linarith [hu0 n]
    have hj : ∀ j ∈ range (2 * n), (6 * j + 8) * u n ≤ 1 := fun j hj => by
      rw [← hu n]
      refine mul_le_mul_of_nonneg_right ?_ (hu0 n).le
      have : 6 * j + 8 ≤ 12 * n + 3 := by linarith [mem_range.1 hj]
      exact_mod_cast this
    have hj0 : ∀ j : ℕ, 0 ≤ j * u n := fun j => mul_nonneg j.cast_nonneg (hu0 n).le
    refine lt_of_le_of_lt (norm_sum_le_of_le _ fun j hj' => (norm_add_le _ _).trans (add_le_add
      (h _ (3 * u n) (by linarith [hj0 j, hu0 n]) h3 hn (by linarith [hj j hj', hu0 n]))
      (h _ (3 * u n) (by linarith [hj0 j, hu0 n]) h3 hn (by linarith [hj j hj'])))) ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    nlinarith [hu n, hu0 n, hj0 n]
  have hlim := (hA.add hB).const_mul (√3 / 4)
  refine (hlim.congr fun n => ?_).trans_eq ?_
  · have hg := sum_sin_mul_eq (fun s : ℕ => f (s / (12 * n + 3))) (2 * n)
    have h0 : range (6 * (2 * n) + 3) = insert 0 (Icc 1 (12 * n + 2)) := by
      ext s
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [h0, sum_insert (by simp)] at hg
    simp only [Nat.cast_zero, mul_zero, zero_div, sin_zero, zero_mul, zero_add] at hg
    have key : ∀ (s : ℕ) {x : ℝ}, x = s * u n → f x = f (s / (12 * n + 3)) := fun s x hx => by
      rw [hx]
      rfl
    rw [hg]
    refine congrArg (√3 / 4 * ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (key 1 ?_) (key 2 ?_)) (key _ ?_)) (key _ ?_))
      (sum_congr rfl fun j _ => congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· - 2 * ·) (key _ ?_) (key _ ?_)) (key _ ?_))
        (congrArg₂ (· + ·) (congrArg₂ (· - 2 * ·) (key _ ?_) (key _ ?_)) (key _ ?_)))) <;>
    push_cast <;> linarith [hu n]
  · rw [add_zero]
    ring_nf

end StatementNotions.Berger
