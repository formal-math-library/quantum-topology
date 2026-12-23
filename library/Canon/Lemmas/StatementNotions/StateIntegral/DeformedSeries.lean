/-
The deformed q-series of the figure-eight knot on the whole plane.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantDeformed

/-!
# The deformed q-series of the figure-eight knot on the whole plane

The deformation `FigureEightDescendant.deformedSeries` of the first descendant series is an entire
function of its parameter.

## Main results

* `StatementNotions.StateIntegral.summable_deformedTerm`
* `StatementNotions.StateIntegral.differentiable_deformedSeries`
-/

open Filter Metric FigureEightDescendant
open scoped Topology

noncomputable section

namespace StatementNotions.StateIntegral

variable {q : ℂ}

/-- The products converge locally uniformly in the plane. -/
theorem multipliable_one_sub_mul (hq : ‖q‖ < 1) (n : ℕ) (R : ℝ) :
    MultipliableLocallyUniformlyOn (fun (j : ℕ) (x : ℂ) => 1 - q ^ (n + 1 + j) * x)
      (ball 0 R) := by
  simp only [sub_eq_add_neg]
  refine Summable.multipliableLocallyUniformlyOn_nat_one_add isOpen_ball
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right R)
    (Eventually.of_forall fun j x hx => ?_) fun _ => by fun_prop
  rw [norm_neg, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
    (mem_ball_zero_iff.1 hx).le (norm_nonneg x) (by positivity)

/-- The products are entire. -/
theorem differentiable_deformedTail (hq : ‖q‖ < 1) (n : ℕ) :
    Differentiable ℂ (deformedTail q n) := by
  have h : Differentiable ℂ fun x : ℂ => ∏' j : ℕ, (1 - q ^ (n + 1 + j) * x) := fun x =>
    ((multipliable_one_sub_mul hq n (‖x‖ + 1)).hasProdLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop)
      isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by simp))
  exact h.comp (f := fun ε : ℂ => Complex.exp (2 * ε)) (by fun_prop)

/-- A bound of the products that does not depend on `n`. -/
theorem norm_tprod_one_sub_mul_le (hq : ‖q‖ < 1) (n : ℕ) (x : ℂ) :
    ‖∏' j : ℕ, (1 - q ^ (n + 1 + j) * x)‖ ≤ Real.exp (‖x‖ / (1 - ‖q‖)) := by
  refine le_of_tendsto' ((multipliable_one_sub_mul hq n (‖x‖ + 1)).hasProdLocallyUniformlyOn.hasProd
    (by simp)).tendsto_prod_nat.norm fun N => ?_
  rw [norm_prod]
  refine (Finset.prod_le_prod (g := fun j => 1 + ‖q ^ (n + 1 + j) * x‖)
    (fun _ _ => norm_nonneg _) fun j _ => (norm_sub_le _ _).trans_eq (by simp)).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ fun _ => norm_nonneg _).trans (Real.exp_le_exp.mpr ?_)
  have h := summable_geometric_of_lt_one (norm_nonneg q) hq
  calc ∑ j ∈ Finset.range N, ‖q ^ (n + 1 + j) * x‖
      ≤ ∑ j ∈ Finset.range N, ‖q‖ ^ j * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
          (norm_nonneg x)
    _ ≤ ‖x‖ / (1 - ‖q‖) := by
        rw [← Finset.sum_mul, div_eq_inv_mul, ← tsum_geometric_of_lt_one (norm_nonneg q) hq]
        exact mul_le_mul_of_nonneg_right (h.sum_le_tsum _ fun _ _ => by positivity) (norm_nonneg x)

/-- The deformed summands are dominated on every disc. -/
theorem exists_bound_deformedTerm (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ ε ∈ ball (0 : ℂ) R, ‖deformedTerm q m n ε‖ ≤ u n := by
  have hr : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hr' : (‖q‖ : ℂ) ≠ 0 := by simpa using hq
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-(2 * R))) hq'
  set C := Real.exp (R * (2 * |(m : ℝ)|)) *
    (Real.exp (Real.exp (2 * R) / (1 - ‖q‖)) / ‖deformedTail q 0 0‖) ^ 2
  refine ⟨fun n => C * ‖term (‖q‖ : ℂ) (m - k) n‖,
    (summable_term hr' (by simpa using hq') (m - k)).mul_left C, fun n ε hε => ?_⟩
  have hR : ‖ε‖ ≤ R := (mem_ball_zero_iff.1 hε).le
  have h1 : ‖Complex.exp (ε * (2 * (m : ℂ) + 2 * n))‖ ≤
      Real.exp (R * (2 * |(m : ℝ)|)) * Real.exp (2 * R) ^ n := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    refine (mul_le_mul hR (norm_add_le _ _) (norm_nonneg _) ((norm_nonneg ε).trans hR)).trans_eq ?_
    simp
    ring
  have h2 : ‖deformedTail q n ε / deformedTail q 0 0‖ ^ 2 ≤
      (Real.exp (Real.exp (2 * R) / (1 - ‖q‖)) / ‖deformedTail q 0 0‖) ^ 2 := by
    rw [norm_div]
    gcongr
    refine (norm_tprod_one_sub_mul_le hq' n _).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 hq'.le)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    simpa using (Complex.re_le_norm ε).trans hR
  have h3 : ‖q‖ ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) * Real.exp (2 * R) ^ n ≤
      ‖term (‖q‖ : ℂ) (m - k) n‖ := by
    have hP : ‖∏ i ∈ Finset.range n, (1 - (‖q‖ : ℂ) ^ (i + 1))‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
      have h := pow_le_one₀ (n := i + 1) hr.le hq'.le
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 h)]
      linarith [pow_pos hr (i + 1)]
    have hP0 : 0 < ‖∏ i ∈ Finset.range n, (1 - (‖q‖ : ℂ) ^ (i + 1))‖ :=
      norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
        one_sub_pow_ne_zero (by simpa using hq') i)
    have hk' : Real.exp (2 * R) ^ n ≤ ‖q‖ ^ (-(k : ℤ) * n) := by
      rw [zpow_mul, zpow_natCast, zpow_neg, zpow_natCast]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
      rw [← inv_inv (Real.exp (2 * R)), ← Real.exp_neg]
      exact inv_anti₀ (pow_pos hr k) hk.le
    rw [term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow,
      Complex.norm_real, norm_norm, norm_pow, show ((n * (n + 1) / 2 : ℕ) : ℤ) + (m - k) * n =
        ((n * (n + 1) / 2 : ℕ) : ℤ) + m * n + -(k : ℤ) * n by ring,
      zpow_add₀ hr.ne' _ (-(k : ℤ) * n)]
    refine (mul_le_mul_of_nonneg_left hk' (by positivity)).trans ?_
    exact le_div_self (mul_nonneg (zpow_nonneg hr.le _) (zpow_nonneg hr.le _)) (pow_pos hP0 2)
      (pow_le_one₀ hP0.le hP)
  simp only [deformedTerm, C, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
  calc ‖q‖ ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) * ‖Complex.exp (ε * (2 * (m : ℂ) + 2 * n))‖ *
        ‖deformedTail q n ε / deformedTail q 0 0‖ ^ 2
      ≤ ‖q‖ ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) *
          (Real.exp (R * (2 * |(m : ℝ)|)) * Real.exp (2 * R) ^ n) *
          (Real.exp (Real.exp (2 * R) / (1 - ‖q‖)) / ‖deformedTail q 0 0‖) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
    _ = Real.exp (R * (2 * |(m : ℝ)|)) *
          (Real.exp (Real.exp (2 * R) / (1 - ‖q‖)) / ‖deformedTail q 0 0‖) ^ 2 *
          (‖q‖ ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) * Real.exp (2 * R) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The deformed series converges absolutely. -/
theorem summable_deformedTerm (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (ε : ℂ) :
    Summable fun n => deformedTerm q m n ε := by
  obtain ⟨u, hu, hle⟩ := exists_bound_deformedTerm hq hq' m (‖ε‖ + 1)
  exact Summable.of_norm_bounded hu fun n => hle n ε (by simp)

/-- The deformed series is an entire function. -/
theorem differentiable_deformedSeries (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    Differentiable ℂ (deformedSeries q m) := fun ε => by
  obtain ⟨u, hu, hle⟩ := exists_bound_deformedTerm hq hq' m (‖ε‖ + 1)
  refine (Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_ball
    hle).differentiableAt (isOpen_ball.mem_nhds (by simp))
  have := differentiable_deformedTail hq' n
  unfold deformedTerm
  fun_prop

end StatementNotions.StateIntegral

end
