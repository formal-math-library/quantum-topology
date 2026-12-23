/-
The infinite product `(z; t)_∞` as an entire function of `z`.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The infinite product `(z; t)_∞`

For `|t| < 1` the product of the factors `1 - z tⁿ` converges for every `z`, to an entire function
with zeros at the `t⁻ⁿ` alone.

## Main results

* `HolomorphicBlocks.qProd_eq_prod_mul`: finitely many factors split off.
* `HolomorphicBlocks.differentiable_qProd`: the product is entire.
* `HolomorphicBlocks.qProd_eq_zero_iff`: its zeros.
* `HolomorphicBlocks.norm_qProd_le`, `HolomorphicBlocks.exists_le_norm_qProd`: bounds.
-/

noncomputable section

open Complex Filter Metric

open scoped Topology

namespace HolomorphicBlocks

/-- The product `(z; t)_∞` of the factors `1 - z tⁿ`. -/
def qProd (t z : ℂ) : ℂ := ∏' n : ℕ, (1 - z * t ^ n)

variable {t : ℂ}

/-- The factors differ from `1` by a summable sequence. -/
theorem summable_factor (ht : ‖t‖ < 1) (z : ℂ) : Summable fun n : ℕ => ‖-(z * t ^ n)‖ := by
  simpa using (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left ‖z‖

/-- The product converges. -/
theorem multipliable_factor (ht : ‖t‖ < 1) (z : ℂ) : Multipliable fun n : ℕ => 1 - z * t ^ n := by
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable (summable_factor ht z)

/-- The first `n` factors split off. -/
theorem qProd_eq_prod_mul (ht : ‖t‖ < 1) (z : ℂ) (n : ℕ) :
    qProd t z = (∏ i ∈ Finset.range n, (1 - z * t ^ i)) * qProd t (z * t ^ n) := by
  have h := Multipliable.prod_mul_tprod_nat_mul' (f := fun i : ℕ => 1 - z * t ^ i) (k := n)
    ((multipliable_factor ht (z * t ^ n)).congr fun i => by ring_nf)
  rw [qProd, ← h, qProd]
  congr 1
  exact tprod_congr fun i => by ring

/-- The first factor splits off. -/
theorem qProd_eq_mul (ht : ‖t‖ < 1) (z : ℂ) : qProd t z = (1 - z) * qProd t (z * t) := by
  simpa using qProd_eq_prod_mul ht z 1

/-- The product has a zero only where a factor has one. -/
theorem qProd_ne_zero (ht : ‖t‖ < 1) {z : ℂ} (hz : ∀ n : ℕ, z * t ^ n ≠ 1) : qProd t z ≠ 0 := by
  simp only [qProd, sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (fun n => ?_) (summable_factor ht z)
  rw [← sub_eq_add_neg, sub_ne_zero]
  exact (hz n).symm

/-- The zeros of the product are those of its factors. -/
theorem qProd_eq_zero_iff (ht : ‖t‖ < 1) {z : ℂ} : qProd t z = 0 ↔ ∃ n : ℕ, z * t ^ n = 1 := by
  refine ⟨fun h => by_contra fun h' => qProd_ne_zero ht (not_exists.1 h') h, ?_⟩
  rintro ⟨n, hn⟩
  rw [qProd_eq_prod_mul ht z (n + 1), Finset.prod_range_succ, hn, sub_self, mul_zero, zero_mul]

/-- In the unit disc the product does not vanish. -/
theorem qProd_ne_zero_of_norm_lt (ht : ‖t‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) : qProd t z ≠ 0 := by
  refine qProd_ne_zero ht fun n h => ?_
  have h1 := congrArg (‖·‖) h
  simp only [norm_mul, norm_pow, norm_one] at h1
  exact absurd h1 ((mul_le_of_le_one_right (norm_nonneg z)
    (pow_le_one₀ (norm_nonneg t) ht.le)).trans_lt hz).ne

/-- The product is an entire function. -/
theorem differentiable_qProd (ht : ‖t‖ < 1) : Differentiable ℂ (qProd t) := fun z => by
  have h : MultipliableLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) => 1 - w * t ^ n)
      (ball 0 (‖z‖ + 1)) := by
    simp only [sub_eq_add_neg]
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add isOpen_ball
      ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left (‖z‖ + 1))
      (Eventually.of_forall fun n w hw => ?_) fun _ => by fun_prop
    rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hw).le (by positivity)
  exact (h.hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop)
    isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by simp))

/-- The product is bounded on every disc. -/
theorem norm_qProd_le (ht : ‖t‖ < 1) (z : ℂ) : ‖qProd t z‖ ≤ Real.exp (‖z‖ / (1 - ‖t‖)) := by
  refine le_of_tendsto' (multipliable_factor ht z).hasProd.tendsto_prod_nat.norm fun N => ?_
  have hs := summable_geometric_of_lt_one (norm_nonneg t) ht
  calc ‖∏ i ∈ Finset.range N, (1 - z * t ^ i)‖
      ≤ ∏ i ∈ Finset.range N, (1 + ‖z‖ * ‖t‖ ^ i) := by
        rw [norm_prod]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
        exact (norm_sub_le _ _).trans_eq (by simp)
    _ ≤ ∏ i ∈ Finset.range N, Real.exp (‖z‖ * ‖t‖ ^ i) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          linarith [Real.add_one_le_exp (‖z‖ * ‖t‖ ^ i)]
    _ = Real.exp (∑ i ∈ Finset.range N, ‖z‖ * ‖t‖ ^ i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (‖z‖ / (1 - ‖t‖)) := by
        rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one (norm_nonneg t) ht]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum _ fun _ _ => by positivity) (norm_nonneg z))

/-- On a closed disc within the unit disc the product is bounded away from zero. -/
theorem exists_le_norm_qProd (ht : ‖t‖ < 1) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ c > 0, ∀ z : ℂ, ‖z‖ ≤ ρ → c ≤ ‖qProd t z‖ := by
  rcases (closedBall (0 : ℂ) ρ).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z hz => (Set.eq_empty_iff_forall_notMem.1 h z (by simpa using hz)).elim⟩
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMinOn h
    (differentiable_qProd ht).continuous.norm.continuousOn
  refine ⟨‖qProd t w‖, norm_pos_iff.2 (qProd_ne_zero_of_norm_lt ht
    ((mem_closedBall_zero_iff.1 hw).trans_lt hρ)), fun z hz => hmin (by simpa using hz)⟩

end HolomorphicBlocks

end
