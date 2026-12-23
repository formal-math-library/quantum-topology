/-
Powers of a squared norm in a Bochner inequality, cut off at a height.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Renormalisation

/-!
# Powers of a squared norm

For a weight `φ` which increases at most like a power, a Bochner inequality for a squared norm `u`
gives one for a primitive of `φ` at `u`.  The weights `(u / (1 + u / l)) ^ k` are bounded for each
`l` and increase to `u ^ k`: they test a section for higher integrability without assuming it.

## Main definitions

* `FarTopology.InstantonClosed.powerWeight`, `FarTopology.InstantonClosed.powerPrimitive`: the
  weights and their primitives.

## Main results

* `FarTopology.InstantonClosed.weight_mul_le`: the inequality for an increasing weight.
* `FarTopology.InstantonClosed.mul_deriv_powerWeight_le`: the weights increase like a power.
* `FarTopology.InstantonClosed.sum_sq_weight_mul_le`: the differential of `√(1 + u φ)`.
-/

open Real Finset

noncomputable section

namespace FarTopology.InstantonClosed

/-- The weight `(u / (1 + u / l)) ^ k`. -/
def powerWeight (l : ℝ) (k : ℕ) (u : ℝ) : ℝ := (u / (1 + u / l)) ^ k

/-- The primitive of the weight which vanishes at zero. -/
def powerPrimitive (l : ℝ) (k : ℕ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, powerWeight l k s

variable {l u : ℝ} {k : ℕ}

theorem powerWeight_nonneg (hl : 0 < l) (hu : 0 ≤ u) : 0 ≤ powerWeight l k u :=
  pow_nonneg (div_nonneg hu (by positivity)) k

theorem powerWeight_le_pow (hl : 0 < l) (hu : 0 ≤ u) : powerWeight l k u ≤ u ^ k :=
  pow_le_pow_left₀ (div_nonneg hu (by positivity))
    (div_le_self hu (le_add_of_nonneg_right (by positivity))) k

/-- For each height the weight is bounded. -/
theorem powerWeight_le (hl : 0 < l) (hu : 0 ≤ u) : powerWeight l k u ≤ l ^ k := by
  refine pow_le_pow_left₀ (div_nonneg hu (by positivity)) ?_ k
  rw [div_le_iff₀ (by positivity), mul_add, mul_one, mul_div_cancel₀ u hl.ne']
  linarith

/-- The derivative of the weight. -/
theorem hasDerivAt_powerWeight (hl : 0 < l) (hu : 0 ≤ u) :
    HasDerivAt (powerWeight l k)
      (k * (u / (1 + u / l)) ^ (k - 1) * (1 / (1 + u / l) ^ 2)) u := by
  have h1 : HasDerivAt (fun v => 1 + v / l) (1 / l) u := ((hasDerivAt_id u).div_const _).const_add 1
  have h0 : 0 < 1 + u / l := by positivity
  have h2 : HasDerivAt (fun v => v / (1 + v / l)) (1 / (1 + u / l) ^ 2) u := by
    refine ((hasDerivAt_id u).fun_div h1 h0.ne').congr_deriv ?_
    simp only [id]
    field_simp
    ring
  exact h2.fun_pow k

/-- The weight increases at most like the power. -/
theorem mul_deriv_powerWeight_le (hl : 0 < l) (hu : 0 ≤ u) :
    u * (k * (u / (1 + u / l)) ^ (k - 1) * (1 / (1 + u / l) ^ 2)) ≤ k * powerWeight l k u := by
  rcases k with _ | k
  · simp
  have h0 : 0 < 1 + u / l := by positivity
  rw [powerWeight, Nat.add_sub_cancel, pow_succ]
  have h1 : u / (1 + u / l) ^ 2 ≤ u / (1 + u / l) := by
    gcongr
    exact le_self_pow₀ (le_add_of_nonneg_right (by positivity)) two_ne_zero
  calc u * (((k + 1 : ℕ) : ℝ) * (u / (1 + u / l)) ^ k * (1 / (1 + u / l) ^ 2))
      = ((k + 1 : ℕ) : ℝ) * ((u / (1 + u / l)) ^ k * (u / (1 + u / l) ^ 2)) := by ring
    _ ≤ ((k + 1 : ℕ) : ℝ) * ((u / (1 + u / l)) ^ k * (u / (1 + u / l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
          (pow_nonneg (div_nonneg hu h0.le) k)) (Nat.cast_nonneg _)

/-- The primitive has the weight as derivative. -/
theorem hasDerivAt_powerPrimitive (hl : 0 < l) (hu : 0 ≤ u) :
    HasDerivAt (powerPrimitive l k) (powerWeight l k u) u := by
  have hc : ContinuousOn (powerWeight l k) (Set.Ioi (-l)) := by
    refine (continuousOn_id.div (continuousOn_const.add (continuousOn_id.div_const l)) ?_).pow k
    intro v hv
    have : 0 < 1 + v / l := by
      rw [show (1 : ℝ) + v / l = (l + v) / l by field_simp]
      exact div_pos (by linarith [Set.mem_Ioi.1 hv]) hl
    exact this.ne'
  have hsub : Set.uIcc 0 u ⊆ Set.Ioi (-l) := fun v hv => by
    rw [Set.uIcc_of_le hu] at hv
    exact Set.mem_Ioi.2 (by linarith [hv.1])
  have hu' : u ∈ Set.Ioi (-l) := Set.mem_Ioi.2 (by linarith)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono hsub).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi u hu')
    (hc.continuousAt (isOpen_Ioi.mem_nhds hu'))

/-- The primitive is at most `u` times the weight. -/
theorem powerPrimitive_le (hl : 0 < l) (hu : 0 ≤ u) :
    powerPrimitive l k u ≤ u * powerWeight l k u := by
  have hc : ContinuousOn (powerWeight l k) (Set.Icc 0 u) := fun v hv =>
    (hasDerivAt_powerWeight hl hv.1).continuousAt.continuousWithinAt
  refine (intervalIntegral.integral_mono_on hu (hc.intervalIntegrable_of_Icc hu)
    (intervalIntegrable_const (c := powerWeight l k u)) fun v hv => ?_).trans_eq (by simp)
  refine pow_le_pow_left₀ (div_nonneg hv.1 (by have := hv.1; positivity)) ?_ k
  rw [div_le_div_iff₀ (by have := hv.1; positivity) (by positivity)]
  linarith [hv.2, show v * (u / l) = u * (v / l) by ring]

variable {ι : Type*} [Fintype ι]

/-- **The Bochner inequality for an increasing weight.**  With `φ` the weight, `ψ` its derivative
and `u ψ ≤ κ φ`, half the weighted `N` is at most half the Laplacian of the primitive less the
divergence of the weighted vector field, up to weighted lower terms. -/
theorem weight_mul_le {g q : ι → ℝ} {N W L dq C K φ ψ κ : ℝ} (hu : 0 ≤ u) (hN : 0 ≤ N)
    (hW : 0 ≤ W) (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) (hκ : u * ψ ≤ κ * φ) (hκ0 : 0 ≤ κ)
    (hq : ∑ i, q i ^ 2 ≤ K ^ 2 * (u * W))
    (hL : 24 / 25 * N + dq - C * ((1 + √u) * u + W) ≤ L) :
    φ * N / 2 ≤ φ * L + ψ / 2 * (∑ i, g i ^ 2) - (φ * dq + ψ * ∑ i, g i * q i) +
      φ * ((C + κ * K ^ 2) * ((1 + √u) * u + W)) := by
  set E := (1 + √u) * u + W
  have hE : W ≤ E := le_add_of_nonneg_left (by positivity)
  have h1 : ψ * ∑ i, g i * q i ≤ ψ / 2 * (∑ i, g i ^ 2) + φ * (κ * K ^ 2 * E) := by
    have h2 : ∑ i, g i * q i ≤ (∑ i, g i ^ 2 + ∑ i, q i ^ 2) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (g i - q i)]
    have h3 : ψ * ∑ i, q i ^ 2 ≤ φ * (κ * K ^ 2 * E) :=
      calc ψ * ∑ i, q i ^ 2 ≤ ψ * (K ^ 2 * (u * W)) := mul_le_mul_of_nonneg_left hq hψ
        _ = u * ψ * (K ^ 2 * W) := by ring
        _ ≤ κ * φ * (K ^ 2 * E) :=
          mul_le_mul hκ (mul_le_mul_of_nonneg_left hE (sq_nonneg K)) (by positivity)
            (by positivity)
        _ = φ * (κ * K ^ 2 * E) := by ring
    have h4 : 0 ≤ φ * (κ * K ^ 2 * E) := le_trans (mul_nonneg hψ (sum_nonneg fun i _ =>
      sq_nonneg (q i))) h3
    linarith [mul_le_mul_of_nonneg_left h2 hψ]
  linarith [mul_le_mul_of_nonneg_left hL hφ, mul_nonneg hφ hN]

/-- The squared differential of `√(1 + u φ)` is at most a multiple of the weighted `N`. -/
theorem sum_sq_weight_mul_le {g : ι → ℝ} {N φ ψ κ : ℝ} (hu : 0 ≤ u) (hN : 0 ≤ N) (hφ : 0 ≤ φ)
    (hψ : 0 ≤ ψ) (hκ : u * ψ ≤ κ * φ) (hg : ∑ i, g i ^ 2 ≤ 4 * (u * N)) :
    ∑ i, ((φ + u * ψ) * g i / (2 * √(1 + u * φ))) ^ 2 ≤ (1 + κ) ^ 2 * (φ * N) := by
  have h1 : 0 < 1 + u * φ := by positivity
  simp only [div_pow, mul_pow, sq_sqrt h1.le]
  rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by positivity)]
  calc (φ + u * ψ) ^ 2 * ∑ i, g i ^ 2
      ≤ ((1 + κ) * φ) ^ 2 * (4 * (u * N)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hg
          (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
    _ = (1 + κ) ^ 2 * (φ * N) * (4 * (u * φ)) := by ring
    _ ≤ (1 + κ) ^ 2 * (φ * N) * (2 ^ 2 * (1 + u * φ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hu hφ]) (by positivity)

end FarTopology.InstantonClosed
