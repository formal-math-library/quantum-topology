import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The three-term recursion along a tail of a principal graph

The traces of the projections along a tail of a principal graph satisfy
`t (i + 2) = t (i + 1) - τ * t i`. If `r₁ < r₂` are the positive roots of `x² - x + τ` and
`r₁ * t 0 < t 1`, the sequence stays positive and its quotients come to exceed every number
below `r₂`.

## Main results

* `SmallIndexSubfactors.pos_of_recursion`: the terms are positive.
* `SmallIndexSubfactors.eventually_mul_lt_of_recursion`: eventually `c * t i < t (i + 1)` for
  every `c < r₂`.
* `SmallIndexSubfactors.exists_roots`: the roots for `τ = d⁻²` with `2 < d`.
-/

open Filter Topology

namespace SmallIndexSubfactors

/-- The parameter `τ = d⁻²` with `2 < d` has two roots `r₁ < r₂` of `x² - x + τ`, both positive,
the larger one being `(1 + √(1 - 4 τ)) / 2`. -/
theorem exists_roots {d : ℝ} (hd : 2 < d) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₁ + r₂ = 1 ∧ r₁ * r₂ = d⁻¹ ^ 2 ∧
      r₂ = (1 + √(1 - 4 * d⁻¹ ^ 2)) / 2 := by
  have h0 : 0 < d⁻¹ := by positivity
  have h1 : d⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hd
  have h2 : 0 < 1 - 4 * d⁻¹ ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 h2
  have hq := Real.sq_sqrt h2.le
  refine ⟨(1 - √(1 - 4 * d⁻¹ ^ 2)) / 2, _, ?_, by linarith, by ring, ?_, rfl⟩
  · nlinarith
  · nlinarith

variable {r₁ r₂ τ : ℝ} {t : ℕ → ℝ}

/-- The difference `t (i + 1) - r₁ * t i` is a geometric sequence of ratio `r₂`. -/
theorem sub_mul_eq_of_recursion (hsum : r₁ + r₂ = 1) (hprod : r₁ * r₂ = τ)
    (ht : ∀ i, t (i + 2) = t (i + 1) - τ * t i) (i : ℕ) :
    t (i + 1) - r₁ * t i = r₂ ^ i * (t 1 - r₁ * t 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show t (i + 1 + 1) = t (i + 1) - τ * t i from ht i, ← hprod]
    linear_combination r₂ * ih - t (i + 1) * hsum

/-- If `r₁ * t 0 < t 1` and `0 < t 0`, every term of the recursion is positive. -/
theorem pos_of_recursion (h1 : 0 < r₁) (h12 : r₁ < r₂) (hsum : r₁ + r₂ = 1)
    (hprod : r₁ * r₂ = τ) (ht : ∀ i, t (i + 2) = t (i + 1) - τ * t i) (h0 : 0 < t 0)
    (hstart : r₁ * t 0 < t 1) (i : ℕ) : 0 < t i := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have h := sub_mul_eq_of_recursion hsum hprod ht i
    nlinarith [pow_pos (h1.trans h12) i, sub_pos.2 hstart, mul_pos h1 ih]

/-- If `r₁ * t 0 < t 1`, the quotients of the recursion come to exceed every `c < r₂`. -/
theorem eventually_mul_lt_of_recursion (h1 : 0 < r₁) (h12 : r₁ < r₂) (hsum : r₁ + r₂ = 1)
    (hprod : r₁ * r₂ = τ) (ht : ∀ i, t (i + 2) = t (i + 1) - τ * t i)
    (hstart : r₁ * t 0 < t 1) {c : ℝ} (hc : c < r₂) :
    ∀ᶠ i in atTop, c * t i < t (i + 1) := by
  have hr2 : 0 < r₂ := h1.trans h12
  set D := t 1 - r₁ * t 0 with hD
  set E := t 1 - r₂ * t 0 with hE
  have hA : 0 < D / (r₂ - r₁) := div_pos (sub_pos.2 hstart) (sub_pos.2 h12)
  have hlim : Tendsto (fun i : ℕ => (r₂ - c) * (D / (r₂ - r₁)) -
      (r₁ - c) * (E / (r₂ - r₁)) * (r₁ / r₂) ^ i) atTop (𝓝 ((r₂ - c) * (D / (r₂ - r₁)))) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h1.le hr2.le)
      ((div_lt_one hr2).2 h12)
    simpa using tendsto_const_nhds.sub (h.const_mul ((r₁ - c) * (E / (r₂ - r₁))))
  filter_upwards [hlim.eventually (eventually_gt_nhds (mul_pos (sub_pos.2 hc) hA))] with i hi
  have ha := sub_mul_eq_of_recursion hsum hprod ht i
  have hb := sub_mul_eq_of_recursion (r₁ := r₂) (r₂ := r₁) (by linarith) (by linarith) ht i
  have hp : 0 < r₂ ^ i := pow_pos hr2 i
  have hne : r₂ - r₁ ≠ 0 := (sub_pos.2 h12).ne'
  have key : t (i + 1) - c * t i = r₂ ^ i * ((r₂ - c) * (D / (r₂ - r₁)) -
      (r₁ - c) * (E / (r₂ - r₁)) * (r₁ / r₂) ^ i) := by
    rw [div_pow, ← hD] at *
    rw [← hE] at hb
    field_simp
    linear_combination (r₂ - c) * ha - (r₁ - c) * hb
  nlinarith [mul_pos hp hi]

end SmallIndexSubfactors
