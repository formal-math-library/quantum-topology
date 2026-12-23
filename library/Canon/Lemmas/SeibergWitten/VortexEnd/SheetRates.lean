/-
The possible rates at the ends of curves whose sheets wind as often as possible.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The rates of sheets that wind as often as possible

The coefficients of the polynomials of the zeros near an elliptic orbit turn with the fibres, so
only some rates are possible for them. If the sheets of an end wind as often as possible these rates
are compared with those of the products of the sheets.

## Main results

* `SeibergWitten.VortexEnd.exists_le_prod_norm`: products of sheets decay at most at the possible
  rates.
* `SeibergWitten.VortexEnd.le_or_le_of_floor_eq`: at multiple cylinders no rate is possible between
  those of the products of the sheets at the two ends.
-/

open Complex Filter Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ : ℝ}

/-- The possible rates. -/
private theorem exists_mul_eq {μ : ℝ} {k : ℕ} (h : exp (μ * τ * I) = exp (k * φ * I)) :
    ∃ n : ℤ, μ * τ = k * φ - 2 * Real.pi * n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ofReal_injective (mul_right_cancel₀ I_ne_zero ?_)⟩
  push_cast
  linear_combination hn

/-- **Sheets that wind as often as possible** decay at most at the rates which are possible for one
more sheet. -/
theorem exists_le_prod_norm {m l : ℕ} {a : Fin m → ℂ → ℂ} (hτ : 0 < τ) (σ : Fin l ↪ Fin m)
    {δ : ℕ → ℝ} (hrate : ∀ i : Fin l, i + 1 < l → ∃ c ≠ 0, Tendsto
      (fun b => exp (((φ - 2 * Real.pi * δ i) / τ : ℝ) * b) * a (σ i) b) (comap re atTop) (𝓝 c))
    (hφ : ∀ i < l, 2 * Real.pi * δ i ≤ φ)
    (hfl : ∀ k ≤ l, (⌊k * (φ / (2 * Real.pi))⌋ : ℝ) ≤ ∑ i ∈ Finset.range k, δ i) :
    ∃ S' : ℝ, ∀ k < l, ∀ μ : ℝ, 0 < μ → exp (μ * τ * I) = exp ((k + 1) * φ * I) →
      ∃ J : Finset (Fin m), J.card = k ∧ ∃ c > 0, ∀ b : ℂ, S' < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a i b‖ := by
  choose! c hc0 hc using hrate
  set r : ℕ → ℝ := fun i => (φ - 2 * Real.pi * δ i) / τ with hr
  have h1 : ∀ᶠ b in comap re atTop, ∀ i : Fin l, i + 1 < l →
      ‖c i‖ / 2 < ‖exp (r i * b) * a (σ i) b‖ := eventually_all.2 fun i => by
    by_cases hi : i + 1 < l
    · filter_upwards [(hc i hi).norm.eventually_const_lt
        (half_lt_self (norm_pos_iff.2 (hc0 i hi)))] with b hb _ using hb
    · exact Eventually.of_forall fun b h => absurd h hi
  obtain ⟨s, -, hs⟩ := (atTop_basis.comap re).eventually_iff.1 h1
  refine ⟨max s 0, fun k hk μ hμ h => ⟨Finset.univ.map ((Fin.castLEEmb hk.le).trans σ), by simp,
    ∏ i : Fin k, ‖c (Fin.castLE hk.le i)‖ / 2, ?_, fun b hb => ?_⟩⟩
  · exact Finset.prod_pos fun i _ => half_pos (norm_pos_iff.2 (hc0 _ (by simp; omega)))
  obtain ⟨hbs, hb0⟩ := max_lt_iff.1 hb
  -- the sum of the rates
  have h2 : ∑ i : Fin k, r i ≤ μ := by
    have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
    obtain ⟨n, hn⟩ := exists_mul_eq (k := k + 1) (by push_cast; exact h)
    have h3 : n ≤ ⌊((k + 1 : ℕ) : ℝ) * (φ / (2 * Real.pi))⌋ := by
      rw [Int.le_floor, ← mul_div_assoc, le_div_iff₀ hπ]
      linarith [mul_pos hμ hτ]
    have h4 := (Int.cast_le.2 h3).trans (hfl (k + 1) hk)
    rw [Finset.sum_range_succ, Finset.sum_range] at h4
    simp only [hr, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ hτ, hn]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h4 hπ.le, hφ k hk]
  rw [Finset.prod_map]
  calc _ ≤ ∏ i : Fin k, ‖c (Fin.castLE hk.le i)‖ / 2 * Real.exp (-(r i * b.re)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_right h2 hb0.le))) (by positivity)
    _ ≤ _ := Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by
        have h3 := hs hbs.le (Fin.castLE hk.le i) (by simp; omega)
        rw [norm_mul, norm_exp, re_ofReal_mul, Fin.val_castLE] at h3
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ‖a _ b‖]
        exact h3.le

/-- **No modes at multiple cylinders**: no rate is possible between those of the products of the
sheets at the two ends. -/
theorem le_or_le_of_floor_eq (hτ : 0 < τ) (hφ : ∀ k : ℕ, 0 < k → exp (k * φ * I) ≠ 1)
    {k q q' : ℕ} {W W' : ℤ} (h : ∀ j : ℕ, 0 < j → j ≤ k →
      ⌊((q + j : ℕ) : ℝ) * (φ / (2 * Real.pi))⌋ = W + ⌊(j : ℝ) * (φ / (2 * Real.pi))⌋ ∧
        ⌈((q' + j : ℕ) : ℝ) * (φ / (2 * Real.pi))⌉ + W' = ⌈(j : ℝ) * (φ / (2 * Real.pi))⌉) (j : ℕ)
    (μ : ℝ) (hj : 0 < j) (hjk : j ≤ k) (hμ : exp (μ * τ * I) = exp (j * φ * I)) :
    μ ≤ -((q * φ - 2 * Real.pi * W) / τ) ∨ (-(q' * φ) - 2 * Real.pi * W') / τ ≤ μ := by
  by_contra! h0
  obtain ⟨h1, h2⟩ := h0
  obtain ⟨n, hn⟩ := exists_mul_eq hμ
  obtain ⟨h3, h4⟩ := h j hj hjk
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [← neg_div, div_lt_iff₀ hτ, hn] at h1
  rw [lt_div_iff₀ hτ, hn] at h2
  have h5 : n ≤ ⌊(j : ℝ) * (φ / (2 * Real.pi))⌋ := by
    have h6 : W + n ≤ ⌊((q + j : ℕ) : ℝ) * (φ / (2 * Real.pi))⌋ := by
      rw [Int.le_floor, ← mul_div_assoc, le_div_iff₀ hπ]
      push_cast
      linarith
    linarith
  have h6 : ⌈(j : ℝ) * (φ / (2 * Real.pi))⌉ ≤ n := by
    have h7 : ⌈((q' + j : ℕ) : ℝ) * (φ / (2 * Real.pi))⌉ ≤ n - W' := by
      rw [Int.ceil_le, ← mul_div_assoc, div_le_iff₀ hπ]
      push_cast
      linarith
    linarith
  have h7 : (j : ℝ) * (φ / (2 * Real.pi)) = n :=
    le_antisymm (Int.ceil_le.1 h6) (Int.le_floor.1 h5)
  rw [← mul_div_assoc, div_eq_iff hπ.ne'] at h7
  refine hφ j hj (exp_eq_one_iff.2 ⟨n, ?_⟩)
  have h8 := congrArg ((↑) : ℝ → ℂ) h7
  push_cast at h8
  rw [h8]
  ring

end SeibergWitten.VortexEnd
