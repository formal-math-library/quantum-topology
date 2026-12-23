import Mathlib

/-!
# Roth's lemma: the real arithmetic of the induction

The elementary estimate on the sums that the induction on the number of variables in Roth's lemma
meets.

## Main result

* `Roth.sum_max_sub_ge`: `k · min (θ / 2) (θ² / 4) ≤ ∑_{j < k} max (θ - j / r) 0` for
  `1 ≤ k ≤ r + 1`.
-/

namespace Roth

/-- The sum `∑_{j < k} max (θ - j / r) 0` is at least `k θ - k (k - 1) / (2 r)`. -/
theorem sum_max_sub_ge_aux (θ : ℝ) (k r : ℕ) :
    k * θ - k * (k - 1) / (2 * r) ≤ ∑ j ∈ Finset.range k, max (θ - j / r) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : θ - k / r ≤ max (θ - k / r) 0 := le_max_left _ _
    have h2 : ((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * r) =
        (k * θ - k * (k - 1) / (2 * r)) + (θ - k / r) := by
      push_cast
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        simp
        ring
      · have : (r : ℝ) ≠ 0 := by positivity
        field_simp
        ring
    rw [h2]
    linarith

/-- For `1 ≤ k ≤ r + 1` and `θ ≥ 0`:
`k · min (θ / 2) (θ² / 4) ≤ ∑_{j < k} max (θ - j / r) 0`. -/
theorem sum_max_sub_ge {θ : ℝ} (hθ : 0 ≤ θ) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r + 1) (hr : 0 < r) :
    k * min (θ / 2) (θ ^ 2 / 4) ≤ ∑ j ∈ Finset.range k, max (θ - j / r) 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr' : (k : ℝ) ≤ r + 1 := by exact_mod_cast hkr
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have haux := sum_max_sub_ge_aux θ k r
  -- `(k - 1) / r ≤ 1`
  have hk1 : ((k : ℝ) - 1) / r ≤ 1 := by
    rw [div_le_one hr']
    linarith
  have e : (k : ℝ) * (k - 1) / (2 * r) = k * (((k : ℝ) - 1) / r) / 2 := by
    field_simp
  rcases le_or_gt 1 θ with h1 | h1
  · -- `θ ≥ 1`: every term is at least `θ - 1 / 2 ≥ θ / 2`
    have hm : min (θ / 2) (θ ^ 2 / 4) ≤ θ / 2 := min_le_left _ _
    have h2 : (k : ℝ) * (((k : ℝ) - 1) / r) ≤ k * 1 := mul_le_mul_of_nonneg_left hk1 hk0
    have h3 : (k : ℝ) * min (θ / 2) (θ ^ 2 / 4) ≤ k * (θ / 2) := mul_le_mul_of_nonneg_left hm hk0
    rw [e] at haux
    nlinarith
  · -- `θ < 1`: the minimum is at most `θ² / 4`
    have hm : min (θ / 2) (θ ^ 2 / 4) ≤ θ ^ 2 / 4 := min_le_right _ _
    have h3 : (k : ℝ) * min (θ / 2) (θ ^ 2 / 4) ≤ k * (θ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hm hk0
    rcases le_or_gt (((k : ℝ) - 1) / r) θ with h4 | h4
    · -- all the terms are at least `θ / 2`
      have h5 : (k : ℝ) * (((k : ℝ) - 1) / r) ≤ k * θ := mul_le_mul_of_nonneg_left h4 hk0
      have h6 : (k : ℝ) * (θ ^ 2 / 4) ≤ k * (θ / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hk0
      rw [e] at haux
      linarith
    · -- the first `⌊r θ⌋ + 1` terms already suffice
      set N : ℕ := ⌊(r : ℝ) * θ⌋₊ + 1 with hN
      have hrθ : (0 : ℝ) ≤ r * θ := by positivity
      have hN1 : ((N : ℝ) - 1) ≤ r * θ := by
        rw [hN]
        push_cast
        have := Nat.floor_le hrθ
        linarith
      have hN2 : (r : ℝ) * θ < N := by
        rw [hN]
        push_cast
        exact Nat.lt_floor_add_one _
      have hNk : N ≤ k := by
        have h6 : (r : ℝ) * θ < k - 1 := by
          rw [lt_div_iff₀ hr'] at h4
          linarith
        have h7 : (⌊(r : ℝ) * θ⌋₊ : ℝ) < k - 1 := lt_of_le_of_lt (Nat.floor_le hrθ) h6
        have h8 : ((⌊(r : ℝ) * θ⌋₊ + 1 : ℕ) : ℝ) < k := by
          push_cast
          linarith
        have h9 : ⌊(r : ℝ) * θ⌋₊ + 1 < k := by exact_mod_cast h8
        omega
      have hmono : ∑ j ∈ Finset.range N, max (θ - j / r) 0 ≤
          ∑ j ∈ Finset.range k, max (θ - j / r) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNk)
          (fun _ _ _ => le_max_right _ _)
      have hauxN := sum_max_sub_ge_aux θ N r
      have eN : (N : ℝ) * (N - 1) / (2 * r) = N * (((N : ℝ) - 1) / r) / 2 := by
        field_simp
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hN3 : ((N : ℝ) - 1) / r ≤ θ := by
        rw [div_le_iff₀ hr']
        linarith
      have hN4 : (N : ℝ) * (((N : ℝ) - 1) / r) ≤ N * θ := mul_le_mul_of_nonneg_left hN3 hN0
      rw [eN] at hauxN
      -- the sum is at least `N θ / 2 > r θ² / 2 ≥ k θ² / 4`
      have h10 : (r : ℝ) * θ * θ ≤ N * θ := mul_le_mul_of_nonneg_right hN2.le hθ
      have h11 : (k : ℝ) * θ ^ 2 ≤ 2 * r * θ ^ 2 := by
        have : (k : ℝ) ≤ 2 * r := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr
          linarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg θ)
      nlinarith

end Roth
