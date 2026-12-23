/-
Powers of an element of a free cocompact group move every point linearly far.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.CyclicQuasiconvex

/-!
# Linear growth of powers

An element of a free, proper and cobounded group of isometries of hyperbolic space whose square
is not `1` has a square that translates along a line, so its powers move every point linearly
far.

## Main results

* `LowDimensionalTopology.Lerf.exists_forall_mul_le_dist_pow`: one rate for all elements.
* `LowDimensionalTopology.Lerf.exists_pos_mul_le_dist_pow`: the rate of one element.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace

namespace LowDimensionalTopology.Lerf

/-- **Linear growth of powers, uniformly.** -/
theorem exists_forall_mul_le_dist_pow {G : Type*} [Group G]
    (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace} {D : ℝ}
    (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D) (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ g : G, g ^ 2 ≠ 1 → ∀ (m : ℕ) (q : UpperHalfSpace), ε * m ≤ dist q (φ (g ^ m) q) := by
  obtain ⟨ε, hε, hmove⟩ := exists_pos_le_dist_apply φ hD hfin hfree
  refine ⟨ε / 2, half_pos hε, fun g hg m q => ?_⟩
  obtain ⟨l, τ, hτ, hl, hshift⟩ := exists_translation_line φ hD hfin hfree hg
  have hετ : ε ≤ τ := by
    have h := hmove _ hg (l 0)
    rw [← zpow_one (g ^ 2), hshift, hl, Int.cast_one, one_mul, zero_add, zero_sub, abs_neg,
      abs_of_pos hτ] at h
    exact h
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : ε / 2 ≤ τ / 2) m.cast_nonneg) ?_
  set d := dist q (φ (g ^ m) q) with hd
  have hk : ∀ k : ℕ, dist q (φ ((g ^ m) ^ k) q) ≤ k * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := dist_triangle q (φ ((g ^ m) ^ k) q) (φ ((g ^ m) ^ (k + 1)) q)
      have h2 : dist (φ ((g ^ m) ^ k) q) (φ ((g ^ m) ^ (k + 1)) q) = d := by
        rw [pow_succ, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      push_cast
      linarith
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist (l 0) q / (m * τ - 2 * d))
  have hpos : 0 < m * τ - 2 * d := by linarith [not_le.1 h]
  rw [div_lt_iff₀ hpos] at hn
  set f := φ ((g ^ m) ^ (2 * n)) with hf
  have hl0 : dist (l 0) (f (l 0)) = ((m * n : ℕ) : ℝ) * τ := by
    have hpow : (g ^ m) ^ (2 * n) = (g ^ 2) ^ ((m * n : ℕ) : ℤ) := by
      rw [zpow_natCast, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hf, hpow, hshift, hl, zero_add, zero_sub, abs_neg, Int.cast_natCast,
      abs_of_nonneg (by positivity)]
  have h4 := dist_triangle4 (l 0) q (f q) (f (l 0))
  rw [hl0, f.dist_eq, dist_comm q (l 0)] at h4
  have h5 := hk (2 * n)
  rw [← hf] at h5
  push_cast at h4 h5
  linarith

/-- **Linear growth of powers.** -/
theorem exists_pos_mul_le_dist_pow {G : Type*} [Group G]
    (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace} {D : ℝ}
    (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D) (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) {g : G} (hg : g ^ 2 ≠ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (q : UpperHalfSpace), ε * m ≤ dist q (φ (g ^ m) q) :=
  (exists_forall_mul_le_dist_pow φ hD hfin hfree).imp fun _ h => ⟨h.1, h.2 g hg⟩

end LowDimensionalTopology.Lerf
