/-
Choosing a radius at which the volume does not drop too fast.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Perelman's halving argument

* `Riemannian.Entropy.exists_halving`: among the radii `r / 2 ^ k` there is one where the volume of
  half the radius is not too small and where the volume ratio is no larger than at `r`.
-/

open Filter
open scoped Topology

namespace Riemannian.Entropy

/-- **Halving.** Let `V ≥ 0` satisfy `c sⁿ ≤ V s` for small `s`. Then for some `s ≤ r` of the form
`r / 2 ^ k` both `V s ≤ 3 ^ (n + 1) V (s / 2)` and `V s / sⁿ ≤ V r / rⁿ`. -/
theorem exists_halving {V : ℝ → ℝ} {n : ℕ} {c δ r : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hr : 0 < r)
    (hV0 : ∀ s, 0 ≤ V s) (hV : ∀ s, 0 < s → s ≤ δ → c * s ^ n ≤ V s) :
    ∃ s, 0 < s ∧ s ≤ r ∧ V s ≤ 3 ^ (n + 1) * V (s / 2) ∧ V s / s ^ n ≤ V r / r ^ n := by
  set a : ℕ → ℝ := fun k => V (r / 2 ^ k) / (r / 2 ^ k) ^ n with ha
  have hpos : ∀ k : ℕ, 0 < r / 2 ^ k := fun k => by positivity
  have ha0 : ∀ k, 0 ≤ a k := fun k => div_nonneg (hV0 _) (pow_nonneg (hpos k).le n)
  have hhalf : ∀ k : ℕ, r / 2 ^ (k + 1) = r / 2 ^ k / 2 := fun k => by rw [pow_succ, div_div]
  have hdrop : ∀ k : ℕ, ¬ V (r / 2 ^ k) ≤ 3 ^ (n + 1) * V (r / 2 ^ k / 2) →
      a (k + 1) ≤ (1 / 3) * a k := fun k hk => by
    have hs := hpos k
    have h2 : (2 : ℝ) ^ n ≤ 3 ^ n := pow_le_pow_left₀ two_pos.le (by norm_num) n
    have hV' : V (r / 2 ^ k / 2) * 3 ^ (n + 1) ≤ V (r / 2 ^ k) := by
      linarith [mul_comm (3 ^ (n + 1) : ℝ) (V (r / 2 ^ k / 2))]
    simp only [ha, hhalf, div_pow (r / 2 ^ k) 2]
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs.le n)
    have h3 : V (r / 2 ^ k / 2) * 2 ^ n * 3 ≤ V (r / 2 ^ k / 2) * 3 ^ (n + 1) := by
      rw [pow_succ, mul_assoc]
      gcongr
      exact hV0 _
    linarith
  have hex : ∃ k : ℕ, V (r / 2 ^ k) ≤ 3 ^ (n + 1) * V (r / 2 ^ k / 2) := by
    by_contra hall
    simp only [not_exists] at hall
    have hle : ∀ k, a k ≤ (1 / 3) ^ k * a 0 := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        calc a (m + 1) ≤ (1 / 3) * a m := hdrop m (hall m)
          _ ≤ (1 / 3) * ((1 / 3) ^ m * a 0) := by gcongr
          _ = (1 / 3) ^ (m + 1) * a 0 := by ring
    have ht1 : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k * a 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).mul_const (a 0)
    have ht2 : Tendsto (fun k : ℕ => r / 2 ^ k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul r
    obtain ⟨k, hk1, hk2⟩ := ((ht1.eventually_lt_const hc).and (ht2.eventually_lt_const hδ)).exists
    exact ((hle k).trans_lt hk1).not_ge
      ((le_div_iff₀ (pow_pos (hpos k) n)).2 (hV _ (hpos k) hk2.le))
  classical
  refine ⟨r / 2 ^ Nat.find hex, hpos _, div_le_self hr.le (one_le_pow₀ one_le_two),
    Nat.find_spec hex, ?_⟩
  have key : ∀ j ≤ Nat.find hex, a j ≤ a 0 := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ m ih =>
      intro hm
      exact (hdrop m (Nat.find_min hex hm)).trans
        (le_trans (mul_le_of_le_one_left (ha0 m) (by norm_num)) (ih (Nat.le_of_succ_le hm)))
  simpa [ha] using key _ le_rfl

end Riemannian.Entropy
