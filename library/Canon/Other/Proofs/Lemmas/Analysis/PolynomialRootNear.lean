import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A root near an approximate root

A complex polynomial of degree at most `n` whose derivative does not vanish at a point `z` has a
root within `n ‖P z‖ / ‖P' z‖` of `z`, because `P'/P` is the sum of `1 / (z - r)` over the roots.

## Main results

* `Canon.exists_root_norm_sub_le`
-/

noncomputable section

open Polynomial

namespace Canon

/-- A root lies within `n ‖P z‖ / ‖P' z‖` of `z`. -/
theorem exists_root_norm_sub_le {P : ℂ[X]} {n : ℕ} (hn : P.natDegree ≤ n) {z : ℂ}
    (hd : P.derivative.eval z ≠ 0) :
    ∃ r, P.IsRoot r ∧ ‖z - r‖ ≤ n * ‖P.eval z‖ / ‖P.derivative.eval z‖ := by
  by_cases hz : P.eval z = 0
  · exact ⟨z, hz, by simp [hz]⟩
  have hP : P ≠ 0 := fun h => hd (by simp [h])
  by_contra! hcon
  have hpos : 0 < ‖P.derivative.eval z‖ / ‖P.eval z‖ :=
    div_pos (norm_pos_iff.2 hd) (norm_pos_iff.2 hz)
  have h0 : P.roots.card = 0 ∨ 0 < P.roots.card := Nat.eq_zero_or_pos _
  have key := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz
  rcases h0 with h0 | h0
  · rw [Multiset.card_eq_zero.1 h0] at key
    simp [hd, hz] at key
  have hlt : (P.roots.map fun r => ‖1 / (z - r)‖).sum <
      (P.roots.map fun _ => ‖P.derivative.eval z‖ / (n * ‖P.eval z‖)).sum := by
    refine Multiset.sum_lt_sum_of_nonempty (by simpa [Multiset.card_pos] using h0) fun r hr => ?_
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast (h0.trans_le (P.card_roots'.trans hn))
    have hr' := hcon r ((mem_roots hP).1 hr)
    have hz0 : (0 : ℝ) < ‖z - r‖ := lt_of_le_of_lt (by positivity) hr'
    rw [norm_div, norm_one, div_lt_div_iff₀ hz0 (mul_pos hn0 (norm_pos_iff.2 hz)), one_mul]
    rw [div_lt_iff₀ (norm_pos_iff.2 hd)] at hr'
    linarith
  have hle : ‖P.derivative.eval z / P.eval z‖ ≤ (P.roots.map fun r => ‖1 / (z - r)‖).sum := by
    rw [key]
    refine (norm_multiset_sum_le _).trans (le_of_eq ?_)
    rw [Multiset.map_map]
    rfl
  rw [norm_div] at hle
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at hlt
  have hc : (P.roots.card : ℝ) ≤ n := by exact_mod_cast P.card_roots'.trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (h0.trans_le (P.card_roots'.trans hn))
  have : (n : ℝ) * (‖P.derivative.eval z‖ / (n * ‖P.eval z‖)) =
      ‖P.derivative.eval z‖ / ‖P.eval z‖ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ ‖P.derivative.eval z‖ / (n * ‖P.eval z‖) by positivity)]

end Canon

end
