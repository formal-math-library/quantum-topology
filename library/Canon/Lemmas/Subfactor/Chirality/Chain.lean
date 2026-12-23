import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Three-term recursions on a path and on a twisted cycle

A sequence with `c i + d * c (i + 1) + c (i + 2) = 0` that vanishes at both ends of a path of `m`
points vanishes when the rescaled Chebyshev polynomial `S m` does not vanish at `d`; on a cycle
of an even number `N` of points, closed up with the phase `κ`, a non-zero one forces
`q ^ N = κ` or `q ^ N = κ⁻¹`, where `d = q + q⁻¹`.

## Main results

* `Subfactor.Chirality.eq_zero_of_path`: the path.
* `Subfactor.Chirality.pow_eq_of_twisted_cycle`: the twisted cycle.
-/

open Polynomial

namespace Subfactor.Chirality

/-- A three-term recursion that vanishes at both ends of a path of `m` points vanishes if
`S m` does not vanish at `d`. -/
theorem eq_zero_of_path {d : ℝ} {m : ℕ} {c : ℕ → ℂ} (h0 : c 0 = 0) (hm : c (m + 1) = 0)
    (hrec : ∀ i < m, c i + (d : ℂ) * c (i + 1) + c (i + 2) = 0)
    (hS : (Chebyshev.S ℝ (m : ℤ)).eval d ≠ 0) : ∀ i ≤ m + 1, c i = 0 := by
  have key : ∀ i ≤ m, c (i + 1) = (-1) ^ i * ((Chebyshev.S ℝ (i : ℤ)).eval d : ℝ) * c 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | _ | i
      · simp
      · have := hrec 0 (by omega)
        rw [h0] at this
        rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, Chebyshev.S_one, eval_X, pow_one]
        linear_combination this
      · have h1 := ih i (by omega) (by omega)
        have h2 := ih (i + 1) (by omega) (by omega)
        have h3 := hrec (i + 1) (by omega)
        rw [show ((i + 1 + 1 : ℕ) : ℤ) = (i : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
          eval_sub, eval_mul, eval_X, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl]
        push_cast [pow_succ] at h2 ⊢
        linear_combination h3 - h1 - (d : ℂ) * h2
  have h1 : c 1 = 0 := by
    have := key m le_rfl
    rw [hm] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (pow_ne_zero _ (by norm_num))
      · exact absurd (Complex.ofReal_eq_zero.1 h) hS
    · exact h
  intro i hi
  rcases i with _ | i
  · exact h0
  · rw [key i (by omega), h1, mul_zero]

/-- A non-zero three-term recursion with `d = q + q⁻¹` on a cycle of an even number `N` of points,
closed up with the phase `κ`, forces `q ^ N = κ` or `q ^ N = κ⁻¹`. -/
theorem pow_eq_of_twisted_cycle {q κ : ℂ} (hq : q ≠ 0) (hqq : q ≠ q⁻¹) {N : ℕ} (hN : Even N)
    {c : ℕ → ℂ} (h0 : c 0 = κ * c N) (h1 : κ * c (N + 1) = c 1)
    (hrec : ∀ i < N, c i + (q + q⁻¹) * c (i + 1) + c (i + 2) = 0)
    (hne : ∃ i ≤ N, c i ≠ 0) : q ^ N = κ ∨ q ^ N = κ⁻¹ := by
  have key : ∀ p : ℂ, p ≠ 0 → q + q⁻¹ = p + p⁻¹ → c 1 + p * c 0 ≠ 0 → p ^ N = κ := by
    intro p hp hpq hD
    have step : ∀ i ≤ N, c (i + 1) + p * c i = (-p⁻¹) ^ i * (c 1 + p * c 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h := ih (by omega)
        have h2 := hrec i (by omega)
        rw [hpq] at h2
        rw [pow_succ]
        linear_combination h2 + (-p⁻¹) * h + c i * (mul_inv_cancel₀ hp)
    have hlast := step N le_rfl
    rw [hN.neg_pow, inv_pow] at hlast
    have h3 : c 1 + p * c 0 = κ * ((p ^ N)⁻¹ * (c 1 + p * c 0)) := by
      rw [← hlast]
      linear_combination p * h0 - h1
    have h4 : (κ * (p ^ N)⁻¹ - 1) * (c 1 + p * c 0) = 0 := by linear_combination -h3
    have h5 := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hD)
    have hpN : p ^ N ≠ 0 := pow_ne_zero _ hp
    field_simp at h5
    exact h5.symm
  by_cases hD : c 1 + q * c 0 = 0
  · by_cases hE : c 1 + q⁻¹ * c 0 = 0
    · exfalso
      have h00 : c 0 = 0 := by
        have : (q - q⁻¹) * c 0 = 0 := by linear_combination hD - hE
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hqq)
      have h10 : c 1 = 0 := by linear_combination hD - q * h00
      have hall : ∀ i ≤ N, c i = 0 ∧ c (i + 1) = 0 := by
        intro i
        induction i with
        | zero => intro _; exact ⟨h00, h10⟩
        | succ i ih =>
          intro hi
          obtain ⟨ha, hb⟩ := ih (by omega)
          exact ⟨hb, by linear_combination hrec i (by omega) - ha - (q + q⁻¹) * hb⟩
      obtain ⟨i, hi, hci⟩ := hne
      exact hci (hall i hi).1
    · right
      have := key q⁻¹ (inv_ne_zero hq) (by rw [inv_inv, add_comm]) hE
      rw [← this, inv_pow, inv_inv]
  · exact Or.inl (key q hq rfl hD)

end Subfactor.Chirality
