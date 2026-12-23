/-
Quantitative bounds for the quotient of an angle by its sine.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The quotient of an angle by its sine

## Main results

* `WittenVolume.mul_le_sin_of_le_pi_sub`: a linear lower bound for the sine away from `π`.
* `WittenVolume.exists_prod_div_sin_sub_one_le`: a product of quotients `z / sin z` differs from
  `1` by a multiple of the sum of the squares of the angles.
-/

open Real Finset

namespace WittenVolume

/-- Up to `π - δ` the sine is at least `2 δ / π ^ 2` times the angle. -/
theorem mul_le_sin_of_le_pi_sub {δ z : ℝ} (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hzδ : z ≤ π - δ) :
    2 * δ / π ^ 2 * z ≤ sin z := by
  rcases le_total z (π / 2) with h | h
  · refine le_trans ?_ (mul_le_sin hz h)
    refine mul_le_mul_of_nonneg_right ?_ hz
    rw [sq, div_le_div_iff₀ (by positivity) pi_pos]
    nlinarith [pi_pos]
  · have h' := mul_le_sin (x := π - z) (by linarith) (by linarith)
    rw [sin_pi_sub] at h'
    refine le_trans ?_ h'
    calc 2 * δ / π ^ 2 * z ≤ 2 * δ / π ^ 2 * π :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / π * δ := by field_simp
      _ ≤ 2 / π * (π - z) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Numbers in `[1, U]` have a product that exceeds `1` by at most `U ^ N` times the sum of
their excesses. -/
theorem prod_sub_one_le {α : Type*} (s : Finset α) {u : α → ℝ} {U : ℝ} (hU : 1 ≤ U)
    (h1 : ∀ a ∈ s, 1 ≤ u a) (hle : ∀ a ∈ s, u a ≤ U) :
    ∏ a ∈ s, u a - 1 ≤ U ^ s.card * ∑ a ∈ s, (u a - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun b hb => h1 b (mem_insert_of_mem hb))
      fun b hb => hle b (mem_insert_of_mem hb)
    have ha1 := h1 a (mem_insert_self a s)
    have haU := hle a (mem_insert_self a s)
    have hs : 0 ≤ ∑ b ∈ s, (u b - 1) :=
      sum_nonneg fun b hb => by linarith [h1 b (mem_insert_of_mem hb)]
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, mul_add, pow_succ]
    have h2 : u a * (∏ b ∈ s, u b - 1) ≤ U * (U ^ s.card * ∑ b ∈ s, (u b - 1)) :=
      (mul_le_mul_of_nonneg_left ih' (by linarith)).trans
        (mul_le_mul_of_nonneg_right haU (mul_nonneg (by positivity) hs))
    have h3 : u a - 1 ≤ U ^ s.card * U * (u a - 1) :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) hU)
    linarith

/-- **The quotient of an angle by its sine.**  A product of `N` powers `(z / sin z) ^ s` of
angles in `(0, π - δ]` lies between `1` and `1` plus a multiple of the sum of their squares. -/
theorem exists_prod_div_sin_sub_one_le {δ : ℝ} (hδ : 0 < δ) (s N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} (S : Finset α) (z : α → ℝ), S.card ≤ N →
      (∀ a ∈ S, 0 < z a ∧ z a ≤ π - δ) →
      |∏ a ∈ S, (z a / sin (z a)) ^ s - 1| ≤ C * ∑ a ∈ S, z a ^ 2 := by
  have hc : 0 < 2 * δ / π ^ 2 := by positivity
  set c := 2 * δ / π ^ 2 with hc'
  set V := max 1 c⁻¹ with hV
  refine ⟨(V ^ s) ^ N * (s * V ^ s * c⁻¹), by positivity, fun {α} S z hcard hz => ?_⟩
  have hu : ∀ a ∈ S, 1 ≤ z a / sin (z a) ∧ z a / sin (z a) ≤ V ∧
      z a / sin (z a) - 1 ≤ c⁻¹ * z a ^ 2 := by
    intro a ha
    obtain ⟨h0, hδa⟩ := hz a ha
    have hlow := mul_le_sin_of_le_pi_sub hδ.le h0.le hδa
    have hsin : 0 < sin (z a) := lt_of_lt_of_le (by positivity) hlow
    refine ⟨(one_le_div hsin).2 (sin_le h0.le), le_trans ?_ (le_max_right _ _), ?_⟩
    · rw [div_le_iff₀ hsin, inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    · rw [div_sub_one hsin.ne', div_le_iff₀ hsin]
      have h3 : z a ^ 2 * z a ≤ c⁻¹ * z a ^ 2 * sin (z a) := by
        rw [mul_right_comm, inv_mul_eq_div, ← mul_div_right_comm, le_div_iff₀ hc]
        nlinarith [sq_nonneg (z a)]
      nlinarith [sin_ge_sub_cube h0.le, mul_pos (mul_pos h0 h0) h0]
  have hV1 : 1 ≤ V := le_max_left _ _
  have h1 : ∀ a ∈ S, 1 ≤ (z a / sin (z a)) ^ s := fun a ha => one_le_pow₀ (hu a ha).1
  have hle : ∀ a ∈ S, (z a / sin (z a)) ^ s ≤ V ^ s := fun a ha =>
    pow_le_pow_left₀ (zero_le_one.trans (hu a ha).1) (hu a ha).2.1 s
  have hpow : ∀ a ∈ S, (z a / sin (z a)) ^ s - 1 ≤ s * V ^ s * c⁻¹ * z a ^ 2 := by
    intro a ha
    have h := prod_sub_one_le (range s) hV1 (u := fun _ => z a / sin (z a))
      (fun _ _ => (hu a ha).1) fun _ _ => (hu a ha).2.1
    simp only [prod_const, card_range, sum_const, nsmul_eq_mul] at h
    refine h.trans ?_
    calc V ^ s * (s * (z a / sin (z a) - 1)) ≤ V ^ s * (s * (c⁻¹ * z a ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu a ha).2.2 (Nat.cast_nonneg s))
            (by positivity)
      _ = s * V ^ s * c⁻¹ * z a ^ 2 := by ring
  rw [abs_of_nonneg (sub_nonneg.2 (one_le_prod h1))]
  refine (prod_sub_one_le S (one_le_pow₀ hV1) h1 hle).trans ?_
  rw [mul_assoc ((V ^ s) ^ N), mul_sum (a := (s : ℝ) * V ^ s * c⁻¹)]
  exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hV1) hcard) (sum_le_sum hpow)
    (sum_nonneg fun a ha => sub_nonneg.2 (h1 a ha)) (by positivity)

end WittenVolume
