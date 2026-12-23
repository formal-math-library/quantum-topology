/-
The pairs that occur in generic parameters.
-/
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericParameters
import Mathlib.Analysis.Complex.Basic

/-!
# The pairs `q`, `r` of generic parameters

* `StatementNotions.exists_isGeneric_iff`: generic parameters exist for `q` and `r` exactly when both
  are `1` or `-1`, or `q` is not of finite order and `r` is no power of `q` up to sign.
-/

namespace StatementNotions

open TubaWenzl

/-- **The pairs of generic parameters.** -/
theorem exists_isGeneric_iff {q r : ℂ} :
    (∃ P : Param ℂ, IsGeneric P ∧ (P.q : ℂ) = q ∧ (P.r : ℂ) = r) ↔
      q ≠ 0 ∧ r ≠ 0 ∧ ((q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∨
        ¬IsOfFinOrder q ∧ ∀ n : ℤ, r ≠ q ^ n ∧ r ≠ -q ^ n) := by
  constructor
  · rintro ⟨P, hP, rfl, rfl⟩
    refine ⟨P.q.ne_zero, P.r.ne_zero, ?_⟩
    by_cases hη : P.eta = 0
    · have hq : (P.q : ℂ) * P.q = 1 := by
        nth_rw 2 [sub_eq_zero.1 hη]
        exact mul_inv_cancel₀ P.q.ne_zero
      have hr : (P.r : ℂ) * P.r = 1 := by
        have h := P.skein
        rw [← Param.eta, hη, zero_mul, sub_eq_zero] at h
        nth_rw 2 [h]
        exact mul_inv_cancel₀ P.r.ne_zero
      exact Or.inl ⟨mul_self_eq_one_iff.1 hq, mul_self_eq_one_iff.1 hr⟩
    · exact Or.inr ((isGeneric_iff_of_eta_ne_zero hη).1 hP)
  · rintro ⟨hq, hr, ⟨hq1, hr1⟩ | ⟨hfin, hr'⟩⟩
    · have hη : q - q⁻¹ = 0 := by rcases hq1 with rfl | rfl <;> norm_num
      have hs : r - r⁻¹ = 0 := by rcases hr1 with rfl | rfl <;> norm_num
      refine ⟨⟨Units.mk0 q hq, Units.mk0 r hr, 1 / 2, by norm_num, ?_⟩, ?_, rfl, rfl⟩
      · simp only [Units.val_mk0, hη, hs, zero_mul]
      · refine (isGeneric_iff_of_eta_eq_zero hη).2 fun n hn => ?_
        have h2 : ((2 * n : ℤ) : ℂ) = (1 : ℤ) := by
          push_cast
          linear_combination (-2 : ℂ) * hn
        have := Int.cast_injective h2
        omega
    · have hη : q - q⁻¹ ≠ 0 := fun e => hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by
        rw [sq]
        nth_rw 2 [sub_eq_zero.1 e]
        exact mul_inv_cancel₀ hq⟩)
      refine ⟨⟨Units.mk0 q hq, Units.mk0 r hr, 1 + (r - r⁻¹) / (q - q⁻¹), fun e => ?_, ?_⟩,
        (isGeneric_iff_of_eta_ne_zero hη).2 ⟨hfin, hr'⟩, rfl, rfl⟩
      · have e' : q - q⁻¹ + (r - r⁻¹) = 0 := by
          linear_combination (q - q⁻¹) * e - div_mul_cancel₀ (r - r⁻¹) hη
        have h : (r + q) * (r * q - 1) = 0 := by
          field_simp at e'
          linear_combination e'
        rcases mul_eq_zero.1 h with h | h
        · exact (hr' 1).2 (by rw [zpow_one]; linear_combination h)
        · exact (hr' (-1)).1 (by rw [zpow_neg_one]; field_simp; linear_combination h)
      · rw [Units.val_mk0, Units.val_mk0, add_sub_cancel_left, mul_div_cancel₀ _ hη]

end StatementNotions
