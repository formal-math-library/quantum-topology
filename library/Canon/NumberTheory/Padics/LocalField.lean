import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel

/-!
# The `p`-adic numbers as a nonarchimedean local field

The field `ℚ_[p]` carries the valuative relation of its `p`-adic valuation. Its norm topology is
the topology of that valuation, it is locally compact, and the valuation is not trivial: `ℚ_[p]`
is a nonarchimedean local field in Mathlib's sense.

## Main results

* `Padic.valuation_lt_valuation_iff`, `Padic.valuation_le_one_iff`: the valuation of `ℚ_[p]`
  orders elements as the `p`-adic norm does.
* `Padic.instIsNonarchimedeanLocalField`: `ℚ_[p]` is a nonarchimedean local field.
-/

open ValuativeRel

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- On `ℚ_[p]` the valuation compares two elements as the `p`-adic norm does. -/
theorem valuation_lt_valuation_iff (a b : ℚ_[p]) :
    ValuativeRel.valuation ℚ_[p] a < ValuativeRel.valuation ℚ_[p] b ↔ ‖a‖ < ‖b‖ := by
  rw [← (ValuativeRel.valuation ℚ_[p]).vlt_iff_lt, (mulValuation (p := p)).vlt_iff_lt]
  have h1p : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  by_cases hb : b = 0
  · simp only [mulValuation_toFun, WithZero.exp_neg, hb, ↓reduceIte, not_lt_zero, norm_zero,
      false_iff, not_lt, norm_nonneg]
  by_cases ha : a = 0
  · simp only [ha, mulValuation_toFun, ↓reduceIte, hb, WithZero.exp_neg, inv_pos,
      WithZero.exp_pos, norm_zero, norm_pos_iff, ne_eq, not_false_eq_true]
  rw [norm_eq_zpow_neg_valuation ha, norm_eq_zpow_neg_valuation hb, zpow_lt_zpow_iff_right₀ h1p]
  simp only [mulValuation, ha, hb, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    if_false]
  exact WithZero.exp_lt_exp

/-- The elements of `ℚ_[p]` of valuation at most `1` are those of norm at most `1`. -/
theorem valuation_le_one_iff (a : ℚ_[p]) : ValuativeRel.valuation ℚ_[p] a ≤ 1 ↔ ‖a‖ ≤ 1 := by
  rw [← not_lt, ← map_one (ValuativeRel.valuation ℚ_[p]), valuation_lt_valuation_iff, norm_one,
    not_lt]

/-- The elements of `ℚ_[p]` of valuation less than `1` are those of norm less than `1`. -/
theorem valuation_lt_one_iff (a : ℚ_[p]) : ValuativeRel.valuation ℚ_[p] a < 1 ↔ ‖a‖ < 1 := by
  rw [← map_one (ValuativeRel.valuation ℚ_[p]), valuation_lt_valuation_iff, norm_one]

/-- The norm topology of `ℚ_[p]` is the topology of its valuation. -/
instance instIsValuativeTopology : IsValuativeTopology ℚ_[p] where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt_one (p := p))
      have hy : (p : ℚ_[p]) ^ n ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨Units.mk0 (ValuativeRel.valuation ℚ_[p] ((p : ℚ_[p]) ^ n)) (by simpa using hy), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((valuation_lt_valuation_iff z _).1 hz).trans (by rwa [norm_pow])
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero ℚ_[p])
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      change ValuativeRel.valuation ℚ_[p] (w - x) < γ
      rw [← hy, valuation_lt_valuation_iff, ← dist_eq_norm]
      exact hw

/-- The field `ℚ_[p]` of `p`-adic numbers is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalField : IsNonarchimedeanLocalField ℚ_[p] where

end Padic
