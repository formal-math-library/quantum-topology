import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField.GLTwo

namespace NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov

/-- On `ℚ_[p]` the valuative order is the order of norms. -/
lemma valuation_lt_iff {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    valuation ℚ_[p] a < valuation ℚ_[p] b ↔ ‖a‖ < ‖b‖ := by
  rw [← (valuation ℚ_[p]).vlt_iff_lt, (Padic.mulValuation (p := p)).vlt_iff_lt]
  have h1p : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  by_cases hb : b = 0
  · simp [hb]
  by_cases ha : a = 0
  · simp [ha, hb]
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    zpow_lt_zpow_iff_right₀ h1p]
  simp only [Padic.mulValuation, ha, hb, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, if_false]
  exact WithZero.exp_lt_exp

/-- The metric topology of `ℚ_[p]` is the valuative one. -/
instance isValuativeTopology {p : ℕ} [Fact p.Prime] : IsValuativeTopology ℚ_[p] where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      have hy : ((p : ℚ_[p]) ^ n) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨Units.mk0 (valuation ℚ_[p] ((p : ℚ_[p]) ^ n)) (by simpa using hy), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((valuation_lt_iff z _).1 hz).trans (by rwa [norm_pow])
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero ℚ_[p])
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      show valuation ℚ_[p] (w - x) < γ
      rw [← hy, valuation_lt_iff, ← dist_eq_norm]
      exact hw

/-- `ℚ_[p]` is a non-archimedean local field. -/
instance isNonarchimedeanLocalField {p : ℕ} [Fact p.Prime] : IsNonarchimedeanLocalField ℚ_[p] where

variable (p : ℕ) [Fact p.Prime]

/-- `S(ℚ_p^×)`: locally constant compactly supported functions `ℚ_p^× → ℂ`. -/
abbrev schwartzUnits : Submodule ℂ (ℚ_[p]ˣ → ℂ) :=
  compactlySupportedLocallyConstant ℚ_[p]ˣ ℂ

end NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov
