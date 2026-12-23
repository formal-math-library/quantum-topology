import Canon.NumberTheory.ModularForms.LevelOne.Basic
import Canon.NumberTheory.ModularForms.LevelOne.Basic.Sanity
import Mathlib.NumberTheory.ModularForms.Bounds

open Filter Asymptotics UpperHalfPlane
open scoped MatrixGroups Nat

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.LevelOne.Basic

/-- `(1/y)^k = O(e^{c/y})` for `c > 0`, with the explicit constant `k!/c^k`. -/
lemma inv_pow_le_exp_div {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (k : ℕ) :
    (1 / y) ^ k ≤ k ! / c ^ k * Real.exp (c / y) := by
  have h := Real.pow_div_factorial_le_exp (c / y) (div_pos hc hy).le k
  have hck : 0 < c ^ k := pow_pos hc k
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hk, div_pow] at h
  rw [one_div, inv_pow, div_mul_eq_mul_div, le_div_iff₀ hck]
  calc (y ^ k)⁻¹ * c ^ k = c ^ k / y ^ k := by ring
    _ ≤ Real.exp (c / y) * k ! := h
    _ = k ! * Real.exp (c / y) := mul_comm _ _

/-- A modular form of weight `k ∈ ℕ` on an arithmetic subgroup has subexponential growth. -/
theorem hasSubexponentialGrowth_of_modularForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℕ} (f : ModularForm Γ k) : HasSubexponentialGrowth f where
  isBigO_atImInfty C hC := by
    refine (ModularFormClass.bdd_at_infty f).trans (IsBigO.of_bound 1 ?_)
    refine Eventually.of_forall fun z => ?_
    rw [Pi.one_apply, norm_one, one_mul, Real.norm_eq_abs, Real.abs_exp]
    exact Real.one_le_exp (mul_pos hC z.im_pos).le
  isBigO_im_nhdsGT_zero C hC := by
    obtain ⟨B, hB⟩ := ModularFormClass.exists_bound (Int.natCast_nonneg k) f
    refine IsBigO.of_bound (|B| * (1 + k ! / C ^ k)) (Eventually.of_forall fun z => ?_)
    have hy := z.im_pos
    have he : 1 ≤ Real.exp (C / z.im) := Real.one_le_exp (div_pos hC hy).le
    have hp := inv_pow_le_exp_div hC hy k
    have hm : max 1 (1 / z.im ^ (k : ℤ)) ≤ (1 + k ! / C ^ k) * Real.exp (C / z.im) := by
      rw [zpow_natCast, ← one_div_pow]
      refine max_le ?_ ?_ <;> nlinarith [pow_nonneg (one_div_pos.2 hy).le k,
        div_nonneg (Nat.cast_nonneg (k !) : (0 : ℝ) ≤ k !) (pow_pos hC k).le]
    rw [Real.norm_eq_abs, Real.abs_exp, mul_assoc]
    calc ‖f z‖ ≤ B * max 1 (1 / z.im ^ (k : ℤ)) := hB z
      _ ≤ |B| * max 1 (1 / z.im ^ (k : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (le_max_of_le_left zero_le_one)
      _ ≤ |B| * ((1 + k ! / C ^ k) * Real.exp (C / z.im)) :=
        mul_le_mul_of_nonneg_left hm (abs_nonneg B)

/-- The Eisenstein series `E₄ = 1 + 240 q + ⋯` of weight `4` and level one has subexponential
growth: it is bounded as `y → ∞` and `O(y^{-4})` as `y → 0`. -/
theorem hasSubexponentialGrowth_E₄ : HasSubexponentialGrowth ModularForm.E₄ :=
  hasSubexponentialGrowth_of_modularForm (k := 4) ModularForm.E₄

/-- The Eisenstein series `E₄` is a modular form of weight `4` and multiplier `i^4 = 1` for Hecke's
group `Γ₀(1) = SL(2, ℤ)`: `E₄(z + 1) = E₄(z)`, `E₄(-1/z) = (z/i)^4 E₄(z)`, holomorphic at `i∞`. -/
theorem isModularFormWithMultiplier_E₄ :
    ModularForm.IsModularFormWithMultiplier 1 4 1 ModularForm.E₄ := by
  have h := ModularForm.isModularFormWithMultiplier_of_levelOne (k := 4) ModularForm.E₄
  rw [Complex.I_pow_four] at h
  exact_mod_cast h

end NT.Witnesses.NumberTheory.ModularForms.LevelOne.Basic
