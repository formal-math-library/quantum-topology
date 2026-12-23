import Canon.NumberTheory.ComplexMultiplication.WeberFunction
import Mathlib.Tactic.NormNum

noncomputable section

open WeierstrassCurve
open scoped OnePoint

namespace WeberFunctionSanity

/-- `y² = x³ - x` over `ℚ`. -/
def curveA : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- `y² = x³ - 2x + 5` over `ℚ`. -/
def curveB : WeierstrassCurve ℚ := ⟨0, 0, 0, -2, 5⟩

/-- `y² = x³ + 3x² + x + 4` over `ℚ`, the curve `curveB` in the model `x = x' + 1`. -/
def curveB' : WeierstrassCurve ℚ := ⟨0, 3, 0, 1, 4⟩

/-- `y² = x³ + 1` over `ℚ`. -/
def curveC : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

theorem j_eq_c₄_pow_div_Δ (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    W.j = W.c₄ ^ 3 / W.Δ := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', div_eq_inv_mul]

theorem curveA_b₂ : curveA.b₂ = 0 := by norm_num [curveA, b₂]
theorem curveA_c₄ : curveA.c₄ = 48 := by norm_num [curveA, c₄, b₂, b₄]
theorem curveA_Δ : curveA.Δ = 64 := by norm_num [curveA, Δ, b₂, b₄, b₆, b₈]
theorem curveB_b₂ : curveB.b₂ = 0 := by norm_num [curveB, b₂]
theorem curveB_c₄ : curveB.c₄ = 96 := by norm_num [curveB, c₄, b₂, b₄]
theorem curveB_c₆ : curveB.c₆ = -4320 := by norm_num [curveB, c₆, b₂, b₄, b₆]
theorem curveB_Δ : curveB.Δ = -10288 := by norm_num [curveB, Δ, b₂, b₄, b₆, b₈]
theorem curveB'_b₂ : curveB'.b₂ = 12 := by norm_num [curveB', b₂]
theorem curveB'_c₄ : curveB'.c₄ = 96 := by norm_num [curveB', c₄, b₂, b₄]
theorem curveB'_c₆ : curveB'.c₆ = -4320 := by norm_num [curveB', c₆, b₂, b₄, b₆]
theorem curveB'_Δ : curveB'.Δ = -10288 := by norm_num [curveB', Δ, b₂, b₄, b₆, b₈]
theorem curveC_b₂ : curveC.b₂ = 0 := by norm_num [curveC, b₂]
theorem curveC_c₄ : curveC.c₄ = 0 := by norm_num [curveC, c₄, b₂, b₄]
theorem curveC_c₆ : curveC.c₆ = -864 := by norm_num [curveC, c₆, b₂, b₄, b₆]
theorem curveC_Δ : curveC.Δ = -432 := by norm_num [curveC, Δ, b₂, b₄, b₆, b₈]

instance : curveA.IsElliptic := ⟨by rw [curveA_Δ]; norm_num⟩
instance : curveB.IsElliptic := ⟨by rw [curveB_Δ]; norm_num⟩
instance : curveB'.IsElliptic := ⟨by rw [curveB'_Δ]; norm_num⟩
instance : curveC.IsElliptic := ⟨by rw [curveC_Δ]; norm_num⟩

theorem curveA_j : curveA.j = 1728 := by
  rw [j_eq_c₄_pow_div_Δ, curveA_c₄, curveA_Δ]; norm_num
theorem curveB_j : curveB.j = 96 ^ 3 / -10288 := by
  rw [j_eq_c₄_pow_div_Δ, curveB_c₄, curveB_Δ]
theorem curveB'_j : curveB'.j = 96 ^ 3 / -10288 := by
  rw [j_eq_c₄_pow_div_Δ, curveB'_c₄, curveB'_Δ]
theorem curveC_j : curveC.j = 0 := by
  rw [j_eq_c₄_pow_div_Δ, curveC_c₄, curveC_Δ]; norm_num

theorem curveA_ns : curveA.toAffine.Nonsingular 1 0 :=
  Affine.equation_iff_nonsingular.mp (by rw [Affine.equation_iff]; norm_num [curveA])
theorem curveB_ns : curveB.toAffine.Nonsingular 1 2 :=
  Affine.equation_iff_nonsingular.mp (by rw [Affine.equation_iff]; norm_num [curveB])
theorem curveB'_ns : curveB'.toAffine.Nonsingular 0 2 :=
  Affine.equation_iff_nonsingular.mp (by rw [Affine.equation_iff]; norm_num [curveB'])
theorem curveC_ns : curveC.toAffine.Nonsingular 2 3 :=
  Affine.equation_iff_nonsingular.mp (by rw [Affine.equation_iff]; norm_num [curveC])

/-- Test, `j = 1728`: on `y² = x³ - x` (`g₂ = 4`, `g₃ = 0`, `Δ = 64`) the Weber function is
`g₂²Δ⁻¹x² = x²/4`, so `h(1, 0) = 1/4`. The generic formula `g₂g₃Δ⁻¹x` would give `0` here. -/
theorem weberFunction_curveA :
    curveA.weberFunction (.some 1 0 curveA_ns) = ((1 / 4 : ℚ) : OnePoint ℚ) := by
  simp only [weberFunction]
  rw [if_neg (by rw [curveA_j]; norm_num), if_pos curveA_j, curveA_c₄, curveA_Δ, curveA_b₂]
  norm_num

/-- Test, `j ≠ 0, 1728`: on `y² = x³ - 2x + 5` (`g₂ = 8`, `g₃ = -20`, `Δ = -10288`) the Weber
function is `g₂g₃Δ⁻¹x = 10x/643`, so `h(1, 2) = 10/643`. -/
theorem weberFunction_curveB :
    curveB.weberFunction (.some 1 2 curveB_ns) = ((10 / 643 : ℚ) : OnePoint ℚ) := by
  simp only [weberFunction]
  rw [if_neg (by rw [curveB_j]; norm_num), if_neg (by rw [curveB_j]; norm_num), curveB_c₄,
    curveB_c₆, curveB_Δ, curveB_b₂]
  norm_num

/-- Model independence: `y² = x³ + 3x² + x + 4` is `y² = x³ - 2x + 5` under `x = x' + 1`, and
its point `(0, 2)` is the point `(1, 2)` of the latter; the Weber function takes the same value
`10/643` there (the shift `X = x + b₂/12` is what makes this so). -/
theorem weberFunction_curveB' :
    curveB'.weberFunction (.some 0 2 curveB'_ns) = ((10 / 643 : ℚ) : OnePoint ℚ) := by
  simp only [weberFunction]
  rw [if_neg (by rw [curveB'_j]; norm_num), if_neg (by rw [curveB'_j]; norm_num), curveB'_c₄,
    curveB'_c₆, curveB'_Δ, curveB'_b₂]
  norm_num

/-- Test, `j = 0`: on `y² = x³ + 1` (`g₂ = 0`, `g₃ = -4`, `Δ = -432`) the Weber function is
`g₃Δ⁻¹x³ = x³/108`, so `h(2, 3) = 2/27`. -/
theorem weberFunction_curveC :
    curveC.weberFunction (.some 2 3 curveC_ns) = ((2 / 27 : ℚ) : OnePoint ℚ) := by
  simp only [weberFunction]
  rw [if_pos curveC_j, curveC_c₆, curveC_Δ, curveC_b₂]
  norm_num

end WeberFunctionSanity
