import Canon.Models.QuantumSl2H.Header

noncomputable section

open LieAlgebra.SpecialLinear

namespace UhSl2

theorem trace_val (z : L) : z.val 0 0 + z.val 1 1 = 0 := by
  have h : Matrix.trace z.val = 0 := z.2
  rwa [Matrix.trace_fin_two] at h

/-- Coordinates `(z₀₁, z₀₀, z₁₀)` of `sl₂`. -/
def coords : L ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun z := ![z.val 0 1, z.val 0 0, z.val 1 0]
  invFun w := ⟨!![w 1, w 0; w 2, -w 1], by
    change Matrix.trace (!![w 1, w 0; w 2, -w 1] : Matrix (Fin 2) (Fin 2) ℚ) = 0
    simp [Matrix.trace_fin_two]⟩
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv z := by
    have := trace_val z
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp; linarith
  right_inv w := by ext i; fin_cases i <;> rfl

/-- The basis `(e, h, f)` of `sl₂` read off from `coords`. -/
def basis : Module.Basis (Fin 3) ℚ L := Module.Basis.ofEquivFun coords

theorem lie_val (x y : L) : (⁅x, y⁆ : L).val = x.val * y.val - y.val * x.val := rfl

theorem killing_eq (x y : L) :
    killingForm ℚ L x y = 4 * Matrix.trace (x.val * y.val) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ basis]
  have hx := trace_val x
  have hy := trace_val y
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LieAlgebra.ad_apply, basis, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  simp [coords, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [eq_neg_of_add_eq_zero_right hx, eq_neg_of_add_eq_zero_right hy]
  ring

/-- `t = h ⊗ h/8 + e ⊗ f/4 + f ⊗ e/4` (classical `f`) is dual to the Killing form of `sl₂`. -/
theorem casimir_dual (x : L) :
    ∑ i, killingForm ℚ L x (casimirLeft i) • casimirRight i = x := by
  have hx := trace_val x
  apply Subtype.ext
  ext i j
  simp only [Fin.sum_univ_three, killing_eq]
  fin_cases i <;> fin_cases j <;>
    simp [casimirLeft, casimirRight, eL, fL, hL, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.single_apply] <;> linarith

end UhSl2
