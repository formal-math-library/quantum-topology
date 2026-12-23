import Canon.Models.PointedFusion

namespace ToricCodePointed

noncomputable section

open CategoryTheory PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The toric-code sign form `b(x, y) = (-1)^{x₁ y₂}` on `ℤ/2 × ℤ/2`. -/
def toricSign : SignForm (ZMod 2 × ZMod 2) where
  b x y := if x.1 = 1 ∧ y.2 = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- The toric code: graded matrices over `ℤ/2 × ℤ/2` braided by `toricSign`. -/
abbrev ToricCode : Type 1 := GMat toricSign

/-- The sum over `ℤ/2` is `f 0 + f 1`. -/
theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ g, f g = f 0 + f 1 := Fin.sum_univ_two f

/-- The double braiding of the toric code, `(-1)^{g₁ h₂ + g₂ h₁}`, has trivial left kernel. -/
theorem toric_nondeg (y : ZMod 2 × ZMod 2 → ℂ)
    (hy : ∀ h, ∑ g, y g * (GMat.bc toricSign g h * GMat.bc toricSign h g) = 0) : y = 0 := by
  have e00 := hy (0, 0)
  have e10 := hy (1, 0)
  have e01 := hy (0, 1)
  have e11 := hy (1, 1)
  simp only [Fintype.sum_prod_type, sum_zmod2, GMat.bc, toricSign] at e00 e10 e01 e11
  norm_num at e00 e10 e01 e11
  have h00 : y (0, 0) = 0 := by linear_combination (e00 + e10 + e01 + e11) / 4
  have h10 : y (1, 0) = 0 := by linear_combination (e00 + e10 - e01 - e11) / 4
  have h01 : y (0, 1) = 0 := by linear_combination (e00 - e10 + e01 - e11) / 4
  have h11 : y (1, 1) = 0 := by linear_combination (e00 - e10 - e01 + e11) / 4
  have hc : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  funext ⟨g₁, g₂⟩
  rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;> assumption

/-- The toric code is modular. -/
theorem isModular : RibbonCategory.IsModular ToricCode :=
  GMat.isModular_of toric_nondeg

/-- The degrees of the four labels `1, e, m, ψ`: `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def labelDeg : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun := ![(0, 0), (1, 0), (0, 1), (1, 1)]
  invFun x := if x = (0, 0) then 0 else if x = (1, 0) then 1 else if x = (0, 1) then 2 else 3
  left_inv := by decide
  right_inv := by decide

/-- The four simple classes `1, e, m, ψ` of the toric code, labelled by `Fin 4`. -/
def label : Fin 4 ≃ SimpleClass ToricCode :=
  labelDeg.trans GMat.classEquiv

/-- The `S`-matrix `S̃_{ij} = (-1)^{x₁ y₂ + x₂ y₁}` of the toric code on the labels `1, e, m, ψ`. -/
def sT : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- The `S`-matrix of the toric code on the labels `1, e, m, ψ` is `S̃`. -/
theorem sMatrix_eq (i j : Fin 4) :
    RibbonCategory.sMatrix ToricCode (label i) (label j) = sT i j := by
  have hl : ∀ k, GMat.cdeg (label k) = labelDeg k := fun k => GMat.cdeg_cls (labelDeg k)
  rw [GMat.sMatrix_apply, hl, hl]
  fin_cases i <;> fin_cases j <;> norm_num [GMat.bc, toricSign, labelDeg, sT]

end

end ToricCodePointed
