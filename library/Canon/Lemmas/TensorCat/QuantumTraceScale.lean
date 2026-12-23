import Canon.Lemmas.SquaredNorm.Fusion

/-!
# The quantum trace of a multiple of an isomorphism with the double dual

In a fusion category over a field `k`, multiplying an isomorphism `a : x ≅ x**` by a nonzero
scalar `c` multiplies the scalar of the loop `𝟙 ⟶ x* ⊗ x** ⟶ x* ⊗ x ⟶ 𝟙`, made with the
inverse of `a`, by `c⁻¹`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The multiple `c • a` of an isomorphism `a` by a nonzero scalar `c`, an isomorphism with
inverse `c⁻¹ • a⁻¹`. -/
def smulIso (c : k) (hc : c ≠ 0) {x y : C} (a : x ≅ y) : x ≅ y where
  hom := c • a.hom
  inv := c⁻¹ • a.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      a.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      a.inv_hom_id]

variable [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The scalar of the loop `𝟙 ⟶ x* ⊗ x** ⟶ x* ⊗ x ⟶ 𝟙` made with the inverse of `c • a` is
`c⁻¹` times the scalar of the loop made with the inverse of `a`. -/
theorem endScalar_loop_smulIso_inv (c : k) (hc : c ≠ 0) {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    endScalar k (η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ≫ (xᘁ : C) ◁ (smulIso c hc a).inv ≫ ε_ x (xᘁ : C)) =
      c⁻¹ * endScalar k (η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ≫ (xᘁ : C) ◁ a.inv ≫ ε_ x (xᘁ : C)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [← endScalar_smul (IsTensor.unit_end (k := k) (C := C))]
  congr 1
  change η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ≫ (xᘁ : C) ◁ (c⁻¹ • a.inv) ≫ ε_ x (xᘁ : C) = _
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end TensorCat
