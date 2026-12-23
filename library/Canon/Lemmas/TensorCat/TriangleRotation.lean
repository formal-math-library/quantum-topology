/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.PivotalTrace
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Rotating a morphism `b̂ ⟶ a ⊗ c` into a morphism `ĉ ⟶ b ⊗ a`

In a pivotal category the right dual `cᘁ` of an object is a left dual as well
(`CategoryTheory.PivotalCategoryB.leftDualPairing`).  A morphism `f : bᘁ ⟶ a ⊗ c` can therefore
be rotated: the strand `c` is bent down on the right with the evaluation `c ⊗ cᘁ ⟶ 𝟙`, and the
strand `bᘁ` is bent up on the left with the coevaluation `𝟙 ⟶ b ⊗ bᘁ`.  The result is a morphism
`cᘁ ⟶ b ⊗ a`, and the rotation is a bijection, linear when the category is linear.

* `CategoryTheory.PivotalCategoryB.triangleRotateEquiv`: the rotation, as a bijection.
* `CategoryTheory.PivotalCategoryB.triangleRotateEquiv_apply`: the rotation as the composite
  `cᘁ ≅ 𝟙 ⊗ cᘁ ⟶ (b ⊗ bᘁ) ⊗ cᘁ ≅ b ⊗ (bᘁ ⊗ cᘁ) ⟶ b ⊗ ((a ⊗ c) ⊗ cᘁ) ≅ b ⊗ (a ⊗ (c ⊗ cᘁ)) ⟶
  b ⊗ (a ⊗ 𝟙) ≅ b ⊗ a`.
* `CategoryTheory.PivotalCategoryB.triangleRotateEquiv_comp_whiskerRight`,
  `CategoryTheory.PivotalCategoryB.triangleRotateEquiv_rightAdjointMate_comp`: the rotation is
  natural in the labels `a` and `b`.
* `CategoryTheory.PivotalCategoryB.triangleRotateLinearEquiv`: the rotation, as a linear
  equivalence.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The rotation of the morphisms `bᘁ ⟶ a ⊗ c` into the morphisms `cᘁ ⟶ b ⊗ a`: bend the strand
`c` down on the right, by the duality of `cᘁ` and `c` that the pivotal structure gives, and the
strand `bᘁ` up on the left, by the duality of `b` and `bᘁ`. -/
def triangleRotateEquiv (a b c : C) : ((bᘁ : C) ⟶ a ⊗ c) ≃ ((cᘁ : C) ⟶ b ⊗ a) :=
  (@tensorRightHomEquiv C _ _ (bᘁ : C) (cᘁ : C) c a (leftDualPairing c)).symm.trans
    (tensorLeftHomEquiv (cᘁ : C) b (bᘁ : C) a)

/-- The rotation as a composite: the coevaluation of `b`, the morphism `f`, and the evaluation
`c ⊗ cᘁ ⟶ 𝟙` of the pivotal structure. -/
theorem triangleRotateEquiv_apply {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) :
    triangleRotateEquiv a b c f =
      (λ_ (cᘁ : C)).inv ≫ η_ b (bᘁ : C) ▷ (cᘁ : C) ≫ (α_ b (bᘁ : C) (cᘁ : C)).hom ≫
        b ◁ (f ▷ (cᘁ : C)) ≫ b ◁ (α_ a c (cᘁ : C)).hom ≫
          b ◁ (a ◁ ((pivotalIso c).hom ▷ (cᘁ : C) ≫ ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C))) ≫
            b ◁ (ρ_ a).hom := by
  simp only [triangleRotateEquiv, Equiv.trans_apply, tensorLeftHomEquiv, tensorRightHomEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, leftDualPairing_evaluation, whiskerLeft_comp,
    Category.assoc]

/-- The rotation is natural in the label `a`. -/
theorem triangleRotateEquiv_comp_whiskerRight {a a' b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (h : a ⟶ a') :
    triangleRotateEquiv a' b c (f ≫ h ▷ c) = triangleRotateEquiv a b c f ≫ b ◁ h := by
  let _ : ExactPairing (cᘁ : C) c := leftDualPairing c
  simp only [triangleRotateEquiv, Equiv.trans_apply]
  rw [← tensorLeftHomEquiv_naturality]
  congr 1
  rw [Equiv.symm_apply_eq, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]

/-- The rotation is natural in the label `b`: for `h : b' ⟶ b`, composing with the dual morphism
`hᘁ : bᘁ ⟶ b'ᘁ` before the rotation is composing with `h` after it. -/
theorem triangleRotateEquiv_rightAdjointMate_comp {a b b' c : C} (h : b' ⟶ b)
    (f : (b'ᘁ : C) ⟶ a ⊗ c) :
    triangleRotateEquiv a b c (hᘁ ≫ f) = triangleRotateEquiv a b' c f ≫ h ▷ a := by
  let _ : ExactPairing (cᘁ : C) c := leftDualPairing c
  simp only [triangleRotateEquiv, Equiv.trans_apply]
  rw [tensorRightHomEquiv_symm_naturality]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    coevaluation_comp_rightAdjointMate, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    whisker_exchange]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The rotation is additive. -/
theorem triangleRotateEquiv_add {a b c : C} (f g : (bᘁ : C) ⟶ a ⊗ c) :
    triangleRotateEquiv a b c (f + g) =
      triangleRotateEquiv a b c f + triangleRotateEquiv a b c g := by
  simp only [triangleRotateEquiv_apply, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The rotation commutes with scalar multiplication. -/
theorem triangleRotateEquiv_smul {a b c : C} (r : k) (f : (bᘁ : C) ⟶ a ⊗ c) :
    triangleRotateEquiv a b c (r • f) = r • triangleRotateEquiv a b c f := by
  simp only [triangleRotateEquiv_apply, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The rotation of the morphisms `bᘁ ⟶ a ⊗ c` into the morphisms `cᘁ ⟶ b ⊗ a`, as a linear
equivalence. -/
def triangleRotateLinearEquiv (a b c : C) : ((bᘁ : C) ⟶ a ⊗ c) ≃ₗ[k] ((cᘁ : C) ⟶ b ⊗ a) :=
  { triangleRotateEquiv a b c with
    map_add' := triangleRotateEquiv_add
    map_smul' := triangleRotateEquiv_smul k }

/-- The linear equivalence `triangleRotateLinearEquiv` acts on a morphism as the rotation
`triangleRotateEquiv`. -/
@[simp]
theorem triangleRotateLinearEquiv_apply {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) :
    triangleRotateLinearEquiv k a b c f = triangleRotateEquiv a b c f :=
  rfl

end Preadditive

end PivotalCategoryB

end CategoryTheory
