import Canon.TensorCat.Basic
import Canon.TensorCat.Unitary
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# A category acting on itself with scaled constraints

A monoidal linear category over `ℂ` acts on itself through its identity functor with the
monoidal structure scaled by a number `t ≠ 0`: the product is the tensor product, the
associativity constraint is the associator divided by `t` and the unit constraint is the left
unitor multiplied by `t`.  For a dagger for which the left unitor is unitary, this unit
constraint is unitary only when `t` has absolute value one, whatever the dagger is otherwise.

## Main definitions

* `TensorCat.ScaledRegular.functor`, `TensorCat.ScaledRegular.monoidal`: the identity functor
  with the scaled monoidal structure, along which the regular action is restricted.
-/

universe v₁ u₁

namespace TensorCat.ScaledRegular

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The identity functor of `C`, to carry the monoidal structure scaled by `t`. -/
def functor (_t : ℂˣ) : C ⥤ C :=
  𝟭 C

/-- Multiplication by a nonzero complex number `t` on an object, as an isomorphism. -/
def smulIso (t : ℂˣ) (X : C) : X ≅ X where
  hom := (t : ℂ) • 𝟙 X
  inv := ((t⁻¹ : ℂˣ) : ℂ) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The monoidal structure of the identity functor scaled by a nonzero complex number `t`:
the structure map `X ⊗ Y ⟶ X ⊗ Y` is `t` times the identity and the structure map `𝟙 ⟶ 𝟙`
is `t⁻¹` times the identity. -/
@[reducible]
def monoidal (t : ℂˣ) : (functor C t).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (smulIso C t (𝟙_ C)).symm
      μIso := fun X Y => smulIso C t (X ⊗ Y)
      μIso_hom_natural_left := fun {X Y} f X' => by
        change f ▷ X' ≫ ((t : ℂ) • 𝟙 (Y ⊗ X')) = ((t : ℂ) • 𝟙 (X ⊗ X')) ≫ f ▷ X'
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun {X Y} X' f => by
        change X' ◁ f ≫ ((t : ℂ) • 𝟙 (X' ⊗ Y)) = ((t : ℂ) • 𝟙 (X' ⊗ X)) ≫ X' ◁ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      associativity := fun X Y Z => by
        change ((t : ℂ) • 𝟙 (X ⊗ Y)) ▷ Z ≫ ((t : ℂ) • 𝟙 ((X ⊗ Y) ⊗ Z)) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ ((t : ℂ) • 𝟙 (Y ⊗ Z)) ≫ ((t : ℂ) • 𝟙 (X ⊗ Y ⊗ Z))
        simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id]
      left_unitality := fun X => by
        change (λ_ X).hom =
          (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) ▷ X ≫ ((t : ℂ) • 𝟙 (𝟙_ C ⊗ X)) ≫ (λ_ X).hom
        rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.id_comp,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      right_unitality := fun X => by
        change (ρ_ X).hom =
          X ◁ (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) ≫ ((t : ℂ) • 𝟙 (X ⊗ 𝟙_ C)) ≫ (ρ_ X).hom
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.id_comp,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }

attribute [local instance] monoidal

/-- The scaled unit constraint at the unit object is not unitary for `t = 2`, if the unit object
is not zero. -/
theorem dagger_unitConstraint_ne [DaggerCategory C]
    (hl : dagger (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).inv) (h0 : 𝟙 (𝟙_ C) ≠ 0) :
    ¬ ∀ m : RestrictAlong (functor C (Units.mk0 2 two_ne_zero)) C,
      dagger (λₗ[C] m).hom = (λₗ[C] m).inv := by
  set t : ℂˣ := Units.mk0 2 two_ne_zero
  intro h
  have h1 := h (𝟙_ C)
  change dagger (C := C) (((t : ℂ) • 𝟙 (𝟙_ C)) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) =
    (λ_ (𝟙_ C)).inv ≫ (((t⁻¹ : ℂˣ) : ℂ) • 𝟙 (𝟙_ C)) ▷ 𝟙_ C at h1
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    DaggerCategory.dagger_smul, hl] at h1
  have h4 : (starRingEnd ℂ (t : ℂ) - ((t⁻¹ : ℂˣ) : ℂ)) • (λ_ (𝟙_ C)).inv = 0 := by
    rw [sub_smul, h1, sub_self]
  have h5 : (λ_ (𝟙_ C)).inv ≠ 0 := fun h => by
    apply h0
    rw [← Iso.inv_hom_id (λ_ (𝟙_ C)), h, Limits.zero_comp]
  have h6 := sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h5)
  have h7 := congrArg Complex.re h6
  norm_num [t, Complex.conj_re] at h7

end TensorCat.ScaledRegular
