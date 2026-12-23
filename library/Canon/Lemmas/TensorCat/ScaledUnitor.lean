/-
The monoidal structure of a linear monoidal category with rescaled unitors.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Rescaling the unitors

Multiplying both unitors of a linear monoidal category by one nonzero scalar `c` gives another
monoidal category on the same tensor product, associator and unit object; it is a fusion
category when the original one is.

* `TensorCat.scaledUnitor k c`: this monoidal structure.
* `TensorCat.isFusion_scaledUnitor`: it is a fusion category if the original one is.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An isomorphism multiplied by a nonzero scalar. -/
@[simps]
def unitorScaleIso {X Y : C} (c : kˣ) (e : X ≅ Y) : X ≅ Y where
  hom := (c : k) • e.hom
  inv := ((c⁻¹ : kˣ) : k) • e.inv
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

variable [MonoidalCategory C] [P : MonoidalPreadditive C] [L : MonoidalLinear k C]

/-- The monoidal structure with both unitors multiplied by the scalar `c`. -/
@[reducible]
def scaledUnitor (c : kˣ) : MonoidalCategory C where
  toMonoidalCategoryStruct :=
    { (inferInstance : MonoidalCategoryStruct C) with
      leftUnitor := fun X => unitorScaleIso k c (λ_ X)
      rightUnitor := fun X => unitorScaleIso k c (ρ_ X) }
  tensorHom_def := tensorHom_def
  id_tensorHom_id := id_tensorHom_id
  tensorHom_comp_tensorHom := tensorHom_comp_tensorHom
  whiskerLeft_id := whiskerLeft_id
  id_whiskerRight := id_whiskerRight
  associator_naturality := associator_naturality
  leftUnitor_naturality {X Y} f := by
    change (𝟙_ C ◁ f) ≫ ((c : k) • (λ_ Y).hom) = ((c : k) • (λ_ X).hom) ≫ f
    simp
  rightUnitor_naturality {X Y} f := by
    change (f ▷ 𝟙_ C) ≫ ((c : k) • (ρ_ Y).hom) = ((c : k) • (ρ_ X).hom) ≫ f
    simp
  pentagon := pentagon
  triangle X Y := by
    change (α_ X (𝟙_ C) Y).hom ≫ (X ◁ ((c : k) • (λ_ Y).hom)) = ((c : k) • (ρ_ X).hom) ▷ Y
    simp

theorem monoidalPreadditive_scaledUnitor (c : kˣ) :
    @MonoidalPreadditive C _ _ (scaledUnitor k c) :=
  @MonoidalPreadditive.mk C _ _ (scaledUnitor k c) P.whiskerLeft_zero P.zero_whiskerRight
    P.whiskerLeft_add P.add_whiskerRight

theorem monoidalLinear_scaledUnitor (c : kˣ) :
    @MonoidalLinear k _ C _ _ _ (scaledUnitor k c) (monoidalPreadditive_scaledUnitor k c) :=
  @MonoidalLinear.mk k _ C _ _ _ (scaledUnitor k c) (monoidalPreadditive_scaledUnitor k c)
    L.whiskerLeft_smul L.smul_whiskerRight

/-- An exact pairing stays exact: the zigzag identities compare the two unitors. -/
@[reducible]
def exactPairingScaledUnitor (c : kˣ) (X Y : C) [ExactPairing X Y] :
    @ExactPairing C _ (scaledUnitor k c) X Y :=
  @ExactPairing.mk C _ (scaledUnitor k c) X Y (η_ X Y) (ε_ X Y)
    (by
      change Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y =
        ((c : k) • (ρ_ Y).hom) ≫ (((c⁻¹ : kˣ) : k) • (λ_ Y).inv)
      simp [smul_smul, ExactPairing.coevaluation_evaluation])
    (by
      change η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y =
        ((c : k) • (λ_ X).hom) ≫ (((c⁻¹ : kˣ) : k) • (ρ_ X).inv)
      simp [smul_smul, ExactPairing.evaluation_coevaluation])

/-- Rescaled unitors keep a fusion category fusion. -/
theorem isFusion_scaledUnitor [h : IsFusion k C] (c : kˣ) :
    @IsFusion k _ C _ _ _ (scaledUnitor k c) := by
  obtain ⟨r⟩ := h.rigid
  have R : @RigidCategory C _ (scaledUnitor k c) :=
    @RigidCategory.mk C _ (scaledUnitor k c)
      (@RightRigidCategory.mk C _ (scaledUnitor k c) fun X =>
        @HasRightDual.mk C _ (scaledUnitor k c) X (Xᘁ : C)
          (exactPairingScaledUnitor k c X (Xᘁ : C)))
      (@LeftRigidCategory.mk C _ (scaledUnitor k c) fun X =>
        @HasLeftDual.mk C _ (scaledUnitor k c) X (ᘁX : C)
          (exactPairingScaledUnitor k c (ᘁX : C) X))
  have lf : IsLocallyFinite k C := h.toIsLocallyFinite
  have ss : IsSemisimple C := h.toIsSemisimple
  have hp := h.enoughProjectives
  have hs := h.finite_simples
  have hu := h.unit_end
  exact @IsFusion.mk k _ C _ _ _ (scaledUnitor k c)
    (@IsMultifusion.mk k _ C _ _ _ (scaledUnitor k c)
      (@IsMultitensor.mk k _ C _ _ _ (scaledUnitor k c) lf ⟨R⟩
        (monoidalPreadditive_scaledUnitor k c) (monoidalLinear_scaledUnitor k c))
      ss hp hs)
    hu

end TensorCat
