import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.TensorCat.DoubleDualUnit

/-!
# Families of isomorphisms `X ⊗ Y ≅ Yᘁᘁ ⊗ X`

In a right rigid monoidal category the double dual is a monoidal functor, through the
comparisons `CategoryTheory.doubleDualTensorHom` and `TensorCat.doubleDualUnitIso`.  This file
is about families of isomorphisms `b Y : X ⊗ Y ≅ Yᘁᘁ ⊗ X`, for a fixed object `X`, that are
natural in `Y` and whose value at a tensor product `Y ⊗ Z` is the composite of the values at
`Y` and at `Z`.

* `TensorCat.doubleDual_leftUnitor_hom`, `TensorCat.doubleDual_rightUnitor_hom`: the double
  duals of the unitors, in terms of the two comparisons.
* `TensorCat.twisted_unit_of_tensor`: the value of such a family at the unit object is the
  composite `X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X ≅ 𝟙ᘁᘁ ⊗ X`.

As in the file on the double dual of the unit object, `𝟙ᘁ` is the dual chosen by the rigid
structure.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The double dual of the left unitor of `X` is the comparison of `(𝟙 ⊗ X)ᘁᘁ` with
`𝟙ᘁᘁ ⊗ Xᘁᘁ`, followed by the comparison of `𝟙ᘁᘁ` with `𝟙` and the left unitor of `Xᘁᘁ`. -/
theorem doubleDual_leftUnitor_hom (X : C) :
    ((λ_ X).homᘁ)ᘁ =
      doubleDualTensorHom (𝟙_ C) X ≫ (doubleDualUnitIso C).hom ▷ ((Xᘁ : C)ᘁ : C) ≫
        (λ_ ((Xᘁ : C)ᘁ : C)).hom :=
  doubleDualTensorHom_left_unitality (e := unitIsoRightDual) rfl X

/-- The double dual of the right unitor of `X` is the comparison of `(X ⊗ 𝟙)ᘁᘁ` with
`Xᘁᘁ ⊗ 𝟙ᘁᘁ`, followed by the comparison of `𝟙ᘁᘁ` with `𝟙` and the right unitor of `Xᘁᘁ`. -/
theorem doubleDual_rightUnitor_hom (X : C) :
    ((ρ_ X).homᘁ)ᘁ =
      doubleDualTensorHom X (𝟙_ C) ≫ ((Xᘁ : C)ᘁ : C) ◁ (doubleDualUnitIso C).hom ≫
        (ρ_ ((Xᘁ : C)ᘁ : C)).hom :=
  doubleDualTensorHom_right_unitality (e := unitIsoRightDual) rfl X

/-- A family of isomorphisms `X ⊗ Y ≅ Yᘁᘁ ⊗ X` that is natural in `Y` and whose value at a
tensor product is the composite of the values at the factors has the value
`X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X ≅ 𝟙ᘁᘁ ⊗ X` at the unit object. -/
theorem twisted_unit_of_tensor {X : C} (b : ∀ Y : C, X ⊗ Y ≅ ((Yᘁ : C)ᘁ : C) ⊗ X)
    (hn : ∀ {Y Z : C} (f : Y ⟶ Z), X ◁ f ≫ (b Z).hom = (b Y).hom ≫ (fᘁ)ᘁ ▷ X)
    (ht : ∀ Y Z : C, (b (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (b Y).hom ▷ Z ≫ (α_ ((Yᘁ : C)ᘁ : C) X Z).hom ≫
        ((Yᘁ : C)ᘁ : C) ◁ (b Z).hom ≫ (α_ ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C) X).inv ≫
          inv (doubleDualTensorHom Y Z) ▷ X) :
    (b (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ (doubleDualUnitIso C).inv ▷ X := by
  set δ := doubleDualUnitIso C with hδ
  set f : X ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ X := (b (𝟙_ C)).hom ≫ δ.hom ▷ X with hf
  set c : X ⟶ X := (ρ_ X).inv ≫ f ≫ (λ_ X).hom with hc
  have hfc : f = (ρ_ X).hom ≫ c ≫ (λ_ X).inv := by simp [hc]
  have hb : (b (𝟙_ C)).hom = f ≫ δ.inv ▷ X := by
    rw [hf, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have n := hn (λ_ (𝟙_ C)).hom
  rw [ht, doubleDual_leftUnitor_hom] at n
  simp only [Category.assoc, comp_whiskerRight, inv_hom_whiskerRight'_assoc] at n
  -- the composite of the two values at the unit object, through `f`
  have key : (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (b (𝟙_ C)).hom ▷ 𝟙_ C ≫
      (α_ (((𝟙_ C)ᘁ : C)ᘁ : C) X (𝟙_ C)).hom ≫ (((𝟙_ C)ᘁ : C)ᘁ : C) ◁ (b (𝟙_ C)).hom ≫
      (α_ (((𝟙_ C)ᘁ : C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) X).inv ≫
      (δ.hom ▷ (((𝟙_ C)ᘁ : C)ᘁ : C)) ▷ X ≫ (λ_ (((𝟙_ C)ᘁ : C)ᘁ : C)).hom ▷ X ≫ δ.hom ▷ X =
    (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ f ≫
      (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X := by
    rw [hf]
    calc _ = (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (b (𝟙_ C)).hom ▷ 𝟙_ C ≫
          (α_ (((𝟙_ C)ᘁ : C)ᘁ : C) X (𝟙_ C)).hom ≫
          ((((𝟙_ C)ᘁ : C)ᘁ : C) ◁ (b (𝟙_ C)).hom ≫ δ.hom ▷ ((((𝟙_ C)ᘁ : C)ᘁ : C) ⊗ X)) ≫
          𝟙_ C ◁ (δ.hom ▷ X) ≫ (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X := by
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  have n' : X ◁ (λ_ (𝟙_ C)).hom ≫ f = (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫
      (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ f ≫ (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X := by
    rw [← key, hf, ← Category.assoc, n]
    simp only [Category.assoc]
    rfl
  rw [HalfBraiding.unit_aux f c hfc, hfc] at n'
  have hci : IsIso c := by rw [hc]; infer_instance
  have hc1 : c = 𝟙 X := by
    have h1 : c ≫ (λ_ X).inv = c ≫ c ≫ (λ_ X).inv := by
      simpa only [cancel_epi] using n'
    have h2 : 𝟙 X ≫ (λ_ X).inv = c ≫ (λ_ X).inv := by
      rw [Category.id_comp]
      exact (cancel_epi c).mp h1
    exact ((cancel_mono (λ_ X).inv).mp h2).symm
  rw [hb, hfc, hc1, Category.id_comp, Category.assoc]

end TensorCat
