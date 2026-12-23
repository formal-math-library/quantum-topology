/-
A functor to a Drinfeld centre, read in the centre of the monoidal opposite.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.TensorCat.BimoduleEndCentre
import Canon.TensorCat.Deligne
import Canon.TensorCat.ProdBraided

/-!
# Changing the order of the tensor product under a functor to the centre

For braided `A`, `B` and a monoidal functor `φ : A × B ⥤ Z(Q)` that is braided for the reversed
braiding of `A`, the same objects with the inverse half-braidings give a monoidal functor
`flipCentre φ : A × B ⥤ Z(Qᴹᵒᵖ)`. Its tensorator is that of `φ` at the two arguments in the
other order, followed by the image of the pair of braidings (`forget_map_μ_flipCentre`), and it
is braided for the reversed braiding of `B` (`isProdBraided_flipCentre`).

* `TensorCat.DrinfeldCenter.forget_map_braiding_mop`: the braiding of the centre of the opposite
  on underlying objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal

noncomputable section

universe v v₁ v₂ u u₁ u₂

namespace TensorCat.DrinfeldCenter

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [BraidedCategory B]
  {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] (φ : A × B ⥤ DrinfeldCenter Q) [φ.Monoidal]

/-- The objects of `φ` with the inverse half-braidings. -/
def flipCentre : A × B ⥤ DrinfeldCenter Qᴹᵒᵖ :=
  φ ⋙ toMonoidalOpposite Q

/-- Its monoidal structure: that of the composite preceded by the double braiding of the second
entries. -/
instance flipCentreMonoidal : (flipCentre φ).Monoidal :=
  letI : (𝟭 B).Monoidal :=
    letI := reverseBraiding B
    inverseMonodromyMonoidal B
  inferInstanceAs ((𝟭 A).prod (𝟭 B) ⋙ φ ⋙ toMonoidalOpposite Q).Monoidal

omit [BraidedCategory A] [BraidedCategory B] [φ.Monoidal] in
/-- The underlying braiding of two objects with inverse half-braidings. -/
theorem forget_map_braiding_mop (X Y : DrinfeldCenter Q) :
    ((forget Qᴹᵒᵖ).map
        (β_ ((toMonoidalOpposite Q).obj X) ((toMonoidalOpposite Q).obj Y)).hom).unmop =
      (forget Q).map (β_ X Y).inv := by
  rw [forget_map_braiding_inv]
  rfl

variable {φ} (hφ : letI := reverseBraiding A; IsProdBraided φ)

include hφ in
/-- The braiding of two values of `φ`, after the tensorator. -/
theorem braiding_inv_μ (x y : A × B) :
    (β_ (φ.obj x) (φ.obj y)).inv ≫ μ φ x y =
      μ φ y x ≫ φ.map (Prod.mkHom (β_ y.1 x.1).hom (β_ x.2 y.2).inv) := by
  have h : μ φ x y ≫ φ.map (Prod.mkHom (β_ y.1 x.1).inv (β_ x.2 y.2).hom) =
      (β_ (φ.obj x) (φ.obj y)).hom ≫ μ φ y x := hφ x.1 y.1 x.2 y.2
  rw [Iso.inv_comp_eq, ← reassoc_of% h, ← φ.map_comp]
  simp [← prod_id]

include hφ in
/-- **The tensorator of `flipCentre φ`.** -/
theorem forget_map_μ_flipCentre (x y : A × B) :
    ((forget Qᴹᵒᵖ).map (μ (flipCentre φ) x y)).unmop =
      (forget Q).map (μ φ y x) ≫
        (forget Q).map (φ.map (Prod.mkHom (β_ y.1 x.1).hom (β_ y.2 x.2).hom)) := by
  let c : x ⊗ y ⟶ x ⊗ y := Prod.mkHom (𝟙 (x.1 ⊗ y.1)) ((β_ x.2 y.2).hom ≫ (β_ y.2 x.2).hom)
  have h : ((forget Qᴹᵒᵖ).map (μ (flipCentre φ) x y)).unmop =
      (forget Q).map ((β_ (φ.obj x) (φ.obj y)).inv ≫ μ φ x y ≫ φ.map c) := by
    rw [Functor.map_comp, Functor.map_comp]
    change ((𝟙 _ ≫ (forget Q).map (β_ (φ.obj x) (φ.obj y)).inv) ≫ (forget Q).map (μ φ x y)) ≫
      (forget Q).map (φ.map c) = _
    rw [Category.id_comp, Category.assoc]
  rw [h, ← Category.assoc, braiding_inv_μ hφ, Category.assoc, Functor.map_comp, ← φ.map_comp]
  congr 2
  exact congrArg φ.map (Prod.hom_ext (Category.comp_id _) (Iso.inv_hom_id_assoc _ _))

omit [BraidedCategory A] in
/-- The unit constraint of `flipCentre φ`, on underlying objects. -/
theorem forget_map_ε_flipCentre :
    ((forget Qᴹᵒᵖ).map (ε (flipCentre φ))).unmop = (forget Q).map (ε φ) := by
  have hu : (Prod.mkHom (𝟙 _) (𝟙 _ ≫ 𝟙 _) : 𝟙_ (A × B) ⟶ 𝟙_ _) = 𝟙 _ :=
    Prod.hom_ext rfl (Category.id_comp _)
  change ((𝟙 _ ≫ (forget Q).map (ε φ)) ≫
    (forget Q).map (φ.map (Prod.mkHom (𝟙 _) (𝟙 _ ≫ 𝟙 _)))) = _
  rw [hu, Category.id_comp]
  erw [φ.map_id, CategoryTheory.Functor.map_id, Category.comp_id]

include hφ in
/-- **`flipCentre φ` is braided for the reversed braiding of the second factor.** -/
theorem isProdBraided_flipCentre :
    letI : (flipCentre φ).Monoidal := flipCentreMonoidal φ
    letI := reverseBraiding B
    IsProdBraided (flipCentre φ) := by
  intro X X' Y Y'
  apply DrinfeldCenter.hom_ext
  apply Quiver.Hom.unmop_inj
  simp only [Functor.map_comp]
  change ((forget Qᴹᵒᵖ).map (μ (flipCentre φ) (X, Y) (X', Y'))).unmop ≫
      (forget Q).map (φ.map (Prod.mkHom (β_ X X').hom (β_ Y' Y).inv)) =
    ((forget Qᴹᵒᵖ).map (β_ ((toMonoidalOpposite Q).obj (φ.obj (X, Y)))
        ((toMonoidalOpposite Q).obj (φ.obj (X', Y')))).hom).unmop ≫
      ((forget Qᴹᵒᵖ).map (μ (flipCentre φ) (X', Y') (X, Y))).unmop
  rw [forget_map_μ_flipCentre hφ, forget_map_μ_flipCentre hφ, forget_map_braiding_mop]
  simp only [← Functor.map_comp]
  refine ((forget Q).map_comp _ _).symm.trans
    ((congrArg (forget Q).map ?_).trans ((forget Q).map_comp _ _))
  rw [Category.assoc, reassoc_of% (braiding_inv_μ hφ (X, Y) (X', Y'))]
  simp only [← φ.map_comp]
  congr 2
  exact Prod.hom_ext rfl ((Iso.hom_inv_id _).trans (Iso.inv_hom_id _).symm)

section Linear

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

variable [Preadditive Q] [MonoidalPreadditive Q] {k : Type*} [Field k] [Linear k Q]
  [MonoidalLinear k Q]

/-- Inverting the half-braidings is additive. -/
theorem additive_toMonoidalOpposite :
    haveI : MonoidalPreadditive Qᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
    (toMonoidalOpposite Q).Additive :=
  haveI : MonoidalPreadditive Qᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  ⟨fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl⟩

/-- Inverting the half-braidings is linear. -/
theorem linear_toMonoidalOpposite :
    haveI : MonoidalPreadditive Qᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
    haveI : MonoidalLinear k Qᴹᵒᵖ := MonoidalLinear.monoidalOpposite k
    (toMonoidalOpposite Q).Linear k :=
  haveI : MonoidalPreadditive Qᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  haveI : MonoidalLinear k Qᴹᵒᵖ := MonoidalLinear.monoidalOpposite k
  ⟨fun {_ _} _ _ => DrinfeldCenter.hom_ext rfl⟩

end Linear

end TensorCat.DrinfeldCenter
