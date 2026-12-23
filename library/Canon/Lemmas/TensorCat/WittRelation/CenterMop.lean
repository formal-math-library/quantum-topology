/-
The Drinfeld centre of the monoidal opposite is the reversed Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.RevBraided

/-!
# The Drinfeld centre of the monoidal opposite, as a braided category

The functor `TensorCat.DrinfeldCenter.toMop C`, which inverts the half-braidings, carries a
tensor product `X ⊗ Y` of the centre of `C` to the product of the images in the opposite
order.  Composed with the braiding `c_{Y,X}` it is braided monoidal from the centre of `C` with
the reversed braiding to the centre of `Cᴹᵒᵖ`.

* `TensorCat.DrinfeldCenter.revToMop C`: the functor, with its braided structure;
* `TensorCat.IsFusion.mop`: the monoidal opposite of a fusion category is a fusion category.
-/

noncomputable section

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace DrinfeldCenter

section Braided

/-- In a braided category, moving three factors into the opposite order by braidings does not
depend on the bracketing. -/
theorem braiding_reverse_associativity {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] (X Y Z : B) :
    Z ◁ (β_ Y X).hom ≫ (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom =
      (α_ Z Y X).inv ≫ (β_ Z Y).hom ▷ X ≫ (β_ (Y ⊗ Z) X).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (BraidedCategory.yang_baxter Z Y X).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of two images in the centre of the monoidal opposite is the image of the
product in the opposite order, by the identity of the underlying object. -/
def toMopTensorIso (X Y : DrinfeldCenter C) :
    (toMop C).obj X ⊗ (toMop C).obj Y ≅ (toMop C).obj (Y ⊗ X) :=
  let φ : (toMop C).obj X ⊗ (toMop C).obj Y ⟶ (toMop C).obj (Y ⊗ X) :=
    homMk (𝟙 (mop ((forget C).obj Y ⊗ (forget C).obj X))) (fun U => by
      apply MonoidalOpposite.hom_ext
      change unmop U ◁ 𝟙 _ ≫ (halfBraiding (Y ⊗ X) (unmop U)).inv =
        ((α_ (unmop U) ((forget C).obj Y) ((forget C).obj X)).inv ≫
          (halfBraiding Y (unmop U)).inv ▷ (forget C).obj X ≫
            (α_ ((forget C).obj Y) (unmop U) ((forget C).obj X)).hom ≫
              (forget C).obj Y ◁ (halfBraiding X (unmop U)).inv ≫
                (α_ ((forget C).obj Y) ((forget C).obj X) (unmop U)).inv) ≫ 𝟙 _ ▷ unmop U
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id]
      refine Iso.inv_ext ?_
      change ((α_ ((forget C).obj Y) ((forget C).obj X) (unmop U)).hom ≫
          (forget C).obj Y ◁ (halfBraiding X (unmop U)).hom ≫
            (α_ ((forget C).obj Y) (unmop U) ((forget C).obj X)).inv ≫
              (halfBraiding Y (unmop U)).hom ▷ (forget C).obj X ≫
                (α_ (unmop U) ((forget C).obj Y) ((forget C).obj X)).hom) ≫ _ =
        𝟙 (((forget C).obj Y ⊗ (forget C).obj X) ⊗ unmop U)
      simp)
  haveI : IsIso ((forget Cᴹᵒᵖ).map φ) := by
    change IsIso (𝟙 (mop ((forget C).obj Y ⊗ (forget C).obj X)))
    infer_instance
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget Cᴹᵒᵖ)
  asIso φ

variable (C) in
/-- The functor from the Drinfeld centre of `C` with the reversed braiding to the Drinfeld
centre of the monoidal opposite of `C`. -/
def revToMop : RevBraided (DrinfeldCenter C) ⥤ DrinfeldCenter Cᴹᵒᵖ :=
  toMop C

/-- The unit of the centre of the monoidal opposite is the image of the unit. -/
def revToMopUnitIso :
    𝟙_ (DrinfeldCenter Cᴹᵒᵖ) ≅ (toMop C).obj (𝟙_ (DrinfeldCenter C)) :=
  let φ : 𝟙_ (DrinfeldCenter Cᴹᵒᵖ) ⟶ (toMop C).obj (𝟙_ (DrinfeldCenter C)) :=
    homMk (𝟙 (mop (𝟙_ C))) (fun U => by
      apply MonoidalOpposite.hom_ext
      change unmop U ◁ 𝟙 _ ≫ (halfBraiding (𝟙_ (DrinfeldCenter C)) (unmop U)).inv =
        (halfBraiding (𝟙_ (DrinfeldCenter Cᴹᵒᵖ)) U).hom.unmop ≫ 𝟙 _ ▷ unmop U
      rw [halfBraiding_unit, halfBraiding_unit]
      simp)
  haveI : IsIso ((forget Cᴹᵒᵖ).map φ) := by
    change IsIso (𝟙 (mop (𝟙_ C)))
    infer_instance
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget Cᴹᵒᵖ)
  asIso φ

/-- The tensorator: the identity of the underlying object followed by the braiding. -/
def revToMopTensorIso (X Y : DrinfeldCenter C) :
    (toMop C).obj X ⊗ (toMop C).obj Y ≅ (toMop C).obj (X ⊗ Y) :=
  toMopTensorIso X Y ≪≫ (toMop C).mapIso (β_ Y X)

/-- The tensorator is natural in the first variable. -/
theorem revToMopTensorIso_natural_left {X Y : DrinfeldCenter C} (f : X ⟶ Y)
    (X' : DrinfeldCenter C) :
    (toMop C).map f ▷ (toMop C).obj X' ≫ (revToMopTensorIso Y X').hom =
      (revToMopTensorIso X X').hom ≫ (toMop C).map (f ▷ X') := hom_ext <| by
  apply MonoidalOpposite.hom_ext
  change (forget C).obj X' ◁ (forget C).map f ≫
      𝟙 ((forget C).obj X' ⊗ (forget C).obj Y) ≫ (halfBraiding X' ((forget C).obj Y)).hom =
    (𝟙 ((forget C).obj X' ⊗ (forget C).obj X) ≫ (halfBraiding X' ((forget C).obj X)).hom) ≫
      (forget C).map f ▷ (forget C).obj X'
  rw [Category.id_comp, Category.id_comp]
  exact halfBraiding_naturality X' _

/-- The tensorator is natural in the second variable. -/
theorem revToMopTensorIso_natural_right {X Y : DrinfeldCenter C} (X' : DrinfeldCenter C)
    (f : X ⟶ Y) :
    (toMop C).obj X' ◁ (toMop C).map f ≫ (revToMopTensorIso X' Y).hom =
      (revToMopTensorIso X' X).hom ≫ (toMop C).map (X' ◁ f) := hom_ext <| by
  apply MonoidalOpposite.hom_ext
  change (forget C).map f ▷ (forget C).obj X' ≫
      𝟙 ((forget C).obj Y ⊗ (forget C).obj X') ≫ (halfBraiding Y ((forget C).obj X')).hom =
    (𝟙 ((forget C).obj X ⊗ (forget C).obj X') ≫ (halfBraiding X ((forget C).obj X')).hom) ≫
      (forget C).obj X' ◁ (forget C).map f
  rw [Category.id_comp, Category.id_comp]
  exact halfBraiding_comm f _

/-- The tensorator is associative. -/
theorem revToMopTensorIso_associativity (X Y Z : DrinfeldCenter C) :
    (revToMopTensorIso X Y).hom ▷ (toMop C).obj Z ≫ (revToMopTensorIso (X ⊗ Y) Z).hom ≫
        (toMop C).map (α_ X Y Z).hom =
      (α_ ((toMop C).obj X) ((toMop C).obj Y) ((toMop C).obj Z)).hom ≫
        (toMop C).obj X ◁ (revToMopTensorIso Y Z).hom ≫
          (revToMopTensorIso X (Y ⊗ Z)).hom := hom_ext <| by
  apply MonoidalOpposite.hom_ext
  change (forget C).obj Z ◁ (𝟙 ((forget C).obj Y ⊗ (forget C).obj X) ≫
        (halfBraiding Y ((forget C).obj X)).hom) ≫
      (𝟙 ((forget C).obj Z ⊗ (forget C).obj X ⊗ (forget C).obj Y) ≫
        (halfBraiding Z ((forget C).obj X ⊗ (forget C).obj Y)).hom) ≫
        (α_ ((forget C).obj X) ((forget C).obj Y) ((forget C).obj Z)).hom =
    (α_ ((forget C).obj Z) ((forget C).obj Y) ((forget C).obj X)).inv ≫
      (𝟙 ((forget C).obj Z ⊗ (forget C).obj Y) ≫ (halfBraiding Z ((forget C).obj Y)).hom) ▷
          (forget C).obj X ≫
        𝟙 (((forget C).obj Y ⊗ (forget C).obj Z) ⊗ (forget C).obj X) ≫
          (halfBraiding (Y ⊗ Z) ((forget C).obj X)).hom
  rw [Category.id_comp, Category.id_comp, Category.id_comp]
  erw [Category.id_comp]
  have key := congrArg (fun f => (forget C).map f) (braiding_reverse_associativity X Y Z)
  simp only [Functor.map_comp, forget_map_associator_inv, forget_map_associator_hom,
    forget_map_whiskerLeft, forget_map_whiskerRight] at key
  exact key

/-- The tensorator is unital on the left. -/
theorem revToMopTensorIso_left_unitality (X : DrinfeldCenter C) :
    (λ_ ((toMop C).obj X)).hom = revToMopUnitIso.hom ▷ (toMop C).obj X ≫
      (revToMopTensorIso (𝟙_ (DrinfeldCenter C)) X).hom ≫ (toMop C).map (λ_ X).hom :=
  hom_ext <| by
    apply MonoidalOpposite.hom_ext
    change (ρ_ ((forget C).obj X)).hom = (forget C).obj X ◁ 𝟙 (𝟙_ C) ≫
      (𝟙 ((forget C).obj X ⊗ 𝟙_ C) ≫ (halfBraiding X (𝟙_ C)).hom) ≫ (λ_ ((forget C).obj X)).hom
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact congrArg (fun f => (forget C).map f) (braiding_leftUnitor X).symm

/-- The tensorator is unital on the right. -/
theorem revToMopTensorIso_right_unitality (X : DrinfeldCenter C) :
    (ρ_ ((toMop C).obj X)).hom = (toMop C).obj X ◁ revToMopUnitIso.hom ≫
      (revToMopTensorIso X (𝟙_ (DrinfeldCenter C))).hom ≫ (toMop C).map (ρ_ X).hom :=
  hom_ext <| by
    apply MonoidalOpposite.hom_ext
    change (λ_ ((forget C).obj X)).hom = 𝟙 (𝟙_ C) ▷ (forget C).obj X ≫
      (𝟙 (𝟙_ C ⊗ (forget C).obj X) ≫
        (halfBraiding (𝟙_ (DrinfeldCenter C)) ((forget C).obj X)).hom) ≫
          (ρ_ ((forget C).obj X)).hom
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    erw [Category.id_comp]
    exact congrArg (fun f => (forget C).map f) (braiding_rightUnitor X).symm

/-- The tensorator carries the reversed braiding to the braiding. -/
theorem revToMopTensorIso_braiding (X Y : DrinfeldCenter C) :
    (revToMopTensorIso X Y).hom ≫ (toMop C).map (β_ Y X).inv =
      (β_ ((toMop C).obj X) ((toMop C).obj Y)).hom ≫ (revToMopTensorIso Y X).hom :=
  hom_ext <| by
    apply MonoidalOpposite.hom_ext
    change (𝟙 ((forget C).obj Y ⊗ (forget C).obj X) ≫
        (halfBraiding Y ((forget C).obj X)).hom) ≫ (forget C).map (β_ Y X).inv =
      (halfBraiding X ((forget C).obj Y)).inv ≫ 𝟙 ((forget C).obj X ⊗ (forget C).obj Y) ≫
        (halfBraiding X ((forget C).obj Y)).hom
    rw [Category.id_comp, Category.id_comp, Iso.inv_hom_id]
    exact ((forget C).mapIso (β_ Y X)).hom_inv_id

/-- The monoidal structure of `revToMop C`. -/
def revToMopCore : (revToMop C).CoreMonoidal where
  εIso := revToMopUnitIso
  μIso X Y := revToMopTensorIso (C := C) X Y
  μIso_hom_natural_left f X' := revToMopTensorIso_natural_left (C := C) f X'
  μIso_hom_natural_right X' f := revToMopTensorIso_natural_right (C := C) X' f
  associativity X Y Z := revToMopTensorIso_associativity (C := C) X Y Z
  left_unitality X := revToMopTensorIso_left_unitality (C := C) X
  right_unitality X := revToMopTensorIso_right_unitality (C := C) X

/-- `revToMop C` is monoidal. -/
instance revToMopMonoidal : (revToMop C).Monoidal :=
  revToMopCore.toMonoidal

/-- `revToMop C` is braided. -/
instance revToMopBraided : (revToMop C).Braided where
  braided X Y := revToMopTensorIso_braiding (C := C) X Y

end Braided

end DrinfeldCenter

section Linear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

attribute [local instance] mopPreadditiveStructure mopLinearStructure

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The monoidal opposite of a fusion category is a fusion category. -/
theorem IsFusion.mop [IsFusion k C] : IsFusion k Cᴹᵒᵖ := by
  have := unmopFunctor_additive C
  have := unmopFunctor_linear C k
  refine { IsMultifusion.mop (C := C) k with unit_end := ?_ }
  have h := IsFusion.unit_end (k := k) (C := C)
  constructor
  · intro a b hab
    apply h.1
    have h2 := congrArg (fun f : End (𝟙_ Cᴹᵒᵖ) => (unmopFunctor C).map f) hab
    simp only [Algebra.algebraMap_eq_smul_one] at h2 ⊢
    change (unmopFunctor C).map (a • 𝟙 (𝟙_ Cᴹᵒᵖ)) =
      (unmopFunctor C).map (b • 𝟙 (𝟙_ Cᴹᵒᵖ)) at h2
    rw [(unmopFunctor C).map_smul, (unmopFunctor C).map_smul] at h2
    exact h2
  · intro f
    obtain ⟨a, ha⟩ := h.2 ((unmopFunctor C).map f)
    refine ⟨a, (unmopEquiv C).functor.map_injective ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one] at ha ⊢
    change (unmopFunctor C).map (a • 𝟙 (𝟙_ Cᴹᵒᵖ)) = _
    rw [(unmopFunctor C).map_smul]
    exact ha

end Linear

end TensorCat
