/-
A finite tensor category is its own Deligne tensor product with the category of
finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.Dual.VectTensoratorLaws
import Canon.TensorCat.TC.Product

/-!
# The unit presentations of a finite tensor category

The category `Vect` of finite-dimensional vector spaces is the unit for the Deligne tensor
product of finite tensor categories: every finite tensor category `C` is presented as
`C ⊠ Vect` and as `Vect ⊠ C`, by presentations that are the ones given by the unit
constraints of the product.

* `TensorCat.vectTensoringCoreMonoidal`, `TensorCat.vectTensoringFlipCoreMonoidal`: a
  tensoring `T : C × Vect → C` with a natural isomorphism `T (c, k) ≅ c`, and the same
  functor with its variables exchanged, are monoidal for the componentwise tensor product.
* `TensorCat.FinTensorCat.rightUnitProduct`, `TensorCat.FinTensorCat.leftUnitProduct`: the
  presentations of `C` as `C ⊠ Vect` and as `Vect ⊠ C`.
* `TensorCat.FinTensorCat.exists_product_isRightUnit`,
  `TensorCat.FinTensorCat.exists_product_isLeftUnit`: they are unit presentations.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

section Curry

universe v u

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A Deligne tensor product, uncurried to a functor on the product category and curried
again, is a Deligne tensor product. -/
theorem isDeligneTensorProduct_curry_uncurry {T : M ⥤ N ⥤ P}
    (h : IsDeligneTensorProduct k T) :
    IsDeligneTensorProduct k (Functor.curry.obj (Functor.uncurry.obj T)) := by
  rw [Functor.curry_obj_uncurry_obj]
  exact h

end Curry

section Monoidal

variable {k : Type w} [Field k]
variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
variable {T : C ⥤ FGModuleCat.{w} k ⥤ C} (hT : IsRightExactBilinear k T)
variable (hC : IsRightExactBilinear k (curriedTensor C))
variable (p : ∀ c : C, (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ≅ c)
variable (hp : ∀ {c c' : C} (f : c ⟶ c'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p c').hom = (p c).hom ≫ f)

/-- A tensoring `T : C × Vect → C` by vector spaces, right exact and linear in each variable,
with a natural isomorphism `p c : T (c, k) ≅ c`, is monoidal for the componentwise tensor
product of `C × Vect`: the tensorator is `vectTensorator` and the unit is the inverse of `p`
at the unit object. -/
noncomputable def vectTensoringCoreMonoidal : (Functor.uncurry.obj T).CoreMonoidal where
  εIso := (p (𝟙_ C)).symm
  μIso X Y := asIso (vectTensorator hT hC p X.1 Y.1 X.2 Y.2)
  μIso_hom_natural_left {X Y} f X' := by
    change ((T.map f.1).app X.2 ≫ (T.obj Y.1).map f.2) ▷ (T.obj X'.1).obj X'.2 ≫
        vectTensorator hT hC p Y.1 X'.1 Y.2 X'.2 =
      vectTensorator hT hC p X.1 X'.1 X.2 X'.2 ≫
        (T.map (f.1 ▷ X'.1)).app (X.2 ⊗ X'.2) ≫ (T.obj (Y.1 ⊗ X'.1)).map (f.2 ▷ X'.2)
    rw [comp_whiskerRight, Category.assoc, vectTensorator_naturality_left,
      vectTensorator_naturality_obj_left_assoc hT hC p hp]
  μIso_hom_natural_right {X Y} X' f := by
    change (T.obj X'.1).obj X'.2 ◁ ((T.map f.1).app X.2 ≫ (T.obj Y.1).map f.2) ≫
        vectTensorator hT hC p X'.1 Y.1 X'.2 Y.2 =
      vectTensorator hT hC p X'.1 X.1 X'.2 X.2 ≫
        (T.map (X'.1 ◁ f.1)).app (X'.2 ⊗ X.2) ≫ (T.obj (X'.1 ⊗ Y.1)).map (X'.2 ◁ f.2)
    rw [whiskerLeft_comp, Category.assoc, vectTensorator_naturality_right,
      vectTensorator_naturality_obj_right_assoc hT hC p hp]
  associativity X Y Z := vectTensorator_associativity hT hC p hp X.1 Y.1 Z.1 X.2 Y.2 Z.2
  left_unitality X := vectTensorator_left_unitality hT hC p hp X.1 X.2
  right_unitality X := vectTensorator_right_unitality hT hC p hp X.1 X.2

/-- A tensoring by vector spaces with its variables exchanged, `(V, c) ↦ T (c, V)`, is
monoidal for the componentwise tensor product of `Vect × C`, with the same tensorator and
unit as `vectTensoringCoreMonoidal`. -/
noncomputable def vectTensoringFlipCoreMonoidal :
    (Functor.uncurry.obj T.flip).CoreMonoidal where
  εIso := (p (𝟙_ C)).symm
  μIso X Y := asIso (vectTensorator hT hC p X.2 Y.2 X.1 Y.1)
  μIso_hom_natural_left {X Y} f X' := by
    change ((T.obj X.2).map f.1 ≫ (T.map f.2).app Y.1) ▷ (T.obj X'.2).obj X'.1 ≫
        vectTensorator hT hC p Y.2 X'.2 Y.1 X'.1 =
      vectTensorator hT hC p X.2 X'.2 X.1 X'.1 ≫
        (T.obj (X.2 ⊗ X'.2)).map (f.1 ▷ X'.1) ≫ (T.map (f.2 ▷ X'.2)).app (Y.1 ⊗ X'.1)
    rw [comp_whiskerRight, Category.assoc, vectTensorator_naturality_obj_left hT hC p hp,
      vectTensorator_naturality_left_assoc]
  μIso_hom_natural_right {X Y} X' f := by
    change (T.obj X'.2).obj X'.1 ◁ ((T.obj X.2).map f.1 ≫ (T.map f.2).app Y.1) ≫
        vectTensorator hT hC p X'.2 Y.2 X'.1 Y.1 =
      vectTensorator hT hC p X'.2 X.2 X'.1 X.1 ≫
        (T.obj (X'.2 ⊗ X.2)).map (X'.1 ◁ f.1) ≫ (T.map (X'.2 ◁ f.2)).app (X'.1 ⊗ Y.1)
    rw [whiskerLeft_comp, Category.assoc, vectTensorator_naturality_obj_right hT hC p hp,
      vectTensorator_naturality_right_assoc]
  associativity X Y Z := by
    change vectTensorator hT hC p X.2 Y.2 X.1 Y.1 ▷ (T.obj Z.2).obj Z.1 ≫
        vectTensorator hT hC p (X.2 ⊗ Y.2) Z.2 (X.1 ⊗ Y.1) Z.1 ≫
          (T.obj ((X.2 ⊗ Y.2) ⊗ Z.2)).map (α_ X.1 Y.1 Z.1).hom ≫
            (T.map (α_ X.2 Y.2 Z.2).hom).app (X.1 ⊗ Y.1 ⊗ Z.1) =
      (α_ ((T.obj X.2).obj X.1) ((T.obj Y.2).obj Y.1) ((T.obj Z.2).obj Z.1)).hom ≫
        (T.obj X.2).obj X.1 ◁ vectTensorator hT hC p Y.2 Z.2 Y.1 Z.1 ≫
          vectTensorator hT hC p X.2 (Y.2 ⊗ Z.2) X.1 (Y.1 ⊗ Z.1)
    rw [NatTrans.naturality]
    exact vectTensorator_associativity hT hC p hp X.2 Y.2 Z.2 X.1 Y.1 Z.1
  left_unitality X := by
    change (λ_ ((T.obj X.2).obj X.1)).hom =
      (p (𝟙_ C)).inv ▷ (T.obj X.2).obj X.1 ≫
        vectTensorator hT hC p (𝟙_ C) X.2 (𝟙_ (FGModuleCat.{w} k)) X.1 ≫
          (T.obj (𝟙_ C ⊗ X.2)).map (λ_ X.1).hom ≫ (T.map (λ_ X.2).hom).app X.1
    rw [NatTrans.naturality]
    exact vectTensorator_left_unitality hT hC p hp X.2 X.1
  right_unitality X := by
    change (ρ_ ((T.obj X.2).obj X.1)).hom =
      (T.obj X.2).obj X.1 ◁ (p (𝟙_ C)).inv ≫
        vectTensorator hT hC p X.2 (𝟙_ C) X.1 (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.obj (X.2 ⊗ 𝟙_ C)).map (ρ_ X.1).hom ≫ (T.map (ρ_ X.2).hom).app X.1
    rw [NatTrans.naturality]
    exact vectTensorator_right_unitality hT hC p hp X.2 X.1

end Monoidal

section FinTensorCat

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

namespace FinTensorCat

open Functor.LaxMonoidal

/-- A tensoring of a finite tensor category `C` by finite-dimensional vector spaces: a
functor `C × Vect → C`, right exact and linear in each variable, which at the
one-dimensional space is isomorphic to the identity of `C`. -/
noncomputable def vectTensoring : C.carrier ⥤ FGModuleCat.{w} k ⥤ C.carrier :=
  (IsFiniteAbelian.exists_vectTensoring k C.carrier).choose

/-- The tensoring of a finite tensor category by vector spaces is right exact and linear in
each variable. -/
theorem isRightExactBilinear_vectTensoring : IsRightExactBilinear k C.vectTensoring :=
  (IsFiniteAbelian.exists_vectTensoring k C.carrier).choose_spec.1

/-- The isomorphism of the tensoring with the one-dimensional space, `c ↦ T (c, k)`, with
the identity functor of `C`. -/
noncomputable def vectTensoringUnitIso :
    C.vectTensoring.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 C.carrier :=
  (IsFiniteAbelian.exists_vectTensoring k C.carrier).choose_spec.2.some

/-- The isomorphism `T (c, k) ≅ c` of the tensoring of `C` by vector spaces. -/
noncomputable def vectTensoringUnit (c : C.carrier) :
    (C.vectTensoring.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ≅ c :=
  C.vectTensoringUnitIso.app c

/-- The isomorphisms `T (c, k) ≅ c` are natural in `c`. -/
theorem vectTensoringUnit_naturality {c c' : C.carrier} (f : c ⟶ c') :
    (C.vectTensoring.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (C.vectTensoringUnit c').hom =
      (C.vectTensoringUnit c).hom ≫ f :=
  C.vectTensoringUnitIso.hom.naturality f

/-- The tensoring by vector spaces presents a finite tensor category `C` as the Deligne
tensor product `C ⊠ Vect`. -/
noncomputable def rightUnitProduct : Product C (vect k) C where
  functor := Functor.uncurry.obj C.vectTensoring
  monoidal := (vectTensoringCoreMonoidal C.isRightExactBilinear_vectTensoring
    C.tensor_bilinear C.vectTensoringUnit C.vectTensoringUnit_naturality).toMonoidal
  isDeligneTensorProduct := isDeligneTensorProduct_curry_uncurry
    (isDeligneTensorProduct_of_unitIso C.vectTensoringUnitIso
      C.isRightExactBilinear_vectTensoring C.isFiniteAbelian.abelian)

/-- The tensoring by vector spaces, with its variables exchanged, presents a finite tensor
category `C` as the Deligne tensor product `Vect ⊠ C`. -/
noncomputable def leftUnitProduct : Product (vect k) C C where
  functor := Functor.uncurry.obj C.vectTensoring.flip
  monoidal := (vectTensoringFlipCoreMonoidal C.isRightExactBilinear_vectTensoring
    C.tensor_bilinear C.vectTensoringUnit C.vectTensoringUnit_naturality).toMonoidal
  isDeligneTensorProduct := isDeligneTensorProduct_curry_uncurry
    (isDeligneTensorProduct_of_unitIso C.vectTensoringUnitIso
      C.isRightExactBilinear_vectTensoring C.isFiniteAbelian.abelian).flip

/-- The presentation of `C` as `C ⊠ Vect` by the tensoring by vector spaces is a right unit
presentation, through the isomorphisms `T (c, k) ≅ c`. -/
theorem rightUnitProduct_isRightUnit : C.rightUnitProduct.IsRightUnit := by
  refine ⟨C.vectTensoringUnit, fun {c c'} f => ?_, fun c c' => ?_, ?_⟩
  · change ((C.vectTensoring.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫
        (C.vectTensoring.obj c').map (𝟙 (𝟙_ (FGModuleCat.{w} k)))) ≫
          (C.vectTensoringUnit c').hom = (C.vectTensoringUnit c).hom ≫ f
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact C.vectTensoringUnit_naturality f
  · change vectTensorator C.isRightExactBilinear_vectTensoring C.tensor_bilinear
          C.vectTensoringUnit c c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
        ((C.vectTensoring.map (𝟙 (c ⊗ c'))).app
            (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫
          (C.vectTensoring.obj (c ⊗ c')).map (λ_ (𝟙_ (FGModuleCat.{w} k))).hom) ≫
          (C.vectTensoringUnit (c ⊗ c')).hom =
      (C.vectTensoringUnit c).hom ⊗ₘ (C.vectTensoringUnit c').hom
    rw [vectTensorator_unit, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  · exact (C.vectTensoringUnit (𝟙_ C.carrier)).inv_hom_id

/-- The presentation of `C` as `Vect ⊠ C` by the tensoring by vector spaces is a left unit
presentation, through the isomorphisms `T (c, k) ≅ c`. -/
theorem leftUnitProduct_isLeftUnit : C.leftUnitProduct.IsLeftUnit := by
  refine ⟨C.vectTensoringUnit, fun {c c'} f => ?_, fun c c' => ?_, ?_⟩
  · change ((C.vectTensoring.obj c).map (𝟙 (𝟙_ (FGModuleCat.{w} k))) ≫
        (C.vectTensoring.map f).app (𝟙_ (FGModuleCat.{w} k))) ≫
          (C.vectTensoringUnit c').hom = (C.vectTensoringUnit c).hom ≫ f
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact C.vectTensoringUnit_naturality f
  · change vectTensorator C.isRightExactBilinear_vectTensoring C.tensor_bilinear
          C.vectTensoringUnit c c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
        ((C.vectTensoring.obj (c ⊗ c')).map (λ_ (𝟙_ (FGModuleCat.{w} k))).hom ≫
          (C.vectTensoring.map (𝟙 (c ⊗ c'))).app (𝟙_ (FGModuleCat.{w} k))) ≫
          (C.vectTensoringUnit (c ⊗ c')).hom =
      (C.vectTensoringUnit c).hom ⊗ₘ (C.vectTensoringUnit c').hom
    rw [vectTensorator_unit, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
      Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  · exact (C.vectTensoringUnit (𝟙_ C.carrier)).inv_hom_id

/-- Every finite tensor category `C` has a right unit presentation as `C ⊠ Vect`. -/
theorem exists_product_isRightUnit : ∃ U : Product C (vect k) C, U.IsRightUnit :=
  ⟨C.rightUnitProduct, C.rightUnitProduct_isRightUnit⟩

/-- Every finite tensor category `C` has a left unit presentation as `Vect ⊠ C`. -/
theorem exists_product_isLeftUnit : ∃ U : Product (vect k) C C, U.IsLeftUnit :=
  ⟨C.leftUnitProduct, C.leftUnitProduct_isLeftUnit⟩

end FinTensorCat

end FinTensorCat

end TensorCat
