/-
The 2-unitors of the chosen products of module categories and the unit axioms.
-/
import Canon.Lemmas.TensorCat.Suspension.Triangles
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# The monoidal bicategory of semisimple module categories

The three triangle cells form 2-unitors, and the two unit axioms hold because both of their sides
are carried at dense families of pure objects.

## Main definitions

* `TensorCat.Suspension.Products.twoUnitors`: the 2-unitors.
* `TensorCat.Suspension.Products.monoidalBicategory`: semisimple module categories over a braided
  semisimple finite category, with the chosen products, form a monoidal bicategory.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFiniteAbelian k A] [IsSemisimple A]

namespace Products

variable (P : Products.{w, v, u} k A) {W X Y Z X' Y' : SemisimpleModuleCat.{v, u} k A}

section Normal

omit [IsFiniteAbelian k A] [IsSemisimple A] in
theorem tensor_obj : P.tensor.obj (X, Y) = P.obj X Y := rfl

omit [IsFiniteAbelian k A] [IsSemisimple A] in
theorem tensor_map (f : X ⟶ X') (g : Y ⟶ Y') : P.tensor.map (f ×ₘ g) = P.tensorHom f g := rfl

theorem tensorUnit_unit : P.tensorUnit.unit = regular k A := rfl

theorem tensorUnit_lApp : P.tensorUnit.lApp X = P.leftHom X := rfl

theorem tensorUnit_rApp : P.tensorUnit.rApp X = P.rightHom X := rfl

theorem tensorUnit_lNat (f : X ⟶ Y) : P.tensorUnit.lNat f = P.leftNatIso f := rfl

theorem tensorUnit_rNat (f : X ⟶ Y) : P.tensorUnit.rNat f = P.rightNatIso f := rfl

end Normal

variable (f : X ⟶ X') (g : Y ⟶ Y')

set_option maxHeartbeats 2000000 in
theorem leftTriangle_naturality :
    P.assocData.tensorHom (P.assocData.tensorHom (𝟙 P.tensorUnit.unit) f) g ◁
          (P.leftTriangle X' Y').hom ≫
        (P.assocData.tensorNat (P.tensorUnit.lNat f) (idNat g)).hom =
      (pasteNat (P.assocData.assocNat (𝟙 P.tensorUnit.unit) f g)
          (P.tensorUnit.lNat (P.assocData.tensorHom f g))).hom ≫
        (P.leftTriangle X Y).hom ▷ P.assocData.tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_lApp, tensorUnit_lNat]
  refine P.ext₃_left fun x y => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact P.carried_leftTriangle _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact P.carried_leftNatIso _ _
    | with_reducible exact carried_idNat _ _
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight
    | with_reducible apply carried_pasteNat
    | with_reducible apply P.carried_tensorNat

set_option maxHeartbeats 2000000 in
theorem middleTriangle_naturality :
    P.assocData.tensorHom (P.assocData.tensorHom f (𝟙 P.tensorUnit.unit)) g ◁
          (P.middleTriangle X' Y').hom ≫
        (P.assocData.tensorNat (P.tensorUnit.rNat f) (idNat g)).hom =
      (pasteNat (P.assocData.assocNat f (𝟙 P.tensorUnit.unit) g)
          (P.assocData.tensorNat (idNat f) (P.tensorUnit.lNat g))).hom ≫
        (P.middleTriangle X Y).hom ▷ P.assocData.tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp, tensorUnit_lNat, tensorUnit_rNat]
  refine P.ext₃_middle fun x y => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact P.carried_middleTriangle _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact P.carried_leftNatIso _ _
    | with_reducible exact P.carried_rightNatIso _ _
    | with_reducible exact carried_idNat _ _
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight
    | with_reducible apply carried_pasteNat
    | with_reducible apply P.carried_tensorNat

set_option maxHeartbeats 2000000 in
theorem rightTriangle_naturality :
    P.assocData.tensorHom (P.assocData.tensorHom f g) (𝟙 P.tensorUnit.unit) ◁
          (P.rightTriangle X' Y').hom ≫
        (P.tensorUnit.rNat (P.assocData.tensorHom f g)).hom =
      (pasteNat (P.assocData.assocNat f g (𝟙 P.tensorUnit.unit))
          (P.assocData.tensorNat (idNat f) (P.tensorUnit.rNat g))).hom ≫
        (P.rightTriangle X Y).hom ▷ P.assocData.tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_rApp, tensorUnit_rNat]
  refine P.ext₃_right fun x y => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact P.carried_rightTriangle _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact P.carried_rightNatIso _ _
    | with_reducible exact carried_idNat _ _
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight
    | with_reducible apply carried_pasteNat
    | with_reducible apply P.carried_tensorNat

/-- The 2-unitors of the chosen products. -/
def twoUnitors : TwoUnitors P.tensorUnit :=
  TwoUnitors.ofInverse
    (leftApp := fun X Y => P.leftTriangle X Y)
    (left_naturality := fun f g => P.leftTriangle_naturality f g)
    (middleApp := fun X Y => P.middleTriangle X Y)
    (middle_naturality := fun f g => P.middleTriangle_naturality f g)
    (rightApp := fun X Y => P.rightTriangle X Y)
    (right_naturality := fun f g => P.rightTriangle_naturality f g)

omit [IsFiniteAbelian k A] [IsSemisimple A] in
theorem carried_tensorator {a a' a'' b b' b'' : SemisimpleModuleCat.{v, u} k A} (h : a ⟶ a')
    (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'') (x : a.carrier) (y : b.carrier) {x' : a'.carrier}
    {x'' : a''.carrier} {y' : b'.carrier} {y'' : b''.carrier} [Maps h x x'] [Maps h' x' x'']
    [Maps l y y'] [Maps l' y' y''] :
    Carried (F := P.tensorHom h l ≫ P.tensorHom h' l') (G := P.tensorHom (h ≫ h') (l ≫ l'))
      (P.pure x y) (tensorator P.tensor h h' l l').hom :=
  (P.carried_tensorComp h h' l l' x y).inv

/-- Transformations agree once they agree at all `((x ⊠ 1) ⊠ y) ⊠ z`. -/
theorem ext₄_middle {T : SemisimpleModuleCat.{v, u} k A}
    {F G : P.obj (P.obj (P.obj X (regular k A)) Y) Z ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x y z, η.1.app (P.pure (P.pure (P.pure (Y := regular k A) x (𝟙_ A)) y) z) =
      θ.1.app (P.pure (P.pure (P.pure (Y := regular k A) x (𝟙_ A)) y) z)) : η = θ :=
  (P.isDense_boxes (P.isDense_probeMiddle₂ X Y) Multi.isDense_leafProbe).hom_ext fun i =>
    h i.1.1 i.1.2 i.2

/-- Transformations agree once they agree at all `((x ⊠ y) ⊠ 1) ⊠ z`. -/
theorem ext₄_right {T : SemisimpleModuleCat.{v, u} k A}
    {F G : P.obj (P.obj (P.obj X Y) (regular k A)) Z ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x y z, η.1.app (P.pure (P.pure (Y := regular k A) (P.pure x y) (𝟙_ A)) z) =
      θ.1.app (P.pure (P.pure (Y := regular k A) (P.pure x y) (𝟙_ A)) z)) : η = θ :=
  (P.isDense_boxes (P.isDense_probeRight₂ X Y) Multi.isDense_leafProbe).hom_ext fun i =>
    h i.1.1 i.1.2 i.2

set_option maxHeartbeats 8000000 in
theorem unitPrism₂ : P.twoUnitors.UnitPrism₂ P.pentagonator := by
  intro A' C D
  dsimp only [twoUnitors, TwoUnitors.ofInverse_leftApp, TwoUnitors.ofInverse_middleApp,
    TwoUnitors.ofInverse_rightApp, pentagonator, assocData_tensorHom, assocData_tensorObj,
    tensor_map, tensor_obj, assocData_assocApp, assocData_assocNat, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
    bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  refine P.ext₄_middle fun x y z => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact carried_id _ _
    | with_reducible exact carried_refl _ _
    | with_reducible exact P.carried_pentagonCell _ _ _ _
    | with_reducible exact P.carried_leftTriangle _ _
    | with_reducible exact P.carried_middleTriangle _ _
    | with_reducible exact (P.carried_middleTriangle _ _).inv
    | with_reducible exact P.carried_rightTriangle _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact (P.carried_assocNatIso _ _ _ _ _ _).inv
    | with_reducible exact carried_associator _ _ _ _
    | with_reducible exact carried_associator_inv _ _ _ _
    | with_reducible exact carried_leftUnitor _ _
    | with_reducible exact carried_leftUnitor_inv _ _
    | with_reducible exact carried_rightUnitor _ _
    | with_reducible exact carried_rightUnitor_inv _ _
    | with_reducible exact P.carried_tensorIdIso _ _
    | with_reducible exact P.carried_tensorator _ _ _ _ _ _
    | with_reducible exact (P.carried_tensorator _ _ _ _ _ _).inv
    | with_reducible apply P.carried_tensorHomIso
    | with_reducible apply Carried.whiskerLeftIso
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight
    | with_reducible apply Carried.symm
    | with_reducible apply Carried.inv

set_option maxHeartbeats 8000000 in
theorem unitPrism₃ : P.twoUnitors.UnitPrism₃ P.pentagonator := by
  intro A₁ A₂ D
  dsimp only [twoUnitors, TwoUnitors.ofInverse_leftApp, TwoUnitors.ofInverse_middleApp,
    TwoUnitors.ofInverse_rightApp, pentagonator, assocData_tensorHom, assocData_tensorObj,
    tensor_map, tensor_obj, assocData_assocApp, assocData_assocNat, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
    bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  refine P.ext₄_right fun x y z => Carried.eq ?_ ?_
  all_goals repeat' first
    | with_reducible exact carried_id _ _
    | with_reducible exact carried_refl _ _
    | with_reducible exact P.carried_pentagonCell _ _ _ _
    | with_reducible exact P.carried_leftTriangle _ _
    | with_reducible exact P.carried_middleTriangle _ _
    | with_reducible exact (P.carried_middleTriangle _ _).inv
    | with_reducible exact P.carried_rightTriangle _ _
    | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
    | with_reducible exact (P.carried_assocNatIso _ _ _ _ _ _).inv
    | with_reducible exact carried_associator _ _ _ _
    | with_reducible exact carried_associator_inv _ _ _ _
    | with_reducible exact carried_leftUnitor _ _
    | with_reducible exact carried_leftUnitor_inv _ _
    | with_reducible exact carried_rightUnitor _ _
    | with_reducible exact carried_rightUnitor_inv _ _
    | with_reducible exact P.carried_tensorIdIso _ _
    | with_reducible exact P.carried_tensorator _ _ _ _ _ _
    | with_reducible exact (P.carried_tensorator _ _ _ _ _ _).inv
    | with_reducible apply P.carried_tensorHomIso
    | with_reducible apply Carried.whiskerLeftIso
    | with_reducible apply Carried.comp
    | with_reducible apply Carried.whiskerLeft
    | with_reducible apply Carried.whiskerRight
    | with_reducible apply Carried.symm
    | with_reducible apply Carried.inv

/-- Semisimple module categories with the chosen products form a monoidal bicategory. -/
def monoidalBicategory : MonoidalBicategory (SemisimpleModuleCat.{v, u} k A) where
  toTensorAssociator := P.assocData
  pentagonator := P.pentagonator
  associahedron := P.pentagonator_associahedron
  tensorUnit := P.tensorUnit
  twoUnitors := P.twoUnitors
  unitPrism₂ := P.unitPrism₂
  unitPrism₃ := P.unitPrism₃

end Products

end TensorCat.Suspension

end
