import Canon.Other.Proofs.Category.Fusion.Pivotalization.Dual
import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Tensor
import Canon.Other.Proofs.Lemmas.Category.Fusion.FourthDualIso

/-!
# The pivotal structure of the pivotalization

The pivotalization of a fusion category is a right rigid monoidal category with the tensor product
and duals of `C`, and the isomorphisms carried by its objects are a pivotal structure on it.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

namespace Pivotalization

/-- An isomorphism of underlying objects commuting with the structures is an isomorphism. -/
@[simps]
def isoMk {X Y : Pivotalization k C} (e : X.obj ≅ Y.obj)
    (h : e.hom ≫ Y.iso.hom = X.iso.hom ≫ (e.homᘁ)ᘁ) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi e.hom, ← Category.assoc, e.hom_inv_id, Category.id_comp, reassoc_of% h,
      ← comp_rightAdjointMate, ← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id,
      rightAdjointMate_id, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- A tensor product of square roots of the isomorphism with the fourth dual is one. -/
theorem tensor_iso_comp (X Y : Pivotalization k C) :
    ((X.iso ⊗ᵢ Y.iso) ≪≫ (doubleDualTensorIso X.obj Y.obj).symm).hom ≫
        ((((X.iso ⊗ᵢ Y.iso) ≪≫ (doubleDualTensorIso X.obj Y.obj).symm).hom)ᘁ)ᘁ =
      (fourthDualComponent k (X.obj ⊗ Y.obj)).hom := by
  have : IsIso (((doubleDualTensorIso X.obj Y.obj).homᘁ)ᘁ) :=
    (rightDualMapIso (rightDualMapIso (doubleDualTensorIso X.obj Y.obj))).isIso_hom
  rw [← cancel_mono (((doubleDualTensorIso X.obj Y.obj).homᘁ)ᘁ),
    ← cancel_mono (doubleDualTensorIso ((X.obj)ᘁ)ᘁ ((Y.obj)ᘁ)ᘁ).hom, Category.assoc
      (fourthDualComponent k (X.obj ⊗ Y.obj)).hom, fourthDualComponent_tensor,
    ← X.iso_comp_component, ← Y.iso_comp_component,
    ← tensorHom_comp_tensorHom]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, comp_rightAdjointMate, Category.assoc]
  congr 1
  have key : (((doubleDualTensorIso X.obj Y.obj).invᘁ)ᘁ) ≫
      (((doubleDualTensorIso X.obj Y.obj).homᘁ)ᘁ) = 𝟙 _ := by
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
      rightAdjointMate_id]
  rw [reassoc_of% key, doubleDualTensorIso_naturality, Iso.inv_hom_id_assoc]

theorem tensorHom_comm {X X' Y Y' : Pivotalization k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.hom ⊗ₘ g.hom) ≫ (X'.iso.hom ⊗ₘ Y'.iso.hom) ≫ (doubleDualTensorIso X'.obj Y'.obj).inv =
      ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ (doubleDualTensorIso X.obj Y.obj).inv) ≫
        (((f.hom ⊗ₘ g.hom))ᘁ)ᘁ := by
  rw [← cancel_mono (doubleDualTensorIso X'.obj Y'.obj).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom, f.comm,
    g.comm, doubleDualTensorIso_naturality, Iso.inv_hom_id_assoc]

theorem associator_comm (X Y Z : Pivotalization k C) :
    (α_ X.obj Y.obj Z.obj).hom ≫
        (X.iso.hom ⊗ₘ ((Y.iso.hom ⊗ₘ Z.iso.hom) ≫ (doubleDualTensorIso Y.obj Z.obj).inv)) ≫
          (doubleDualTensorIso X.obj (Y.obj ⊗ Z.obj)).inv =
      ((((X.iso.hom ⊗ₘ Y.iso.hom) ≫ (doubleDualTensorIso X.obj Y.obj).inv) ⊗ₘ Z.iso.hom) ≫
          (doubleDualTensorIso (X.obj ⊗ Y.obj) Z.obj).inv) ≫
        ((α_ X.obj Y.obj Z.obj).homᘁ)ᘁ := by
  rw [← cancel_mono (doubleDualTensorIso X.obj (Y.obj ⊗ Z.obj)).hom,
    ← cancel_mono ((((X.obj)ᘁ)ᘁ : C) ◁ (doubleDualTensorIso Y.obj Z.obj).hom)]
  simp only [Category.assoc, doubleDualTensorIso_associativity]
  simp [tensorHom_def, whisker_exchange_assoc]

theorem leftUnitor_comm (X : Pivotalization k C) :
    (λ_ X.obj).hom ≫ X.iso.hom =
      (((unitDoubleDualIso (C := C)).inv ⊗ₘ X.iso.hom) ≫
        (doubleDualTensorIso (𝟙_ C) X.obj).inv) ≫ ((λ_ X.obj).homᘁ)ᘁ := by
  rw [← doubleDualTensorIso_leftUnitality]
  simp [tensorHom_def']

theorem rightUnitor_comm (X : Pivotalization k C) :
    (ρ_ X.obj).hom ≫ X.iso.hom =
      ((X.iso.hom ⊗ₘ (unitDoubleDualIso (C := C)).inv) ≫
        (doubleDualTensorIso X.obj (𝟙_ C)).inv) ≫ ((ρ_ X.obj).homᘁ)ᘁ := by
  rw [← doubleDualTensorIso_rightUnitality]
  simp [tensorHom_def]

/-- The tensor product carries the tensor product of the isomorphisms and the unit the comparison
with its double dual; morphisms, associator and unitors are those of `C`. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct
    (Pivotalization k C) where
  tensorObj X Y :=
    ⟨X.obj ⊗ Y.obj, (X.iso ⊗ᵢ Y.iso) ≪≫ (doubleDualTensorIso X.obj Y.obj).symm,
      tensor_iso_comp X Y⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, tensorHom_comm f g⟩
  whiskerLeft X _ _ f := ⟨𝟙 X.obj ⊗ₘ f.hom, tensorHom_comm (𝟙 X) f⟩
  whiskerRight f Y := ⟨f.hom ⊗ₘ 𝟙 Y.obj, tensorHom_comm f (𝟙 Y)⟩
  tensorUnit := ⟨𝟙_ C, (unitDoubleDualIso (C := C)).symm, fourthDualComponent_unit k⟩
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (associator_comm X Y Z)
  leftUnitor X := isoMk (λ_ X.obj) (leftUnitor_comm X)
  rightUnitor X := isoMk (ρ_ X.obj) (rightUnitor_comm X)

@[simp]
theorem tensor_obj (X Y : Pivotalization k C) : (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

@[simp]
theorem tensorUnit_obj : (𝟙_ (Pivotalization k C)).obj = 𝟙_ C :=
  rfl

@[simp]
theorem tensor_hom {X X' Y Y' : Pivotalization k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  rfl

@[simp]
theorem whiskerLeft_hom (X : Pivotalization k C) {Y Y' : Pivotalization k C} (f : Y ⟶ Y') :
    (X ◁ f).hom = X.obj ◁ f.hom :=
  id_tensorHom X.obj f.hom

@[simp]
theorem whiskerRight_hom {X X' : Pivotalization k C} (f : X ⟶ X') (Y : Pivotalization k C) :
    (f ▷ Y).hom = f.hom ▷ Y.obj :=
  tensorHom_id f.hom Y.obj

@[simp]
theorem associator_hom_hom (X Y Z : Pivotalization k C) :
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom :=
  rfl

@[simp]
theorem associator_inv_hom (X Y Z : Pivotalization k C) :
    (α_ X Y Z).inv.hom = (α_ X.obj Y.obj Z.obj).inv :=
  rfl

@[simp]
theorem leftUnitor_hom_hom (X : Pivotalization k C) : (λ_ X).hom.hom = (λ_ X.obj).hom :=
  rfl

@[simp]
theorem leftUnitor_inv_hom (X : Pivotalization k C) : (λ_ X).inv.hom = (λ_ X.obj).inv :=
  rfl

@[simp]
theorem rightUnitor_hom_hom (X : Pivotalization k C) : (ρ_ X).hom.hom = (ρ_ X.obj).hom :=
  rfl

@[simp]
theorem rightUnitor_inv_hom (X : Pivotalization k C) : (ρ_ X).inv.hom = (ρ_ X.obj).inv :=
  rfl

/-- The monoidal structure of the pivotalization.

-/
noncomputable instance instMonoidalCategory : MonoidalCategory (Pivotalization k C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => hom_ext (by simp))
    (id_tensorHom := fun X _ _ f => hom_ext (by simp))
    (tensorHom_id := fun f Y => hom_ext (by simp))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext (by simp))
    (associator_naturality := fun f₁ f₂ f₃ => hom_ext (by simp))
    (leftUnitor_naturality := fun f => hom_ext (by simp))
    (rightUnitor_naturality := fun f => hom_ext (by simp))
    (pentagon := fun W X Y Z => hom_ext (by simp))
    (triangle := fun X Y => hom_ext (by simp))

/-- The coevaluation of `C` is a morphism to the tensor product with the dual. -/
theorem coevaluation_comm (X : Pivotalization k C) :
    η_ X.obj (X.obj)ᘁ ≫ (X ⊗ dualObj X).iso.hom =
      (𝟙_ (Pivotalization k C)).iso.hom ≫ ((η_ X.obj (X.obj)ᘁ)ᘁ)ᘁ := by
  change η_ X.obj (X.obj)ᘁ ≫ (X.iso.hom ⊗ₘ X.iso.invᘁ) ≫
    (doubleDualTensorIso X.obj (X.obj)ᘁ).inv =
      (unitDoubleDualIso (C := C)).inv ≫ ((η_ X.obj (X.obj)ᘁ)ᘁ)ᘁ
  rw [← cancel_mono (doubleDualTensorIso X.obj (X.obj)ᘁ).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, doubleDual_coevaluation,
    Iso.inv_hom_id_assoc, tensorHom_def']
  rw [coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

/-- The evaluation of `C` is a morphism from the tensor product with the dual. -/
theorem evaluation_comm (X : Pivotalization k C) :
    ε_ X.obj (X.obj)ᘁ ≫ (𝟙_ (Pivotalization k C)).iso.hom =
      (dualObj X ⊗ X).iso.hom ≫ ((ε_ X.obj (X.obj)ᘁ)ᘁ)ᘁ := by
  change ε_ X.obj (X.obj)ᘁ ≫ (unitDoubleDualIso (C := C)).inv =
    ((X.iso.invᘁ ⊗ₘ X.iso.hom) ≫ (doubleDualTensorIso (X.obj)ᘁ X.obj).inv) ≫
      ((ε_ X.obj (X.obj)ᘁ)ᘁ)ᘁ
  rw [← cancel_mono (unitDoubleDualIso (C := C)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, doubleDual_evaluation,
    tensorHom_def']
  rw [rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Right duals in the pivotalization: the dual of `(V, ψ)` is `V` dualised with the transposed
inverse of `ψ`, and the evaluation and coevaluation are those of `C`.

-/
noncomputable instance instRightRigidCategory : RightRigidCategory (Pivotalization k C) where
  rightDual X :=
    { rightDual := dualObj X
      exact :=
        { coevaluation' := ⟨η_ X.obj (X.obj)ᘁ, coevaluation_comm X⟩
          evaluation' := ⟨ε_ X.obj (X.obj)ᘁ, evaluation_comm X⟩
          coevaluation_evaluation' := hom_ext (by
            simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom]
            exact coevaluation_evaluation X.obj (X.obj)ᘁ)
          evaluation_coevaluation' := hom_ext (by
            simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom]
            exact evaluation_coevaluation X.obj (X.obj)ᘁ) } }

@[simp]
theorem rightDual_obj (X : Pivotalization k C) : (Xᘁ : Pivotalization k C).obj = (X.obj)ᘁ :=
  rfl

@[simp]
theorem coevaluation_hom (X : Pivotalization k C) :
    (η_ X (Xᘁ : Pivotalization k C)).hom = η_ X.obj (X.obj)ᘁ :=
  rfl

@[simp]
theorem evaluation_hom (X : Pivotalization k C) :
    (ε_ X (Xᘁ : Pivotalization k C)).hom = ε_ X.obj (X.obj)ᘁ :=
  rfl

@[simp]
theorem rightAdjointMate_hom {X Y : Pivotalization k C} (f : X ⟶ Y) : (fᘁ).hom = (f.hom)ᘁ := by
  simp only [rightAdjointMate, comp_hom, whiskerLeft_hom, whiskerRight_hom, associator_inv_hom,
    coevaluation_hom, evaluation_hom, rightUnitor_inv_hom, leftUnitor_hom_hom]
  rfl

@[simp]
theorem rightDualTensorIso_hom_hom (X Y : Pivotalization k C) :
    (rightDualTensorIso X Y).hom.hom = (rightDualTensorIso X.obj Y.obj).hom := by
  let : ExactPairing (X.obj ⊗ Y.obj) ((Y.obj)ᘁ ⊗ (X.obj)ᘁ) := ExactPairing.tensor
  apply hom_rightDual_ext (X := X.obj ⊗ Y.obj) (Y := (Y.obj)ᘁ ⊗ (X.obj)ᘁ)
  refine Eq.trans ?_ (rightDualTensorIso_hom_comp_evaluation X.obj Y.obj).symm
  have h := congrArg (fun f => f.hom) (rightDualTensorIso_hom_comp_evaluation X Y)
  simp [ExactPairing.tensor_evaluation, monoidalComp] at h ⊢
  refine Eq.trans ?_ h
  monoidal

@[simp]
theorem rightDualTensorIso_inv_hom (X Y : Pivotalization k C) :
    (rightDualTensorIso X Y).inv.hom = (rightDualTensorIso X.obj Y.obj).inv := by
  have h := congrArg (fun f => f.hom) (rightDualTensorIso X Y).hom_inv_id
  simp only [comp_hom, id_hom, rightDualTensorIso_hom_hom] at h
  exact (Iso.hom_comp_eq_id (rightDualTensorIso X.obj Y.obj)).1 h

@[simp]
theorem doubleDualTensorIso_hom_hom (X Y : Pivotalization k C) :
    (doubleDualTensorIso X Y).hom.hom = (doubleDualTensorIso X.obj Y.obj).hom := by
  simp [doubleDualTensorIso, rightDualMapIso]

/-- The isomorphism of a tensor product, compared with the tensor product of the double duals, is
the tensor product of the isomorphisms. -/
theorem iso_tensor_comp_doubleDual (X Y : Pivotalization k C) :
    (X ⊗ Y).iso.hom ≫ (doubleDualTensorIso X Y).hom.hom = X.iso.hom ⊗ₘ Y.iso.hom := by
  change ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ (doubleDualTensorIso X.obj Y.obj).inv) ≫ _ = _
  rw [doubleDualTensorIso_hom_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The canonical pivotal structure of the pivotalization: at `(V, ψ)` it is `ψ` itself.

-/
noncomputable instance instPivotalCategory : PivotalCategory (Pivotalization k C) where
  pivotalIso X := isoMk X.iso rfl
  pivotalIso_naturality f := hom_ext (by
    simp only [comp_hom, rightAdjointMate_hom]
    exact f.comm)
  pivotalIso_tensor X Y := hom_ext (iso_tensor_comp_doubleDual X Y)

end Pivotalization

end Canon
