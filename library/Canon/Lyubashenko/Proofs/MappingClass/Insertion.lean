/-
Inserting an element of a quotient of the coend between the two strands of a leg.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.LegFamily

/-!
# Insertion

The product of the coend puts a second leg between the two strands of a first one:
`X ⊗ (A ⊗ A∨) ⊗ X∨` is read as the leg of `X ⊗ A`. This descends to `X ⊗ F ⊗ X∨ ⟶ F`, so an
element `v` of the coend gives an endomorphism `insert v = v ·` which is also `· v`.

## Main results

* `Lyubashenko.MappingClass.leg_insertMap`: the value on a second leg.
* `Lyubashenko.MappingClass.leg_insert`: inserting an element, on a leg.
* `Lyubashenko.MappingClass.insert_eq_left`: elements are central.
* `Lyubashenko.MappingClass.insertMap_comp_insert`: insertion inside and outside agree.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The leg of `X ⊗ A`, with the strands of `A` between those of `X`. -/
def nest (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (X A : C) : (X ⊗ (A ⊗ (ᘁA : C))) ⊗ (ᘁX : C) ⟶ F :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ (leftDualTensorIso X A).inv ≫ i (X ⊗ A)

variable [BraidedCategory C] {m : F ⊗ F ⟶ F}

/-- The product, as insertion between the strands of a leg. -/
def insertMap (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (m : F ⊗ F ⟶ F) (X : C) :
    (X ⊗ F) ⊗ (ᘁX : C) ⟶ F :=
  (β_ F X).inv ▷ (ᘁX : C) ≫ (α_ F X (ᘁX : C)).hom ≫ F ◁ i X ≫ m

/-- Multiplication by an element. -/
def insert (m : F ⊗ F ⟶ F) (v : 𝟙_ C ⟶ F) : F ⟶ F :=
  (ρ_ F).inv ≫ F ◁ v ≫ m

variable (hi : IsLegFamily i) (hm : IsLegMul i m)
include hm

/-- The value on a second leg. -/
theorem leg_insertMap (X A : C) :
    (X ◁ i A) ▷ (ᘁX : C) ≫ insertMap i m X = nest i X A := by
  calc (X ◁ i A) ▷ (ᘁX : C) ≫ insertMap i m X
      = (β_ (A ⊗ (ᘁA : C)) X).inv ▷ (ᘁX : C) ≫ ((i A ▷ X) ▷ (ᘁX : C) ≫ (α_ F X (ᘁX : C)).hom) ≫
          F ◁ i X ≫ m := by
        rw [insertMap, ← comp_whiskerRight_assoc, braiding_inv_naturality_right,
          comp_whiskerRight_assoc, Category.assoc]
    _ = (β_ (A ⊗ (ᘁA : C)) X).inv ▷ (ᘁX : C) ≫ (α_ (A ⊗ (ᘁA : C)) X (ᘁX : C)).hom ≫
          (i A ⊗ₘ i X) ≫ m := by
        rw [associator_naturality_left, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
    _ = _ := by
        rw [hm.right, dualCoendBraidML]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, nest,
          monoidalComp]
        monoidal

include hi

/-- The product as insertion on the other side. -/
theorem insertMap_eq (X : C) :
    insertMap i m X = (α_ X F (ᘁX : C)).hom ≫ X ◁ (β_ (ᘁX : C) F).inv ≫
      (α_ X (ᘁX : C) F).inv ≫ i X ▷ F ≫ m := by
  refine hi.middle_hom_ext fun A => ?_
  rw [leg_insertMap hm]
  calc nest i X A
      = (α_ X _ (ᘁX : C)).hom ≫ X ◁ (β_ (ᘁX : C) _).inv ≫
          (α_ X (ᘁX : C) _).inv ≫ (i X ⊗ₘ i A) ≫ m := by
        rw [hm.left, dualCoendBraidLM]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, nest,
          monoidalComp]
        monoidal
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def', associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_inv_naturality_left,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          Category.assoc]

/-- Inserting an element, on a leg. -/
theorem leg_insert (v : 𝟙_ C ⟶ F) (X : C) :
    i X ≫ insert m v = ((ρ_ X).inv ≫ X ◁ v) ▷ (ᘁX : C) ≫ insertMap i m X := by
  calc i X ≫ insert m v
      = (ρ_ (X ⊗ (ᘁX : C))).inv ≫ (i X ▷ 𝟙_ C ≫ F ◁ v) ≫ m := by
        rw [insert, rightUnitor_inv_naturality_assoc]; simp only [Category.assoc]
    _ = (ρ_ (X ⊗ (ᘁX : C))).inv ≫ (X ⊗ (ᘁX : C)) ◁ v ≫ i X ▷ F ≫ m := by
        rw [← whisker_exchange]; simp only [Category.assoc]
    _ = _ := by
        rw [insertMap_eq hi hm, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_inv_naturality_left,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          braiding_inv_tensorUnit_right]
        monoidal

/-- Elements of the coend are central. -/
theorem insert_eq_left (v : 𝟙_ C ⟶ F) : insert m v = (λ_ F).inv ≫ v ▷ F ≫ m := by
  refine hi.hom_ext fun X => ?_
  rw [leg_insert hi hm, insertMap, ← comp_whiskerRight_assoc, Category.assoc,
    braiding_inv_naturality_right, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, braiding_inv_tensorUnit_left,
    leftUnitor_inv_naturality_assoc]
  monoidal

/-- Insertion into a composite leg. -/
theorem insertMap_tensor (X A : C) :
    (α_ X A F).inv ▷ (ᘁ(X ⊗ A) : C) ≫ insertMap i m (X ⊗ A) =
      (X ⊗ (A ⊗ F)) ◁ (leftDualTensorIso X A).hom ⊗≫
        (X ◁ insertMap i m A) ▷ (ᘁX : C) ≫ insertMap i m X := by
  rw [← cancel_epi ((X ⊗ (A ⊗ F)) ◁ (leftDualTensorIso X A).inv)]
  simp only [monoidalComp, whiskerLeft_inv_hom_assoc]
  refine (cancel_epi (α_ (X ⊗ (A ⊗ F)) (ᘁA : C) (ᘁX : C)).hom).1 ?_
  refine (cancel_epi ((α_ X A F).hom ▷ (ᘁA : C) ▷ (ᘁX : C))).1 ?_
  apply (tensorRightHomEquiv _ (ᘁX : C) X F).injective
  refine hi.middle_hom_ext fun B => ?_
  apply (tensorRightHomEquiv _ (ᘁX : C) X F).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  calc _ = 𝟙 _ ⊗≫ (((X ⊗ A) ◁ i B) ▷ ((ᘁA : C) ⊗ (ᘁX : C)) ≫
        ((X ⊗ A) ⊗ F) ◁ (leftDualTensorIso X A).inv) ≫ insertMap i m (X ⊗ A) := by
        simp only [monoidalComp]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ⊗ (B ⊗ (ᘁB : C))) ◁ (leftDualTensorIso X A).inv ≫
        ((X ⊗ A) ◁ i B) ▷ (ᘁ(X ⊗ A) : C) ≫ insertMap i m (X ⊗ A) := by
        rw [← whisker_exchange, Category.assoc]
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ⊗ B) ◁ ((ᘁB : C) ◁ (leftDualTensorIso X A).inv ≫
          (leftDualTensorIso (X ⊗ A) B).inv) ≫ i ((X ⊗ A) ⊗ B) := by
        rw [leg_insertMap hm, nest]
        simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ⊗ B) ◁ ((leftDualTensorIso A B).inv ▷ (ᘁX : C) ≫
          (leftDualTensorIso X (A ⊗ B)).inv ≫ (ᘁ(α_ X A B).hom)) ≫ i ((X ⊗ A) ⊗ B) := by
        have h : (ᘁB : C) ◁ (leftDualTensorIso X A).inv ≫ (leftDualTensorIso (X ⊗ A) B).inv =
            (α_ (ᘁB : C) (ᘁA : C) (ᘁX : C)).inv ≫ (leftDualTensorIso A B).inv ▷ (ᘁX : C) ≫
              (leftDualTensorIso X (A ⊗ B)).inv ≫ (ᘁ(α_ X A B).hom) := by
          have : IsIso (ᘁ(α_ X A B).hom) := ⟨ᘁ(α_ X A B).inv, by
            rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id], by
            rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id]⟩
          rw [← cancel_epi ((ᘁB : C) ◁ (leftDualTensorIso X A).hom),
            ← cancel_epi (leftDualTensorIso (X ⊗ A) B).hom,
            whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
          rw [← cancel_epi (ᘁ(α_ X A B).hom), Category.comp_id,
            reassoc_of% leftDualTensorIso_hom_associativity X A B]
          simp
        rw [h]
        simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ (A ⊗ B)) ◁ ((leftDualTensorIso A B).inv ▷ (ᘁX : C) ≫
          (leftDualTensorIso X (A ⊗ B)).inv) ≫ i (X ⊗ (A ⊗ B)) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← hi.dinatural (α_ X A B).hom, whisker_exchange_assoc, whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ ((A ⊗ B) ◁ (leftDualTensorIso A B).inv ≫ i (A ⊗ B))) ▷ (ᘁX : C) ≫
          insertMap i m X := by
        rw [MonoidalCategory.whiskerLeft_comp X, comp_whiskerRight_assoc, leg_insertMap hm,
          nest]
        simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ nest i A B) ▷ (ᘁX : C) ≫ insertMap i m X := by
        rw [nest]
        simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        monoidal
    _ = _ := by
        rw [← leg_insertMap hm]
        simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        monoidal

/-- Inserting an element inside an insertion is inserting it outside. -/
theorem insertMap_comp_insert (v : 𝟙_ C ⟶ F) (X : C) :
    insertMap i m X ≫ insert m v = (X ◁ insert m v) ▷ (ᘁX : C) ≫ insertMap i m X := by
  refine hi.middle_hom_ext fun A => ?_
  have h1 : (X ◁ i A) ▷ (ᘁX : C) ≫ insertMap i m X ≫ insert m v =
      𝟙 _ ⊗≫ (X ⊗ A) ◁ (leftDualTensorIso X A).inv ≫
        ((ρ_ (X ⊗ A)).inv ≫ (X ⊗ A) ◁ v) ▷ (ᘁ(X ⊗ A) : C) ≫ insertMap i m (X ⊗ A) := by
    rw [reassoc_of% leg_insertMap hm X A, ← leg_insert hi hm, nest]
    simp only [monoidalComp, Category.assoc]
  rw [h1, ← comp_whiskerRight_assoc (X ◁ i A), ← MonoidalCategory.whiskerLeft_comp,
    leg_insert hi hm]
  calc _ = 𝟙 _ ⊗≫ (((X ⊗ A) ⊗ 𝟙_ C) ◁ (leftDualTensorIso X A).inv ≫
        ((X ⊗ A) ◁ v) ▷ (ᘁ(X ⊗ A) : C)) ≫ insertMap i m (X ⊗ A) := by
        simp only [monoidalComp]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ (A ◁ v)) ▷ ((ᘁA : C) ⊗ (ᘁX : C)) ≫
        (X ⊗ (A ⊗ F)) ◁ (leftDualTensorIso X A).inv) ≫
          (α_ X A F).inv ▷ (ᘁ(X ⊗ A) : C) ≫ insertMap i m (X ⊗ A) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [insertMap_tensor hi hm, Category.assoc]
        simp only [monoidalComp, whiskerLeft_inv_hom_assoc, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal

end Lyubashenko.MappingClass
