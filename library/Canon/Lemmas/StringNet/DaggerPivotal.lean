import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.NegConvRotation
import Canon.Lemmas.StringNet.PairingSymmetry
import Canon.Lemmas.TensorCat.Unitary

/-!
# Duals in a dagger pivotal category

Let a monoidal category have a dagger that respects the tensor product and let the dagger of every
coevaluation `η_X` be the pivotal evaluation of `X`, as for the unitary spherical structure of a
unitary fusion category. Then the dagger of every evaluation is the pivotal coevaluation, the
pivotal isomorphisms are unitary and the dagger commutes with taking duals of morphisms.

## Main results

* `StringNet.dagger_evaluation`: the dagger of an evaluation is the pivotal coevaluation.
* `StringNet.dagger_rightAdjointMate`: the dagger of a dual morphism is the dual of the dagger.
* `StringNet.dagger_pivotalIso_hom`: the pivotal isomorphisms are unitary.
* `StringNet.dagger_eqToHom`, `StringNet.dagger_listMap`, `StringNet.dagger_appIso_hom`: the
  dagger of the morphisms between tensor products of lists.
-/

universe v u w

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Autonomous

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The dagger of the identification of equal objects is the identification the other way. -/
theorem dagger_eqToHom {X Y : C} (h : X = Y) : dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dagger_id X

variable [MonoidalCategory C] [IsFusion ℂ C] [IsUnitaryFusion C]

/-- The dagger of a tensor product of a list of morphisms is that of their daggers. -/
theorem dagger_listMap {L : Type w} {o o' : L → C} (g : ∀ x, o x ⟶ o' x) (l : List L) :
    dagger (listMap g l) = listMap (fun x => dagger (g x)) l := by
  induction l with
  | nil => exact dagger_id _
  | cons x l ih => rw [listMap_cons, IsUnitaryFusion.dagger_tensorHom, ih, listMap_cons]

/-- The comparison of the product of a concatenation with the product of products is unitary. -/
theorem dagger_appIso_hom {L : Type w} (o : L → C) (l l' : List L) :
    dagger (appIso o l l').hom = (appIso o l l').inv := by
  induction l with
  | nil =>
    rw [← cancel_epi (appIso o [] l').hom, Iso.hom_inv_id, appIso_nil_hom,
      IsUnitaryFusion.dagger_leftUnitor_inv, Iso.inv_hom_id]
  | cons x l ih =>
    rw [← cancel_epi (appIso o (x :: l) l').hom, Iso.hom_inv_id]
    simp only [appIso_cons_hom, dagger_comp, IsUnitaryFusion.dagger_associator_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
    erw [IsUnitaryFusion.dagger_whiskerLeft, ih]
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
    rfl

variable [RightRigidCategory C] [PivotalCategoryB C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

include hU

omit [MonoidalCategory C] [IsFusion ℂ C] [IsUnitaryFusion C] [RightRigidCategory C]
  [PivotalCategoryB C] hU in
/-- Two morphisms with equal daggers are equal. -/
theorem eq_of_dagger_eq {X Y : C} {f g : X ⟶ Y} (h : dagger f = dagger g) : f = g := by
  rw [← dagger_dagger f, h, dagger_dagger]

omit [IsFusion ℂ C] [IsUnitaryFusion C] in
/-- The dagger of a pivotal evaluation is the coevaluation. -/
theorem dagger_pivotalEvaluation (X : C) : dagger (pivotalEvaluation X) = η_ X (Xᘁ : C) := by
  rw [← hU, dagger_dagger]

/-- The dagger of an evaluation is the pivotal coevaluation. -/
theorem dagger_evaluation (X : C) : dagger (ε_ X (Xᘁ : C)) = pivotalCoevaluation X := by
  have hf : dagger (ε_ X (Xᘁ : C)) ▷ (Xᘁ : C) ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫
      (Xᘁ : C) ◁ pivotalEvaluation X = (λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv := by
    have h := congrArg dagger (ExactPairing.coevaluation_evaluation X (Xᘁ : C))
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator_inv,
      IsUnitaryFusion.dagger_rightUnitor, IsUnitaryFusion.dagger_leftUnitor_inv,
      Category.assoc, hU] at h
    exact h
  have hg : contractLeg (pivotalEvaluation X) (pivotalCoevaluation X) = 𝟙 X :=
    contractLeg_pivotalEvaluation_pivotalCoevaluation X
  rw [contractLeg] at hg
  calc
    dagger (ε_ X (Xᘁ : C)) =
        dagger (ε_ X (Xᘁ : C)) ≫ (Xᘁ : C) ◁ ((ρ_ X).inv ≫ X ◁ pivotalCoevaluation X ≫
          (α_ X (Xᘁ : C) X).inv ≫ pivotalEvaluation X ▷ X ≫ (λ_ X).hom) := by
      rw [hg, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = (ρ_ (𝟙_ C)).inv ≫ (dagger (ε_ X (Xᘁ : C)) ▷ 𝟙_ C ≫
          ((Xᘁ : C) ⊗ X) ◁ pivotalCoevaluation X) ⊗≫
          (Xᘁ : C) ◁ pivotalEvaluation X ▷ X ⊗≫ 𝟙 _ := by
      monoidal
    _ = pivotalCoevaluation X ⊗≫ (dagger (ε_ X (Xᘁ : C)) ▷ (Xᘁ : C) ≫
          (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ pivotalEvaluation X) ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = pivotalCoevaluation X := by rw [hf]; monoidal

/-- The dagger of a pivotal coevaluation is the evaluation. -/
theorem dagger_pivotalCoevaluation (X : C) :
    dagger (pivotalCoevaluation X) = ε_ X (Xᘁ : C) := by
  rw [← dagger_evaluation hU, dagger_dagger]

/-- The dagger of a dual morphism is the dual of the dagger. -/
theorem dagger_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    dagger (rightAdjointMate f) = rightAdjointMate (dagger f) := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := Y)
  rw [rightAdjointMate_comp_evaluation]
  apply eq_of_dagger_eq
  rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
    IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger, dagger_dagger, dagger_evaluation hU,
    dagger_evaluation hU]
  dsimp only [pivotalCoevaluation]
  have hn : rightAdjointMate (rightAdjointMate f) ≫ (PivotalCategoryB.pivotalIso Y).inv =
      (PivotalCategoryB.pivotalIso X).inv ≫ f := by
    rw [← cancel_epi (PivotalCategoryB.pivotalIso X).hom, ← Category.assoc,
      ← PivotalCategoryB.pivotalIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  rw [Category.assoc, whisker_exchange,
    ← coevaluation_comp_rightAdjointMate_assoc (rightAdjointMate f), Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hn]

/-- The pivotal isomorphisms are unitary. -/
theorem dagger_pivotalIso_hom (X : C) :
    dagger (PivotalCategoryB.pivotalIso X).hom = (PivotalCategoryB.pivotalIso X).inv := by
  have h1 := dagger_pivotalCoevaluation hU X
  dsimp only [pivotalCoevaluation] at h1
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, hU] at h1
  have h2 := whiskerLeft_pivotalIso_hom_comp_pivotalEvaluation X
  have hp : pivotalEvaluation (Xᘁ : C) =
      (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv ≫ ε_ X (Xᘁ : C) := by
    rw [← h2, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hp, ← MonoidalCategory.whiskerLeft_comp_assoc] at h1
  have h3 : rightAdjointMate (dagger (PivotalCategoryB.pivotalIso X).inv ≫
      (PivotalCategoryB.pivotalIso X).inv) = 𝟙 (Xᘁ : C) := by
    apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X)
    rw [rightAdjointMate_comp_evaluation, h1, id_whiskerRight, Category.id_comp]
  have h4 := PivotalCategoryB.pivotalIso_naturality
    (dagger (PivotalCategoryB.pivotalIso X).inv ≫ (PivotalCategoryB.pivotalIso X).inv)
  rw [h3, rightAdjointMate_id, Category.comp_id, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at h4
  rw [← dagger_dagger (PivotalCategoryB.pivotalIso X).inv, h4]

end StringNet
