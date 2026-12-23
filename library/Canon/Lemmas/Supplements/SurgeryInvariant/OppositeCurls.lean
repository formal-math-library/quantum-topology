/-
Two opposite curls in a strand cancel, whatever the degree of its colour.
-/
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Traces
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace
import Canon.TensorCat.GRibbon

/-!
# Opposite curls in a braided `G`-crossed category

A strand of degree `g` that crosses itself gets a curl, and comes out with the image of its colour
under `g`.  A second curl with the opposite crossing undoes the first one.

## Main results

* `Supplements.ptrLeft_braiding_inv_comp_twist`: a positive curl and a negative one cancel.
* `Supplements.leftTrace_two_strands`: two strands whose curls cancel do not change a trace.
* `Supplements.ptrLeft_under_over`, `Supplements.ptrLeft_over_under`: the curls of two strands
  with opposite crossings cancel.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

universe w w' v u

noncomputable section

namespace Supplements

section Pure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation of a left dual is determined by the evaluation. -/
theorem coevaluation_eq_of_evaluation {X P Q : C} [ExactPairing P X] [ExactPairing Q X] (φ : P ⟶ Q)
    (h : X ◁ φ ≫ ε_ Q X = ε_ P X) : η_ Q X = η_ P X ≫ φ ▷ X := by
  calc η_ Q X = 𝟙 _ ⊗≫ η_ Q X ⊗≫ Q ◁ (X ◁ η_ P X ⊗≫ ε_ P X ▷ X) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Q X ▷ 𝟙_ C ≫ (Q ⊗ X) ◁ η_ P X) ⊗≫ Q ◁ ε_ P X ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ P X ⊗≫ η_ Q X ▷ (P ⊗ X) ⊗≫ Q ◁ ε_ P X ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ P X ⊗≫ (η_ Q X ▷ P ≫ (Q ⊗ X) ◁ φ) ▷ X ⊗≫ Q ◁ ε_ Q X ▷ X ⊗≫ 𝟙 _ := by
        rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ η_ P X ⊗≫ φ ▷ X ⊗≫ (η_ Q X ▷ Q ⊗≫ Q ◁ ε_ Q X) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- A morphism from the unit object slides under an object of degree `g`. -/
theorem whiskerLeft_comp_braiding_braiding (g : G) {X : C} (hX : S.grading.component g X) {P Q : C}
    (f : 𝟙_ C ⟶ P ⊗ Q) :
    X ◁ f ≫ (α_ X P Q).inv ≫ (S.braiding g X hX P).hom ▷ Q ≫
        (α_ ((S.action.F g).obj P) X Q).hom ≫ (S.action.F g).obj P ◁ (S.braiding g X hX Q).hom =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ (ε (S.action.F g) ≫ (S.action.F g).map f ≫
        Functor.OplaxMonoidal.δ (S.action.F g) P Q) ▷ X ≫ (α_ _ _ X).hom := by
  have hf := S.hexagon_forward g X hX P Q
  have hn := S.braiding_naturality_right g X hX f
  have hu : (S.braiding g X hX (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ ε (S.action.F g) ▷ X := by
    rw [← reassoc_of% S.braiding_unit_right g X hX, ← comp_whiskerRight, Functor.Monoidal.η_ε,
      id_whiskerRight, Category.comp_id]
  rw [← hf, Iso.inv_hom_id_assoc, reassoc_of% hn, hu]
  simp

variable [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- **Opposite curls cancel.** -/
theorem ptrLeft_braiding_inv_comp_twist (g : G) (hF : IsPivotalFunctor (S.action.F g)) {A : C}
    (hA : S.grading.component g A) :
    PivotalCategoryB.ptrLeft ((S.action.F g).obj A)
      ((S.braiding g A hA A).inv ≫ S.crossedTwist g A hA ▷ A) = 𝟙 A := by
  let T := S.action.F g
  let p : ExactPairing (T.obj (Aᘁ : C)) (T.obj A) := Functor.Monoidal.mapExactPairing T (Aᘁ : C) A
  let φ : T.obj (Aᘁ : C) ⟶ ((T.obj A)ᘁ : C) := (mapRightDualIso T A).hom
  have h₁ : η_ ((T.obj A)ᘁ : C) (T.obj A) =
      (ε T ≫ T.map (η_ (Aᘁ : C) A) ≫ Functor.OplaxMonoidal.δ T (Aᘁ : C) A) ≫ φ ▷ T.obj A :=
    coevaluation_eq_of_evaluation φ
      (FurtherTheory.CrossedRibbon.mapRightDualIso_evaluation hF A)
  have h₂ : T.obj (Aᘁ : C) ◁ S.crossedTwist g A hA ≫ φ ▷ T.obj A ≫ ε_ (T.obj A) ((T.obj A)ᘁ : C) =
      (S.braiding g A hA (Aᘁ : C)).inv ≫ ε_ (Aᘁ : C) A :=
    (congrArg (_ ≫ ·) (mapRightDualIso_hom_evaluation T A)).trans
      (FurtherTheory.CrossedRibbon.whiskerLeft_twist_evaluation S g hA)
  have h₃ := whiskerLeft_comp_braiding_braiding S g hA (η_ (Aᘁ : C) A)
  have h₄ : (λ_ A).inv ≫ (ε T ≫ T.map (η_ (Aᘁ : C) A) ≫
      Functor.OplaxMonoidal.δ T (Aᘁ : C) A) ▷ A ≫ (α_ _ _ A).hom =
      (ρ_ A).inv ≫ A ◁ η_ (Aᘁ : C) A ≫ (α_ A (Aᘁ : C) A).inv ≫
        (S.braiding g A hA (Aᘁ : C)).hom ▷ A ≫ (α_ _ A A).hom ≫
          T.obj (Aᘁ : C) ◁ (S.braiding g A hA A).hom := by
    rw [h₃]
    simp [T]
  dsimp only [PivotalCategoryB.ptrLeft, Pivotal.leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (ε T ≫ T.map (η_ (Aᘁ : C) A) ≫ Functor.OplaxMonoidal.δ T (Aᘁ : C) A) ▷ A ⊗≫
        (φ ▷ (T.obj A ⊗ A) ≫ ((T.obj A)ᘁ : C) ◁ ((S.braiding g A hA A).inv ≫
          S.crossedTwist g A hA ▷ A)) ⊗≫ ε_ (T.obj A) ((T.obj A)ᘁ : C) ▷ A ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ (ε T ≫ T.map (η_ (Aᘁ : C) A) ≫
        Functor.OplaxMonoidal.δ T (Aᘁ : C) A) ▷ A ≫ (α_ _ _ A).hom) ⊗≫
          T.obj (Aᘁ : C) ◁ (S.braiding g A hA A).inv ⊗≫
            (T.obj (Aᘁ : C) ◁ S.crossedTwist g A hA ≫ φ ▷ T.obj A ≫
              ε_ (T.obj A) ((T.obj A)ᘁ : C)) ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ (Aᘁ : C) A ⊗≫ (S.braiding g A hA (Aᘁ : C)).hom ▷ A ⊗≫
          T.obj (Aᘁ : C) ◁ ((S.braiding g A hA A).hom ≫ (S.braiding g A hA A).inv) ⊗≫
            ((S.braiding g A hA (Aᘁ : C)).inv ≫ ε_ (Aᘁ : C) A) ▷ A ⊗≫ 𝟙 _ := by
      rw [h₄, h₂]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ (Aᘁ : C) A ⊗≫
          ((S.braiding g A hA (Aᘁ : C)).hom ≫ (S.braiding g A hA (Aᘁ : C)).inv) ▷ A ⊗≫
            ε_ (Aᘁ : C) A ▷ A ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ (Aᘁ : C) A ⊗≫ ε_ (Aᘁ : C) A ▷ A) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 A := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

section Two

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

open PivotalCategoryB (ptrLeft)

/-- Two strands whose curls cancel do not change the trace. -/
theorem leftTrace_two_strands {B Y Z A Q : C} (W : A ⊗ Q ⟶ A ⊗ Q) (p : Y ⊗ A ⟶ Z ⊗ A)
    (r : B ⊗ Z ⟶ B ⊗ Y) (h : ptrLeft Y (p ≫ ptrLeft B r ▷ A) = 𝟙 A) :
    PivotalCategoryB.leftTrace (B ◁ (Y ◁ W ≫ (α_ Y A Q).inv ≫ p ▷ Q ≫ (α_ Z A Q).hom) ≫
      (α_ B Z (A ⊗ Q)).inv ≫ r ▷ (A ⊗ Q) ≫ (α_ B Y (A ⊗ Q)).hom) =
        PivotalCategoryB.leftTrace W := by
  refine (PivotalCategoryB.leftTrace_tensor _).trans ((congrArg PivotalCategoryB.leftTrace
    ((PivotalCategoryB.ptrLeft_comp_left _ _ _).trans
      (congrArg (_ ≫ ·) (PivotalCategoryB.ptrLeft_whiskerRight _ _ _)))).trans ?_)
  refine (PivotalCategoryB.leftTrace_tensor _).trans (congrArg PivotalCategoryB.leftTrace ?_)
  have h1 : (Y ◁ W ≫ (α_ Y A Q).inv ≫ p ▷ Q ≫ (α_ Z A Q).hom) ≫ ptrLeft B r ▷ (A ⊗ Q) =
      Y ◁ W ≫ (α_ Y A Q).inv ≫ (p ≫ ptrLeft B r ▷ A) ▷ Q ≫ (α_ Y A Q).hom := by simp
  refine (congrArg (ptrLeft Y) h1).trans ?_
  rw [PivotalCategoryB.ptrLeft_comp_left, PivotalCategoryB.ptrLeft_whiskerRight, h,
    id_whiskerRight, Category.comp_id]

end Two

section Curls

variable {g : G} {A B : C} (hA : S.grading.component g A) (hB : S.grading.component g B)
  (j : (S.action.F g).obj A ≅ B)

open PivotalCategoryB (ptrLeft)

include hA in
/-- A negative crossing and then a positive one, each closed on the left. -/
theorem ptrLeft_under_over (hF : IsPivotalFunctor (S.action.F g))
    (hv : ptrLeft B ((S.braiding g B hB A).hom ≫ j.hom ▷ B) = S.crossedTwist g A hA ≫ j.hom) :
    ptrLeft B ((j.inv ▷ A ≫ (S.braiding g A hA A).inv) ≫
      ptrLeft B ((S.braiding g B hB A).hom ≫ j.hom ▷ B) ▷ A) = 𝟙 A := by
  rw [hv, Category.assoc, PivotalCategoryB.ptrLeft_cyclic]
  simpa using ptrLeft_braiding_inv_comp_twist S g hF hA

include hA in
/-- A positive crossing and then a negative one, each closed on the left. -/
theorem ptrLeft_over_under (hF : IsPivotalFunctor (S.action.F g))
    (hv : ptrLeft B ((S.braiding g B hB A).hom ≫ j.hom ▷ B) = S.crossedTwist g A hA ≫ j.hom) :
    ptrLeft A (((S.braiding g A hA A).hom ≫ j.hom ▷ A) ≫
      ptrLeft B (j.inv ▷ B ≫ (S.braiding g B hB A).inv) ▷ A) = 𝟙 A := by
  have h1 : ∀ u : B ⟶ A, u ▷ A ≫ (S.braiding g A hA A).hom ≫ j.hom ▷ A =
      ((S.braiding g B hB A).hom ≫ j.hom ▷ B) ≫ B ◁ u := fun u => by
    rw [← Category.assoc, S.braiding_naturality_left g hB hA u A, Category.assoc, Category.assoc,
      whisker_exchange]
  have h2 : ∀ f : A ⟶ B, B ◁ f ≫ j.inv ▷ B ≫ (S.braiding g B hB A).inv =
      (j.inv ▷ A ≫ (S.braiding g A hA A).inv) ≫ f ▷ A := fun f => by
    have h3 : (S.action.F g).obj A ◁ f ≫ (S.braiding g B hB A).inv =
        (S.braiding g A hA A).inv ≫ f ▷ A := by
      rw [Iso.comp_inv_eq, Category.assoc, S.braiding_naturality_left g hA hB f A,
        Iso.inv_hom_id_assoc]
    rw [whisker_exchange_assoc, h3, Category.assoc]
  rw [← PivotalCategoryB.ptrLeft_cyclic, h1, PivotalCategoryB.ptrLeft_comp_right, hv,
    ← PivotalCategoryB.ptrLeft_comp_left, h2, ← hv]
  exact ptrLeft_under_over S hA hB j hF hv

end Curls

end Supplements
