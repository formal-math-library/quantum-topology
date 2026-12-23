/-
Families of morphisms in a braided category with a marked bundle between other strands.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.SelfDualRing

/-!
# A marked bundle between other strands

A marked bundle with strands on both sides becomes a last bundle when it passes over the strands on
its right.  In this way the pieces of a diagram with a marked strand, among them the crossings of
that strand with its neighbours and the circles round it, are linked families.

## Main definitions

* `CategoryTheory.LinkedFamily.IsMarked`: families with a marked bundle between other strands.

## Main results

* `CategoryTheory.LinkedFamily.IsMarked.comp`: such families are composed.
* `CategoryTheory.LinkedFamily.isMarked_ringLeft`: circles round the marked bundle.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.LinkedFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A marked bundle passes over the objects on its right. -/
def passOut (L B R : C) : (L ⊗ B) ⊗ R ≅ (L ⊗ R) ⊗ B :=
  α_ L B R ≪≫ whiskerLeftIso L (β_ B R) ≪≫ (α_ L R B).symm

theorem passOut_hom (L B R : C) : (passOut L B R).hom = 𝟙 _ ⊗≫ L ◁ (β_ B R).hom ⊗≫ 𝟙 _ := by
  simp only [passOut, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

theorem passOut_inv (L B R : C) : (passOut L B R).inv = 𝟙 _ ⊗≫ L ◁ (β_ B R).inv ⊗≫ 𝟙 _ := by
  simp only [passOut, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
  monoidal

/-- The morphisms `Ψ B` carry a marked bundle `B` between other objects. -/
def IsMarked {L M R S : C} (Ψ : ∀ B : C, (L ⊗ B) ⊗ R ⟶ (M ⊗ B) ⊗ S) : Prop :=
  IsLinked fun B => (passOut L B R).inv ≫ Ψ B ≫ (passOut M B S).hom

theorem IsMarked.comp [LeftRigidCategory C] {L M N R S T : C}
    {Φ : ∀ B : C, (L ⊗ B) ⊗ R ⟶ (M ⊗ B) ⊗ S} {Ψ : ∀ B : C, (M ⊗ B) ⊗ S ⟶ (N ⊗ B) ⊗ T}
    (hΦ : IsMarked Φ) (hΨ : IsMarked Ψ) : IsMarked fun B => Φ B ≫ Ψ B :=
  (IsLinked.comp hΦ hΨ).congr fun B => by simp

theorem IsMarked.congr {L M R S : C} {Φ Ψ : ∀ B : C, (L ⊗ B) ⊗ R ⟶ (M ⊗ B) ⊗ S} (hΦ : IsMarked Φ)
    (h : ∀ B, Φ B = Ψ B) : IsMarked Ψ :=
  IsLinked.congr hΦ fun B => by rw [h]

theorem isMarked_side {L M R S : C} (f : L ⟶ M) (g : R ⟶ S) :
    IsMarked fun B : C => f ▷ B ⊗ₘ g := by
  refine (isLinked_whiskerRight (f ⊗ₘ g)).congr fun B => ?_
  dsimp only
  rw [Iso.eq_inv_comp, passOut_hom, passOut_hom, tensorHom_def, tensorHom_def]
  symm
  calc _ = 𝟙 _ ⊗≫ f ▷ (B ⊗ R) ⊗≫ M ◁ (B ◁ g ≫ (β_ B S).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (B ⊗ R) ≫ M ◁ (β_ B R).hom) ⊗≫ M ◁ g ▷ B ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- The marked bundle passes over its right neighbour. -/
theorem isMarked_passRight (L Z R : C) : IsMarked fun B : C =>
    (𝟙 ((L ⊗ B) ⊗ (Z ⊗ R)) ⊗≫ L ◁ (β_ B Z).hom ▷ R ⊗≫ 𝟙 (((L ⊗ Z) ⊗ B) ⊗ R)) := by
  refine (isLinked_whiskerRight (𝟙 (L ⊗ (Z ⊗ R)) ⊗≫ 𝟙 ((L ⊗ Z) ⊗ R))).congr fun B => ?_
  rw [Iso.eq_inv_comp, passOut_hom, passOut_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- The marked bundle passes under its right neighbour. -/
theorem isMarked_passRight_inv [LeftRigidCategory C] (L Z R : C) : IsMarked fun B : C =>
    (𝟙 ((L ⊗ B) ⊗ (Z ⊗ R)) ⊗≫ L ◁ (β_ Z B).inv ▷ R ⊗≫ 𝟙 (((L ⊗ Z) ⊗ B) ⊗ R)) := by
  refine (((isLinked_whiskerRight (𝟙 (L ⊗ (Z ⊗ R)) ⊗≫ L ◁ (β_ Z R).hom ⊗≫
    𝟙 ((L ⊗ R) ⊗ Z))).comp (isLinked_clasp_inv (L ⊗ R) Z)).comp
      (isLinked_whiskerRight (𝟙 ((L ⊗ R) ⊗ Z) ⊗≫ L ◁ (β_ Z R).inv ⊗≫
        𝟙 ((L ⊗ Z) ⊗ R)))).congr fun B => ?_
  have h := @braiding_conj C _ _ (reverseBraiding C) Z B ((β_ B Z).inv ≫ (β_ Z B).inv) R
  change _ ⊗≫ Z ◁ (β_ B R).inv ⊗≫ _ ⊗≫ Z ◁ (β_ B R).hom ⊗≫ _ =
    _ ⊗≫ (β_ Z R).hom ▷ B ⊗≫ _ ⊗≫ (β_ Z R).inv ▷ B ⊗≫ _ at h
  rw [passOut_hom, passOut_inv, BraidedCategory.braiding_tensor_right_inv]
  calc _ = 𝟙 _ ⊗≫ L ◁ (𝟙 ((Z ⊗ R) ⊗ B) ⊗≫ (β_ Z R).hom ▷ B ⊗≫
        R ◁ ((β_ B Z).inv ≫ (β_ Z B).inv) ⊗≫ (β_ Z R).inv ▷ B ⊗≫ 𝟙 ((Z ⊗ R) ⊗ B)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← h]
        monoidal

/-- The left neighbour of the marked bundle passes under it. -/
theorem isMarked_passLeft_inv (L Z R : C) : IsMarked fun B : C =>
    (𝟙 (((L ⊗ Z) ⊗ B) ⊗ R) ⊗≫ L ◁ (β_ B Z).inv ▷ R ⊗≫ 𝟙 ((L ⊗ B) ⊗ (Z ⊗ R))) := by
  refine (isLinked_whiskerRight (𝟙 ((L ⊗ Z) ⊗ R) ⊗≫ 𝟙 (L ⊗ (Z ⊗ R)))).congr fun B => ?_
  dsimp only
  rw [← Category.assoc, ← Iso.comp_inv_eq, passOut_inv, passOut_inv,
    BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- The left neighbour of the marked bundle passes over it. -/
theorem isMarked_passLeft [LeftRigidCategory C] (L Z R : C) : IsMarked fun B : C =>
    (𝟙 (((L ⊗ Z) ⊗ B) ⊗ R) ⊗≫ L ◁ (β_ Z B).hom ▷ R ⊗≫ 𝟙 ((L ⊗ B) ⊗ (Z ⊗ R))) := by
  refine (((isLinked_whiskerRight (𝟙 ((L ⊗ Z) ⊗ R) ⊗≫ L ◁ (β_ Z R).hom ⊗≫
    𝟙 ((L ⊗ R) ⊗ Z))).comp (isLinked_clasp (L ⊗ R) Z)).comp
      (isLinked_whiskerRight (𝟙 ((L ⊗ R) ⊗ Z) ⊗≫ L ◁ (β_ Z R).inv ⊗≫
        𝟙 (L ⊗ (Z ⊗ R))))).congr fun B => ?_
  have h := @braiding_conj C _ _ (reverseBraiding C) Z B (clasp Z B) R
  change _ ⊗≫ Z ◁ (β_ B R).inv ⊗≫ _ ⊗≫ Z ◁ (β_ B R).hom ⊗≫ _ =
    _ ⊗≫ (β_ Z R).hom ▷ B ⊗≫ _ ⊗≫ (β_ Z R).inv ▷ B ⊗≫ _ at h
  rw [passOut_hom, passOut_inv, BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ L ◁ (𝟙 ((Z ⊗ R) ⊗ B) ⊗≫ (β_ Z R).hom ▷ B ⊗≫
        R ◁ clasp Z B ⊗≫ (β_ Z R).inv ▷ B ⊗≫ 𝟙 ((Z ⊗ R) ⊗ B)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← h, clasp]
        monoidal

/-- A natural endomorphism of the marked bundle. -/
theorem isMarked_whisker (L R : C) {f : ∀ B : C, B ⟶ B} (hf : IsLinked fun B => (L ⊗ R) ◁ f B) :
    IsMarked fun B : C => (L ◁ f B) ▷ R := by
  refine hf.congr fun B => ?_
  rw [Iso.eq_inv_comp, passOut_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ L ◁ (f B ▷ R ≫ (β_ B R).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_naturality_left]
        monoidal

/-- A linked family beside the marked bundle, with further objects on its right. -/
theorem isMarked_inner [LeftRigidCategory C] (L A R : C) {F : ∀ B : C, A ⊗ B ⟶ A ⊗ B}
    (hF : IsLinked fun B => (α_ (L ⊗ R) A B).hom ≫ (L ⊗ R) ◁ F B ≫ (α_ (L ⊗ R) A B).inv) :
    IsMarked fun B : C =>
      (𝟙 (((L ⊗ A) ⊗ B) ⊗ R) ⊗≫ L ◁ F B ▷ R ⊗≫ 𝟙 (((L ⊗ A) ⊗ B) ⊗ R)) := by
  refine (((isLinked_whiskerRight (𝟙 ((L ⊗ A) ⊗ R) ⊗≫ L ◁ (β_ A R).hom ⊗≫
    𝟙 ((L ⊗ R) ⊗ A))).comp hF).comp (isLinked_whiskerRight (𝟙 ((L ⊗ R) ⊗ A) ⊗≫
      L ◁ (β_ A R).inv ⊗≫ 𝟙 ((L ⊗ A) ⊗ R)))).congr fun B => ?_
  have h := @braiding_conj C _ _ (reverseBraiding C) A B (F B) R
  change _ ⊗≫ A ◁ (β_ B R).inv ⊗≫ _ ⊗≫ A ◁ (β_ B R).hom ⊗≫ _ =
    _ ⊗≫ (β_ A R).hom ▷ B ⊗≫ _ ⊗≫ (β_ A R).inv ▷ B ⊗≫ _ at h
  rw [passOut_hom, passOut_inv]
  calc _ = 𝟙 _ ⊗≫ L ◁ (𝟙 ((A ⊗ R) ⊗ B) ⊗≫ (β_ A R).hom ▷ B ⊗≫
        R ◁ F B ⊗≫ (β_ A R).inv ▷ B ⊗≫ 𝟙 ((A ⊗ R) ⊗ B)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← h]
        monoidal

section SelfDual

variable {X : C} [ExactPairing X X]

/-- A circle round the marked bundle and an object on its left. -/
theorem isLinked_ringLeft [LeftRigidCategory C] (N A : C) : IsLinked fun B : C =>
    (α_ N A B).hom ≫ N ◁ ringLeft X (A ⊗ B) ≫ (α_ N A B).inv := by
  refine (((isLinked_whiskerRight (𝟙 (N ⊗ A) ⊗≫ N ◁ η_ X X ▷ A ⊗≫ (N ⊗ X) ◁ (β_ X A).hom ⊗≫
    𝟙 (((N ⊗ X) ⊗ A) ⊗ X))).comp (isLinked_clasp ((N ⊗ X) ⊗ A) X)).comp
      (isLinked_whiskerRight (𝟙 (((N ⊗ X) ⊗ A) ⊗ X) ⊗≫ (N ⊗ X) ◁ (β_ A X).hom ⊗≫
        N ◁ ε_ X X ▷ A ⊗≫ 𝟙 (N ⊗ A)))).congr fun B => ?_
  have hc : clasp X (A ⊗ B) = 𝟙 _ ⊗≫ (β_ X A).hom ▷ B ⊗≫ A ◁ clasp X B ⊗≫ (β_ A X).hom ▷ B ⊗≫
      𝟙 _ := by
    simp only [clasp, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  rw [ringLeft, hc]
  monoidal

/-- A circle round the marked bundle and its neighbours. -/
theorem isMarked_ringLeft [LeftRigidCategory C] (L I J R : C) : IsMarked fun B : C =>
    (𝟙 (((L ⊗ I) ⊗ B) ⊗ (J ⊗ R)) ⊗≫ L ◁ ringLeft X ((I ⊗ B) ⊗ J) ▷ R ⊗≫
      𝟙 (((L ⊗ I) ⊗ B) ⊗ (J ⊗ R))) := by
  refine (((isMarked_passRight (L ⊗ I) J R).comp ((isMarked_side (α_ L I J).hom (𝟙 R)).comp
    (isMarked_inner L (I ⊗ J) R (isLinked_ringLeft (X := X) (L ⊗ R) (I ⊗ J))))).comp
      ((isMarked_side (α_ L I J).inv (𝟙 R)).comp (isMarked_passLeft_inv (L ⊗ I) J R))).congr
        fun B => ?_
  have h : ringLeft X ((I ⊗ B) ⊗ J) = (passOut I B J).hom ≫ ringLeft X ((I ⊗ J) ⊗ B) ≫
      (passOut I B J).inv := by
    rw [ringLeft_naturality, Iso.hom_inv_id_assoc]
  rw [h, passOut_hom, passOut_inv]
  monoidal

end SelfDual

end CategoryTheory.LinkedFamily
