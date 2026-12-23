import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Moving the point at which an arc is closed

Two arcs of colours `U` and `V` leave the ends `U`, `V∨`, `V`, `U∨` upwards.  Joining one of the
two neighbouring pairs by a coevaluation makes one arc, which is closed by an element of the
coend of `X ⊗ X∨`.  The result does not depend on which pair is joined and which is closed.

## Main results

* `Lyubashenko.closingPoint`
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace Lyubashenko

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

attribute [local instance 1100] RightRigidCategory.rightDual

/-- The morphism to the dual that corresponds to a pairing. -/
def pairingMate {P V : C} (p : P ⊗ V ⟶ 𝟙_ C) : P ⟶ (Vᘁ : C) :=
  tensorRightHomEquiv P V (Vᘁ : C) (𝟙_ C) p ≫ (λ_ (Vᘁ : C)).hom

/-- The evaluation corresponds to the identity. -/
theorem pairingMate_evaluation (V : C) : pairingMate (ε_ V (Vᘁ : C)) = 𝟙 (Vᘁ : C) := by
  have h := tensorRightHomEquiv_whiskerRight_comp_evaluation (𝟙 (Vᘁ : C))
  simp only [MonoidalCategory.id_whiskerRight, Category.id_comp] at h
  rw [pairingMate, h, Iso.inv_hom_id]

/-- Compatible pairings have compatible morphisms to the duals. -/
theorem pairingMate_comp {P Q A B : C} (f : A ⟶ B) (pB : P ⊗ B ⟶ 𝟙_ C) (pA : Q ⊗ A ⟶ 𝟙_ C)
    (q : P ⟶ Q) (h : q ▷ A ≫ pA = P ◁ f ≫ pB) :
    pairingMate pB ≫ (fᘁ) = q ≫ pairingMate pA := by
  have e₁ : pB = pairingMate pB ▷ B ≫ ε_ B (Bᘁ : C) := by
    apply (tensorRightHomEquiv _ B (Bᘁ : C) _).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, pairingMate]
    simp
  have e₂ : pA = pairingMate pA ▷ A ≫ ε_ A (Aᘁ : C) := by
    apply (tensorRightHomEquiv _ A (Aᘁ : C) _).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, pairingMate]
    simp
  have h' : (pairingMate pB ≫ fᘁ) ▷ A ≫ ε_ A (Aᘁ : C) =
      (q ≫ pairingMate pA) ▷ A ≫ ε_ A (Aᘁ : C) := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ← e₁, ← e₂, h]
  have := congrArg (tensorRightHomEquiv P A (Aᘁ : C) (𝟙_ C)) h'
  rwa [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation, cancel_mono] at this

variable {T : C} (k : ∀ U V : C, U ⊗ ((Vᘁ : C) ⊗ (V ⊗ (Uᘁ : C))) ⟶ T)

/-- The family with the dual of `V` replaced by an object paired with `V`. -/
def pairedFamily (U V : C) {P : C} (p : P ⊗ V ⟶ 𝟙_ C) : U ⊗ (P ⊗ (V ⊗ (Uᘁ : C))) ⟶ T :=
  U ◁ (pairingMate p ▷ (V ⊗ (Uᘁ : C))) ≫ k U V

/-- The evaluation gives the family back. -/
theorem pairedFamily_evaluation (U V : C) : pairedFamily k U V (ε_ V (Vᘁ : C)) = k U V := by
  simp [pairedFamily, pairingMate_evaluation]

/-- The pairing of `Xᘁ ⊗ Wᘁ` with `W ⊗ X`. -/
def nestedPairing (W X : C) : ((Xᘁ : C) ⊗ (Wᘁ : C)) ⊗ (W ⊗ X) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (Xᘁ : C) ◁ ε_ W (Wᘁ : C) ▷ X ⊗≫ ε_ X (Xᘁ : C)

/-- The arcs of the colours `X` and `W ⊗ X`, with the pair on the right joined. -/
def joinedFamily (W X : C) : (X ⊗ (Xᘁ : C)) ⊗ ((Wᘁ : C) ⊗ W) ⟶ T :=
  𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ⊗ ((Wᘁ : C) ⊗ W)) ◁ η_ X (Xᘁ : C) ⊗≫
    pairedFamily k X (W ⊗ X) (nestedPairing W X)

/-- The two closings of one arc through an element `a` of the coend agree. -/
theorem closingPoint {F : C} (ℓ : ∀ X : C, X ⊗ (Xᘁ : C) ⟶ F)
    (hℓ : ∀ (Q : C) {Z : C} (g : ∀ X : C, (X ⊗ (Xᘁ : C)) ⊗ Q ⟶ Z),
      (∀ ⦃A B : C⦄ (f : A ⟶ B), f ▷ (Bᘁ : C) ▷ Q ≫ g B = (A ◁ (fᘁ)) ▷ Q ≫ g A) →
        ∃ h : F ⊗ Q ⟶ Z, ∀ X : C, ℓ X ▷ Q ≫ h = g X)
    (hext : ∀ (Q : C) {Z : C} (g h : F ⊗ Q ⟶ Z),
      (∀ X : C, ℓ X ▷ Q ≫ g = ℓ X ▷ Q ≫ h) → g = h)
    (hU : ∀ ⦃A B : C⦄ (f : A ⟶ B) (V : C),
      f ▷ ((Vᘁ : C) ⊗ (V ⊗ (Bᘁ : C))) ≫ k B V = A ◁ (Vᘁ : C) ◁ V ◁ (fᘁ) ≫ k A V)
    (hV : ∀ (U : C) ⦃A B : C⦄ (f : A ⟶ B),
      U ◁ (fᘁ) ▷ (A ⊗ (Uᘁ : C)) ≫ k U A = U ◁ (Bᘁ : C) ◁ f ▷ (Uᘁ : C) ≫ k U B)
    (a : 𝟙_ C ⟶ F) (h₁ h₂ : F ⟶ T)
    (e₁ : ∀ X : C, ℓ X ≫ h₁ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ⊗≫ k X X)
    (e₂ : ∀ X : C, ℓ X ≫ h₂ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (X ⊗ (Xᘁ : C)) ⊗≫ k X X) :
    a ≫ h₁ = a ≫ h₂ := by
  have hV' : ∀ (U : C) {A B P Q : C} (f : A ⟶ B) (pB : P ⊗ B ⟶ 𝟙_ C) (pA : Q ⊗ A ⟶ 𝟙_ C)
      (q : P ⟶ Q), q ▷ A ≫ pA = P ◁ f ≫ pB →
      U ◁ q ▷ (A ⊗ (Uᘁ : C)) ≫ pairedFamily k U A pA =
        U ◁ P ◁ f ▷ (Uᘁ : C) ≫ pairedFamily k U B pB := by
    intro U A B P Q f pB pA q h
    calc U ◁ q ▷ (A ⊗ (Uᘁ : C)) ≫ pairedFamily k U A pA
        = U ◁ (q ≫ pairingMate pA) ▷ (A ⊗ (Uᘁ : C)) ≫ k U A := by simp [pairedFamily]
      _ = U ◁ pairingMate pB ▷ (A ⊗ (Uᘁ : C)) ≫ U ◁ (fᘁ) ▷ (A ⊗ (Uᘁ : C)) ≫ k U A := by
          rw [← pairingMate_comp f pB pA q h]; simp
      _ = U ◁ (pairingMate pB ▷ (A ⊗ (Uᘁ : C)) ≫ (Bᘁ : C) ◁ f ▷ (Uᘁ : C)) ≫ k U B := by
          rw [hV, whiskerLeft_comp_assoc]
      _ = _ := by rw [← whisker_exchange]; simp [pairedFamily]
  -- dinatural in the lifted colour
  have hX : ∀ (W : C) ⦃A B : C⦄ (f : A ⟶ B),
      f ▷ (Bᘁ : C) ▷ ((Wᘁ : C) ⊗ W) ≫ joinedFamily k W B =
        (A ◁ (fᘁ)) ▷ ((Wᘁ : C) ⊗ W) ≫ joinedFamily k W A := by
    intro W A B f
    have hU' : f ▷ (((Bᘁ : C) ⊗ (Wᘁ : C)) ⊗ ((W ⊗ B) ⊗ (Bᘁ : C))) ≫
        pairedFamily k B (W ⊗ B) (nestedPairing W B) =
        A ◁ ((Bᘁ : C) ⊗ (Wᘁ : C)) ◁ (W ⊗ B) ◁ (fᘁ) ≫
          pairedFamily k A (W ⊗ B) (nestedPairing W B) := by
      rw [pairedFamily, ← whisker_exchange_assoc, hU, pairedFamily, ← whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc, ← whisker_exchange]
    have hp : (fᘁ) ▷ (Wᘁ : C) ▷ (W ⊗ A) ≫ nestedPairing W A =
        ((Bᘁ : C) ⊗ (Wᘁ : C)) ◁ (W ◁ f) ≫ nestedPairing W B := by
      calc (fᘁ) ▷ (Wᘁ : C) ▷ (W ⊗ A) ≫ nestedPairing W A
          = 𝟙 _ ⊗≫ ((fᘁ) ▷ (((Wᘁ : C) ⊗ W) ⊗ A) ≫ (Aᘁ : C) ◁ ε_ W (Wᘁ : C) ▷ A) ⊗≫
              ε_ A (Aᘁ : C) := by
            simp only [nestedPairing]; monoidal
        _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ ε_ W (Wᘁ : C) ▷ A ⊗≫ ((fᘁ) ▷ A ≫ ε_ A (Aᘁ : C)) := by
            rw [← whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ (ε_ W (Wᘁ : C) ▷ A ≫ 𝟙_ C ◁ f) ⊗≫ ε_ B (Bᘁ : C) := by
            rw [rightAdjointMate_comp_evaluation]; monoidal
        _ = _ := by rw [← whisker_exchange]; simp only [nestedPairing]; monoidal
    calc f ▷ (Bᘁ : C) ▷ ((Wᘁ : C) ⊗ W) ≫ joinedFamily k W B
        = 𝟙 _ ⊗≫ (f ▷ ((Bᘁ : C) ⊗ ((Wᘁ : C) ⊗ W)) ▷ 𝟙_ C ≫
            (B ⊗ (Bᘁ : C) ⊗ (Wᘁ : C) ⊗ W) ◁ η_ B (Bᘁ : C)) ⊗≫
            pairedFamily k B (W ⊗ B) (nestedPairing W B) := by
          simp only [joinedFamily]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((Bᘁ : C) ⊗ (Wᘁ : C) ⊗ W) ◁ η_ B (Bᘁ : C) ⊗≫
            (f ▷ (((Bᘁ : C) ⊗ (Wᘁ : C)) ⊗ ((W ⊗ B) ⊗ (Bᘁ : C))) ≫
              pairedFamily k B (W ⊗ B) (nestedPairing W B)) := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((Bᘁ : C) ⊗ (Wᘁ : C) ⊗ W) ◁ (η_ B (Bᘁ : C) ≫ B ◁ (fᘁ)) ⊗≫
            pairedFamily k A (W ⊗ B) (nestedPairing W B) := by
          rw [hU']; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((Bᘁ : C) ⊗ (Wᘁ : C) ⊗ W) ◁ η_ A (Aᘁ : C) ⊗≫
            (A ◁ ((Bᘁ : C) ⊗ (Wᘁ : C)) ◁ (W ◁ f) ▷ (Aᘁ : C) ≫
              pairedFamily k A (W ⊗ B) (nestedPairing W B)) := by
          rw [coevaluation_comp_rightAdjointMate]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (((Bᘁ : C) ⊗ (Wᘁ : C) ⊗ W) ◁ η_ A (Aᘁ : C) ≫
            (fᘁ) ▷ ((Wᘁ : C) ⊗ W) ▷ (A ⊗ (Aᘁ : C))) ⊗≫
            pairedFamily k A (W ⊗ A) (nestedPairing W A) := by
          rw [← hV' A (W ◁ f) _ _ ((fᘁ) ▷ (Wᘁ : C)) hp]; monoidal
      _ = _ := by
          rw [whisker_exchange]; simp only [joinedFamily]; monoidal
  choose Θ hΘ using fun W : C => hℓ ((Wᘁ : C) ⊗ W) (fun X => joinedFamily k W X) (hX W)
  -- natural in the other colour
  have hW : ∀ ⦃W W' : C⦄ (g : W ⟶ W'),
      F ◁ (gᘁ) ▷ W ≫ Θ W = F ◁ (W'ᘁ : C) ◁ g ≫ Θ W' := by
    intro W W' g
    refine hext _ _ _ fun X => ?_
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, hΘ, hΘ]
    have hp : ((Xᘁ : C) ◁ (gᘁ)) ▷ (W ⊗ X) ≫ nestedPairing W X =
        ((Xᘁ : C) ⊗ (W'ᘁ : C)) ◁ (g ▷ X) ≫ nestedPairing W' X := by
      calc ((Xᘁ : C) ◁ (gᘁ)) ▷ (W ⊗ X) ≫ nestedPairing W X
          = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((gᘁ) ▷ W ≫ ε_ W (Wᘁ : C)) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
            simp only [nestedPairing]; monoidal
        _ = _ := by rw [rightAdjointMate_comp_evaluation]; simp only [nestedPairing]; monoidal
    calc (X ⊗ (Xᘁ : C)) ◁ (gᘁ) ▷ W ≫ joinedFamily k W X
        = 𝟙 _ ⊗≫ (((X ⊗ (Xᘁ : C)) ◁ (gᘁ) ▷ W) ▷ 𝟙_ C ≫
            ((X ⊗ (Xᘁ : C)) ⊗ ((Wᘁ : C) ⊗ W)) ◁ η_ X (Xᘁ : C)) ⊗≫
            pairedFamily k X (W ⊗ X) (nestedPairing W X) := by
          simp only [joinedFamily]; monoidal
      _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ⊗ ((W'ᘁ : C) ⊗ W)) ◁ η_ X (Xᘁ : C) ⊗≫
            (X ◁ ((Xᘁ : C) ◁ (gᘁ)) ▷ ((W ⊗ X) ⊗ (Xᘁ : C)) ≫
              pairedFamily k X (W ⊗ X) (nestedPairing W X)) := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (((X ⊗ (Xᘁ : C)) ⊗ ((W'ᘁ : C) ⊗ W)) ◁ η_ X (Xᘁ : C) ≫
            ((X ⊗ (Xᘁ : C)) ◁ (W'ᘁ : C) ◁ g) ▷ (X ⊗ (Xᘁ : C))) ⊗≫
            pairedFamily k X (W' ⊗ X) (nestedPairing W' X) := by
          rw [hV' X (g ▷ X) _ _ ((Xᘁ : C) ◁ (gᘁ)) hp]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [joinedFamily]; monoidal
  have hN : ∀ {Y : C} (f : Y ⟶ F),
      f ≫ (λ_ F).inv ≫ η_ F (Fᘁ : C) ▷ F ≫ (α_ F (Fᘁ : C) F).hom ≫ Θ F =
        (λ_ Y).inv ≫ η_ Y (Yᘁ : C) ▷ Y ≫ (α_ Y (Yᘁ : C) Y).hom ≫
          f ▷ ((Yᘁ : C) ⊗ Y) ≫ Θ Y := by
    intro Y f
    calc f ≫ (λ_ F).inv ≫ η_ F (Fᘁ : C) ▷ F ≫ (α_ F (Fᘁ : C) F).hom ≫ Θ F
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ F (Fᘁ : C) ▷ F) ⊗≫ Θ F := by monoidal
      _ = 𝟙 _ ⊗≫ η_ F (Fᘁ : C) ▷ Y ⊗≫ (F ◁ (Fᘁ : C) ◁ f ≫ Θ F) := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ F (Fᘁ : C) ≫ F ◁ rightAdjointMate f) ▷ Y ⊗≫ Θ Y := by rw [← hW f]; monoidal
      _ = _ := by rw [coevaluation_comp_rightAdjointMate]; monoidal
  set N := (λ_ F).inv ≫ η_ F (Fᘁ : C) ▷ F ≫ (α_ F (Fᘁ : C) F).hom ≫ Θ F
  have side₂ : N = h₂ := by
    refine (cancel_epi (ρ_ F).hom).1 (hext _ _ _ fun X => ?_)
    rw [rightUnitor_naturality_assoc, rightUnitor_naturality_assoc]
    refine congrArg _ ?_
    rw [hN (ℓ X), hΘ, e₂]
    let Y := X ⊗ (Xᘁ : C)
    let q : (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ (Yᘁ : C) :=
      𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ Y (Yᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Yᘁ : C)) ⊗≫ 𝟙 _
    let g : Y ⊗ X ⟶ X := (α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom
    have hq : q ▷ (Y ⊗ X) ≫ nestedPairing Y X = (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := by
      calc q ▷ (Y ⊗ X) ≫ nestedPairing Y X
          = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ Y (Yᘁ : C) ▷ (Y ⊗ X) ⊗≫
              (ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ ((Yᘁ : C) ⊗ Y) ⊗ X) ≫
                𝟙_ C ◁ ((Xᘁ : C) ◁ ε_ Y (Yᘁ : C) ▷ X)) ⊗≫ ε_ X (Xᘁ : C) := by
            simp only [q, nestedPairing, Y]; monoidal
        _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (η_ Y (Yᘁ : C) ▷ Y ≫ (α_ _ _ _).hom ≫ Y ◁ ε_ Y (Yᘁ : C)) ▷ X ⊗≫
              (ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; simp only [Y]; monoidal
        _ = 𝟙 _ ⊗≫ (((Xᘁ : C) ⊗ X) ◁ ε_ X (Xᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
            rw [evaluation_coevaluation, ← whisker_exchange]; simp only [Y]; monoidal
        _ = _ := by simp only [g, Y]; monoidal
    have hq' : η_ X (Xᘁ : C) ≫ X ◁ q = η_ Y (Yᘁ : C) ⊗≫ 𝟙 _ := by
      calc η_ X (Xᘁ : C) ≫ X ◁ q
          = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ 𝟙_ C ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
              X ◁ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Yᘁ : C)) ⊗≫ 𝟙 _ := by
            simp only [q, Y]; monoidal
        _ = η_ Y (Yᘁ : C) ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷
              ((Xᘁ : C) ⊗ (Yᘁ : C)) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; simp only [Y]; monoidal
        _ = _ := by rw [evaluation_coevaluation'']; simp only [Y]; monoidal
    have hz : (X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ⊗≫ g ▷ (Xᘁ : C) =
        (ρ_ (X ⊗ (Xᘁ : C))).hom := by
      calc _ = 𝟙 _ ⊗≫ X ◁ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
            simp only [g, Y]; monoidal
        _ = _ := by rw [coevaluation_evaluation'']; monoidal
    calc _ = 𝟙 _ ⊗≫ ((η_ Y (Yᘁ : C) ⊗≫ 𝟙 (X ⊗ ((Xᘁ : C) ⊗ (Yᘁ : C)))) ▷ Y ▷ 𝟙_ C ≫
            ((X ⊗ ((Xᘁ : C) ⊗ (Yᘁ : C))) ⊗ Y) ◁ η_ X (Xᘁ : C)) ⊗≫
            pairedFamily k X (Y ⊗ X) (nestedPairing Y X) := by
          simp only [joinedFamily, Y]; monoidal
      _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ Y ⊗≫
            (X ◁ q ▷ Y ▷ 𝟙_ C ≫ X ◁ (((Xᘁ : C) ⊗ (Yᘁ : C)) ⊗ Y) ◁ η_ X (Xᘁ : C)) ⊗≫
            pairedFamily k X (Y ⊗ X) (nestedPairing Y X) := by
          rw [← hq']; simp only [Y]; monoidal
      _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ Y ⊗≫ X ◁ (((Xᘁ : C) ⊗ Y) ◁ η_ X (Xᘁ : C)) ⊗≫
            (X ◁ q ▷ ((Y ⊗ X) ⊗ (Xᘁ : C)) ≫ pairedFamily k X (Y ⊗ X) (nestedPairing Y X)) := by
          rw [← whiskerLeft_comp, ← whisker_exchange]; simp only [Y]; monoidal
      _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ Y ⊗≫ X ◁ (Xᘁ : C) ◁
            ((X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ⊗≫ g ▷ (Xᘁ : C)) ⊗≫ k X X := by
          rw [hV' X g (ε_ X (Xᘁ : C)) _ q hq, pairedFamily_evaluation]; simp only [Y]; monoidal
      _ = _ := by rw [hz]; simp only [Y]; monoidal
  have side₁ : a ≫ N = a ≫ h₁ := by
    rw [hN a]
    let u : 𝟙_ C ⟶ ((𝟙_ C)ᘁ : C) ⊗ 𝟙_ C :=
      η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (λ_ _).hom ≫ (ρ_ _).inv
    have hh : (ρ_ F).inv ≫ F ◁ u ≫ Θ (𝟙_ C) = h₁ := by
      refine (cancel_epi (ρ_ F).hom).1 (hext _ _ _ fun X => ?_)
      rw [rightUnitor_naturality_assoc, rightUnitor_naturality_assoc]
      refine congrArg _ ?_
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hΘ, e₁]
      let κ : ((𝟙_ C)ᘁ : C) ⟶ 𝟙_ C := (ρ_ _).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)
      have hp : ((Xᘁ : C) ◁ κ) ▷ X ⊗≫ ε_ X (Xᘁ : C) =
          ((Xᘁ : C) ⊗ ((𝟙_ C)ᘁ : C)) ◁ (λ_ X).inv ≫ nestedPairing (𝟙_ C) X := by
        simp only [κ, nestedPairing]; monoidal
      have hq : ((Xᘁ : C) ◁ κ ≫ (ρ_ _).hom) ▷ X ≫ ε_ X (Xᘁ : C) =
          ((Xᘁ : C) ⊗ ((𝟙_ C)ᘁ : C)) ◁ (λ_ X).inv ≫ nestedPairing (𝟙_ C) X := by
        rw [← hp]; monoidal
      have hu : u ⊗≫ κ ▷ 𝟙_ C = 𝟙 _ ⊗≫ 𝟙 _ := by
        calc u ⊗≫ κ ▷ 𝟙_ C
            = 𝟙 _ ⊗≫ (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
                𝟙_ C ◁ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ⊗≫ 𝟙 _ := by
              simp only [u, κ]; monoidal
          _ = _ := by rw [evaluation_coevaluation]; monoidal
      calc (ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ u ≫ joinedFamily k (𝟙_ C) X
          = 𝟙 _ ⊗≫ (((X ⊗ (Xᘁ : C)) ◁ u) ▷ 𝟙_ C ≫
              ((X ⊗ (Xᘁ : C)) ⊗ (((𝟙_ C)ᘁ : C) ⊗ 𝟙_ C)) ◁ η_ X (Xᘁ : C)) ⊗≫
              pairedFamily k X (𝟙_ C ⊗ X) (nestedPairing (𝟙_ C) X) := by
            simp only [joinedFamily]; monoidal
        _ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ (u ▷ 𝟙_ C ≫
              ((((𝟙_ C)ᘁ : C) ⊗ 𝟙_ C)) ◁ η_ X (Xᘁ : C)) ⊗≫
              (X ◁ ((Xᘁ : C) ⊗ ((𝟙_ C)ᘁ : C)) ◁ (λ_ X).inv ▷ (Xᘁ : C) ≫
              pairedFamily k X (𝟙_ C ⊗ X) (nestedPairing (𝟙_ C) X)) := by
            monoidal
        _ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ (𝟙_ C ◁ η_ X (Xᘁ : C) ≫
              (u ⊗≫ κ ▷ 𝟙_ C) ▷ (X ⊗ (Xᘁ : C))) ⊗≫ k X X := by
            rw [← hV' X (λ_ X).inv _ _ _ hq, pairedFamily_evaluation, ← whisker_exchange]
            monoidal
        _ = _ := by rw [hu]; monoidal
    rw [← hh]
    calc _ = 𝟙 _ ⊗≫ ((a ▷ 𝟙_ C) ≫ F ◁ u) ⊗≫ Θ (𝟙_ C) := by
          rw [← whisker_exchange]; simp only [u]; monoidal
      _ = _ := by monoidal
  rw [← side₁, side₂]

end Lyubashenko
