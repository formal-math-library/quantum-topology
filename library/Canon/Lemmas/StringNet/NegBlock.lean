import Canon.Lemmas.StringNet.NegConvRotation
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Two legs of a vertex with a strand of a loop between them, taken as one leg

When a vertex of valency two is erased from a cell decomposition, the loop around that vertex
runs between the two strands that are made one strand. At the two ends of the new strand the
two legs of the old graph, with the strand of the loop between them, become one leg.

This file has the two morphisms that relate the two legs to the one leg: `StringNet.splitLeg`
separates two adjacent strands of a leg by the two strands of a morphism `κ : 𝟙 ⟶ A ⊗ A'`, and
`StringNet.joinLeg` contracts the two strands between two legs by a pairing `e : A ⊗ A' ⟶ 𝟙`.
The main result, `StringNet.splitLeg_comp_negConv_tensorHom_negConv`, is the identity at the
end where the strands arrive as duals: the two legs, separated by the coevaluation of `A` and
identified with the duals of the two strands with loops by `StringNet.negConv`, are the one leg
identified by `StringNet.negConv` with the dual of the product strand, followed by the dual of
the contraction by the pivotal evaluation of `A`.

## Main results

* `StringNet.splitLeg_comp_joinLeg`: splitting by `κ` and joining by `e` inserts `κ ≫ e`.
* `StringNet.splitLeg_comp_negConv_tensorHom_negConv`: the identity at the negative end.
* `StringNet.coevaluation_comp_pivotalEvaluation_eq_smul`: in a spherical category whose unit
  object has only scalar endomorphisms, the coevaluation of `A` followed by the pivotal
  evaluation is the dimension of `A`.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The contraction of two legs dressed by strands on both sides against their duals, with a
morphism `κ : 𝟙 ⟶ A ⊗ A'` between the two legs: when `κ` and `eA` satisfy the zigzag identity,
the pairs of strands may be contracted one after the other from the inside, or the strands
`A ⊗ A'` between the dual legs first. -/
theorem nestedContraction_eq {T' T Z₂' Z₂ Z₁' Z₁ A A' S S' : C} (κ : 𝟙_ C ⟶ A ⊗ A')
    (eA : A' ⊗ A ⟶ 𝟙_ C) (hz : κ ▷ A ⊗≫ A ◁ eA = ⊗𝟙.hom) (pS : S ⊗ S' ⟶ 𝟙_ C)
    (e₁ : Z₁' ⊗ Z₁ ⟶ 𝟙_ C) (pA : A ⊗ A' ⟶ 𝟙_ C) (e₂ : Z₂' ⊗ Z₂ ⟶ 𝟙_ C) (eT : T' ⊗ T ⟶ 𝟙_ C) :
    (𝟙 _ ⊗≫ ((T' ⊗ Z₂') ◁ κ) ▷ (((((((Z₁' ⊗ S) ⊗ S') ⊗ Z₁) ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        (((((T' ⊗ Z₂') ⊗ A) ⊗ A') ⊗ Z₁') ◁ pS) ▷ ((((Z₁ ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        ((((T' ⊗ Z₂') ⊗ A) ⊗ A') ◁ e₁) ▷ (((A ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        (((T' ⊗ Z₂') ⊗ A) ◁ eA) ▷ ((A' ⊗ Z₂) ⊗ T) ⊗≫ ((T' ⊗ Z₂') ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫
        (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ :
      ((T' ⊗ (Z₂' ⊗ Z₁')) ⊗ S) ⊗ (((S' ⊗ Z₁) ⊗ A) ⊗ ((A' ⊗ Z₂) ⊗ T)) ⟶ 𝟙_ C) =
      𝟙 _ ⊗≫ ((((((T' ⊗ Z₂') ⊗ Z₁') ⊗ S) ⊗ S') ⊗ Z₁) ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫
        (((T' ⊗ Z₂') ⊗ Z₁') ◁ pS) ▷ ((Z₁ ⊗ Z₂) ⊗ T) ⊗≫ ((T' ⊗ Z₂') ◁ e₁) ▷ (Z₂ ⊗ T) ⊗≫
        (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
  have hR : (𝟙 _ ⊗≫ ((((((T' ⊗ Z₂') ⊗ Z₁') ⊗ S) ⊗ S') ⊗ Z₁) ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫
        (((T' ⊗ Z₂') ⊗ Z₁') ◁ pS) ▷ ((Z₁ ⊗ Z₂) ⊗ T) ⊗≫ ((T' ⊗ Z₂') ◁ e₁) ▷ (Z₂ ⊗ T) ⊗≫
        (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ :
      ((T' ⊗ (Z₂' ⊗ Z₁')) ⊗ S) ⊗ (((S' ⊗ Z₁) ⊗ A) ⊗ ((A' ⊗ Z₂) ⊗ T)) ⟶ 𝟙_ C) =
      𝟙 _ ⊗≫ (((T' ⊗ Z₂') ⊗ Z₁') ◁ pS) ▷ ((((Z₁ ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        ((T' ⊗ Z₂') ◁ e₁) ▷ (((A ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫ ((T' ⊗ Z₂') ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫
        (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (((((T' ⊗ Z₂') ⊗ Z₁') ⊗ (S ⊗ S')) ⊗ Z₁) ◁ (pA ▷ (Z₂ ⊗ T)) ≫
          (((((T' ⊗ Z₂') ⊗ Z₁') ◁ pS) ▷ Z₁ ⊗≫ (T' ⊗ Z₂') ◁ e₁)) ▷ ((𝟙_ C) ⊗ (Z₂ ⊗ T))) ⊗≫
          (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((((((T' ⊗ Z₂') ⊗ Z₁') ◁ pS) ▷ Z₁ ⊗≫ (T' ⊗ Z₂') ◁ e₁)) ▷ ((A ⊗ A') ⊗ (Z₂ ⊗ T)) ≫
          ((T' ⊗ Z₂') ⊗ (𝟙_ C)) ◁ (pA ▷ (Z₂ ⊗ T))) ⊗≫ (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  rw [hR]
  calc
    _ = 𝟙 _ ⊗≫ (((T' ⊗ Z₂') ◁ κ) ▷ ((Z₁' ⊗ (S ⊗ S')) ⊗ ((((Z₁ ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T)) ≫
        ((T' ⊗ Z₂') ⊗ (A ⊗ A')) ◁ (((Z₁' ◁ pS) ▷ ((((Z₁ ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        e₁ ▷ (((A ⊗ A') ⊗ Z₂) ⊗ T)))) ⊗≫ (((T' ⊗ Z₂') ⊗ A) ◁ eA) ▷ ((A' ⊗ Z₂) ⊗ T) ⊗≫
        ((T' ⊗ Z₂') ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫ (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (((T' ⊗ Z₂') ⊗ (𝟙_ C)) ◁ (((Z₁' ◁ pS) ▷ ((((Z₁ ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        e₁ ▷ (((A ⊗ A') ⊗ Z₂) ⊗ T))) ≫ ((T' ⊗ Z₂') ◁ κ) ▷ ((𝟙_ C) ⊗ (((A ⊗ A') ⊗ Z₂) ⊗ T))) ⊗≫
        (((T' ⊗ Z₂') ⊗ A) ◁ eA) ▷ ((A' ⊗ Z₂) ⊗ T) ⊗≫ ((T' ⊗ Z₂') ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫
        (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((T' ⊗ Z₂') ⊗ Z₁') ◁ pS) ▷ ((((Z₁ ⊗ A) ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        ((T' ⊗ Z₂') ◁ e₁) ▷ (((A ⊗ A') ⊗ Z₂) ⊗ T) ⊗≫
        ((T' ⊗ Z₂') ◁ (κ ▷ A ⊗≫ A ◁ eA)) ▷ ((A' ⊗ Z₂) ⊗ T) ⊗≫
        ((T' ⊗ Z₂') ◁ pA) ▷ (Z₂ ⊗ T) ⊗≫ (T' ◁ e₂) ▷ T ⊗≫ eT ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [hz]
      monoidal

/-- Two adjacent strands `Z`, `Z'` of a leg between the strands `P` and `S` are separated by
the two strands of a morphism `κ : 𝟙 ⟶ A ⊗ A'`: the leg becomes the two legs `(P ⊗ Z) ⊗ A` and
`(A' ⊗ Z') ⊗ S`. -/
def splitLeg {A A' : C} (κ : 𝟙_ C ⟶ A ⊗ A') (P Z Z' S : C) :
    (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ ((P ⊗ Z) ⊗ A) ⊗ ((A' ⊗ Z') ⊗ S) :=
  𝟙 _ ⊗≫ (P ⊗ Z) ◁ κ ▷ (Z' ⊗ S) ⊗≫ 𝟙 _

/-- The two legs `(P ⊗ Z) ⊗ A` and `(A' ⊗ Z') ⊗ S` are made one leg by the pairing
`e : A ⊗ A' ⟶ 𝟙` of the strands between them. -/
def joinLeg {A A' : C} (e : A ⊗ A' ⟶ 𝟙_ C) (P Z Z' S : C) :
    ((P ⊗ Z) ⊗ A) ⊗ ((A' ⊗ Z') ⊗ S) ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S :=
  𝟙 _ ⊗≫ (P ⊗ Z) ◁ e ▷ (Z' ⊗ S) ⊗≫ 𝟙 _

/-- Splitting a leg by `κ` and joining the two legs by `e` inserts the composite `κ ≫ e`. -/
theorem splitLeg_comp_joinLeg {A A' : C} (κ : 𝟙_ C ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ C)
    (P Z Z' S : C) :
    splitLeg κ P Z Z' S ≫ joinLeg e P Z Z' S =
      𝟙 _ ⊗≫ (P ⊗ Z) ◁ (κ ≫ e) ▷ (Z' ⊗ S) ⊗≫ 𝟙 _ := by
  dsimp only [splitLeg, joinLeg]
  monoidal

/-- Morphisms into the two left factors of a nested evaluation may be absorbed in the two
evaluations. -/
theorem tensorHom_whiskerRight_comp_nestEval {P₂ P₁ Q₁ Q₂ R₂ R₁ : C} (f₂ : R₂ ⟶ P₂)
    (f₁ : R₁ ⟶ P₁) (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C) :
    (f₂ ⊗ₘ f₁) ▷ (Q₁ ⊗ Q₂) ≫ nestEval ev₂ ev₁ = nestEval (f₂ ▷ Q₂ ≫ ev₂) (f₁ ▷ Q₁ ≫ ev₁) := by
  calc
    _ = 𝟙 _ ⊗≫ (f₂ ▷ (R₁ ⊗ Q₁) ≫ P₂ ◁ (f₁ ▷ Q₁ ≫ ev₁)) ▷ Q₂ ⊗≫ ev₂ := by
      rw [tensorHom_def]
      dsimp only [nestEval]
      monoidal
    _ = 𝟙 _ ⊗≫ (R₂ ◁ (f₁ ▷ Q₁ ≫ ev₁) ≫ f₂ ▷ 𝟙_ C) ▷ Q₂ ⊗≫ ev₂ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [nestEval]
      monoidal

end Monoidal

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pairing `negPairing` after a morphism into the dual of the colour of the middle
strand. -/
theorem whiskerLeft_whiskerRight_comp_negPairing (T Z H : C) {W : C} (r : W ⟶ (Zᘁ : C)) :
    (((Tᘁ : C) ◁ r) ▷ H) ▷ (((Hᘁ : C) ⊗ Z) ⊗ T) ≫ negPairing T Z H =
      𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ W) ◁ pivotalEvaluation H ▷ (Z ⊗ T) ⊗≫
        (Tᘁ : C) ◁ (r ▷ Z ≫ ε_ Z (Zᘁ : C)) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
  rw [negPairing_eq]
  calc
    _ = 𝟙 _ ⊗≫ (((Tᘁ : C) ◁ r) ▷ ((H ⊗ (Hᘁ : C)) ⊗ (Z ⊗ T)) ≫
          ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ (pivotalEvaluation H ▷ (Z ⊗ T))) ⊗≫
          (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (((Tᘁ : C) ⊗ W) ◁ (pivotalEvaluation H ▷ (Z ⊗ T)) ≫
          ((Tᘁ : C) ◁ r) ▷ (𝟙_ C ⊗ (Z ⊗ T))) ⊗≫
          (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [← whisker_exchange]
    _ = _ := by
      monoidal

/-- Two legs that arrive as duals, with the strand of a loop coloured `A` between them, taken
as one leg. The leg `(Tᘁ ⊗ (Z₂ᘁ ⊗ Z₁ᘁ)) ⊗ S` is split by the coevaluation of `A`, the two legs
are identified by `negConv` with the duals of the strands `(Aᘁ ⊗ Z₂) ⊗ T` and `(Sᘁ ⊗ Z₁) ⊗ A`,
and these are taken as the dual of the product of the two strands. The result is the leg
identified by `negConv` with the dual of the strand `(Sᘁ ⊗ (Z₁ ⊗ Z₂)) ⊗ T`, followed by the dual
of the contraction of the strands `A ⊗ Aᘁ` by the pivotal evaluation. -/
theorem splitLeg_comp_negConv_tensorHom_negConv (T Z₁ Z₂ A S : C) :
    splitLeg (η_ A (Aᘁ : C)) (Tᘁ : C) (Z₂ᘁ : C) (Z₁ᘁ : C) S ≫
        (negConv T Z₂ A ⊗ₘ negConv A Z₁ S) ≫
        (rightDualTensorIso (((Sᘁ : C) ⊗ Z₁) ⊗ A) (((Aᘁ : C) ⊗ Z₂) ⊗ T)).inv =
      ((Tᘁ : C) ◁ (rightDualTensorIso Z₁ Z₂).inv) ▷ S ≫ negConv T (Z₁ ⊗ Z₂) S ≫
        (joinLeg (pivotalEvaluation A) (Sᘁ : C) Z₁ Z₂ T)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq
    (B := (((Sᘁ : C) ⊗ Z₁) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Z₂) ⊗ T))
  have hL : (splitLeg (η_ A (Aᘁ : C)) (Tᘁ : C) (Z₂ᘁ : C) (Z₁ᘁ : C) S ≫
        (negConv T Z₂ A ⊗ₘ negConv A Z₁ S) ≫
        (rightDualTensorIso (((Sᘁ : C) ⊗ Z₁) ⊗ A) (((Aᘁ : C) ⊗ Z₂) ⊗ T)).inv) ▷
          ((((Sᘁ : C) ⊗ Z₁) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Z₂) ⊗ T)) ≫
        ε_ ((((Sᘁ : C) ⊗ Z₁) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Z₂) ⊗ T)) _ =
      splitLeg (η_ A (Aᘁ : C)) (Tᘁ : C) (Z₂ᘁ : C) (Z₁ᘁ : C) S ▷
          ((((Sᘁ : C) ⊗ Z₁) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Z₂) ⊗ T)) ≫
        nestEval (negPairing T Z₂ A) (negPairing A Z₁ S) := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightDualTensorIso_inv_comp_evaluation, tensorHom_whiskerRight_comp_nestEval,
      negConv_whiskerRight_comp_evaluation, negConv_whiskerRight_comp_evaluation]
  have hR : (((Tᘁ : C) ◁ (rightDualTensorIso Z₁ Z₂).inv) ▷ S ≫ negConv T (Z₁ ⊗ Z₂) S ≫
        (joinLeg (pivotalEvaluation A) (Sᘁ : C) Z₁ Z₂ T)ᘁ) ▷
          ((((Sᘁ : C) ⊗ Z₁) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Z₂) ⊗ T)) ≫
        ε_ ((((Sᘁ : C) ⊗ Z₁) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Z₂) ⊗ T)) _ =
      (((Tᘁ : C) ⊗ ((Z₂ᘁ : C) ⊗ (Z₁ᘁ : C))) ⊗ S) ◁
          joinLeg (pivotalEvaluation A) (Sᘁ : C) Z₁ Z₂ T ≫
        (((Tᘁ : C) ◁ (rightDualTensorIso Z₁ Z₂).inv) ▷ S) ▷ (((Sᘁ : C) ⊗ (Z₁ ⊗ Z₂)) ⊗ T) ≫
        negPairing T (Z₁ ⊗ Z₂) S := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
      negConv_whiskerRight_comp_evaluation, ← whisker_exchange_assoc]
  rw [hL, hR, whiskerLeft_whiskerRight_comp_negPairing, rightDualTensorIso_inv_comp_evaluation,
    negPairing_eq, negPairing_eq]
  have key := nestedContraction_eq (η_ A (Aᘁ : C)) (ε_ A (Aᘁ : C))
    (ExactPairing.evaluation_coevaluation'' (X := A) (Y := (Aᘁ : C))) (pivotalEvaluation S)
    (ε_ Z₁ (Z₁ᘁ : C)) (pivotalEvaluation A) (ε_ Z₂ (Z₂ᘁ : C)) (ε_ T (Tᘁ : C))
  refine Eq.trans ?_ (key.trans ?_)
  · dsimp only [splitLeg, nestEval]
    monoidal
  · dsimp only [joinLeg, nestEval]
    monoidal


/-- The coevaluation of `A` followed by the pivotal evaluation is the right trace of the
identity of `A`. -/
theorem coevaluation_comp_pivotalEvaluation (A : C) :
    η_ A (Aᘁ : C) ≫ pivotalEvaluation A = PivotalCategoryB.rightTrace (𝟙 A) := by
  dsimp only [pivotalEvaluation, PivotalCategoryB.rightTrace]
  rw [Category.id_comp]

end Pivotal

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Splitting a leg by `κ` and joining the two legs by `e` is a scalar when `κ ≫ e` is. -/
theorem splitLeg_comp_joinLeg_of_comp_eq_smul [MonoidalPreadditive C] [MonoidalLinear k C]
    {A A' : C} (κ : 𝟙_ C ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ C) (c : k) (h : κ ≫ e = c • 𝟙 (𝟙_ C))
    (P Z Z' S : C) :
    splitLeg κ P Z Z' S ≫ joinLeg e P Z Z' S = c • 𝟙 ((P ⊗ (Z ⊗ Z')) ⊗ S) := by
  have h1 : (P ⊗ Z) ◁ (c • 𝟙 (𝟙_ C)) ▷ (Z' ⊗ S) = c • ((P ⊗ Z) ◁ 𝟙 (𝟙_ C) ▷ (Z' ⊗ S)) := by
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  have h2 : (𝟙 _ ⊗≫ (P ⊗ Z) ◁ 𝟙 (𝟙_ C) ▷ (Z' ⊗ S) ⊗≫ 𝟙 _ :
      (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S) = 𝟙 _ := by
    monoidal
  have h3 : (𝟙 _ ⊗≫ (c • ((P ⊗ Z) ◁ 𝟙 (𝟙_ C) ▷ (Z' ⊗ S))) ⊗≫ 𝟙 _ :
      (P ⊗ (Z ⊗ Z')) ⊗ S ⟶ (P ⊗ (Z ⊗ Z')) ⊗ S) =
      c • (𝟙 _ ⊗≫ (P ⊗ Z) ◁ 𝟙 (𝟙_ C) ▷ (Z' ⊗ S) ⊗≫ 𝟙 _) := by
    simp only [monoidalComp, Linear.comp_smul, Linear.smul_comp]
  rw [splitLeg_comp_joinLeg, h, h1, h3, h2]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- In a spherical category whose unit object has only scalar endomorphisms, the coevaluation
of `A` followed by the pivotal evaluation is the dimension of `A`. -/
theorem coevaluation_comp_pivotalEvaluation_eq_smul [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (A : C) :
    η_ A (Aᘁ : C) ≫ pivotalEvaluation A = PivotalCategoryB.scalarDim k A • 𝟙 (𝟙_ C) := by
  rw [coevaluation_comp_pivotalEvaluation, ← IsSpherical.leftTrace_eq_rightTrace]
  exact (TensorCat.endScalar_smul_id_eq hunit _).symm

end Linear

end StringNet
