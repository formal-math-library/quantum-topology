/-
Two-sided duals in a braided monoidal category from a twist: the braiding turns a right dual
into a left dual, and a twisting automorphism corrects it so that mates agree and the pairing
is compatible with tensor products.
-/
import Canon.Lemmas.Pivotal.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Two-sided duals from a braiding and a twist

Let `(X, X')` be an exact pairing in a braided monoidal category, with coevaluation
`𝟙 ⟶ X ⊗ X'` and evaluation `X' ⊗ X ⟶ 𝟙`. Composing with the braiding gives an exact
pairing `(X', X)` (Mathlib's `BraidedCategory.exactPairing_swap`). For an automorphism `t`
of `X`, `Pivotal.twistedSwap X X' t` is that pairing re-scaled by `t`: its evaluation
`X ⊗ X' ⟶ 𝟙` is `t ⊗ 𝟙`, then the braiding, then the evaluation.

* `Pivotal.matesAgree_twistedSwap`: if the automorphisms are natural with respect to
  `f : X ⟶ Y`, the two mates of `f` agree.
* `Pivotal.matesAgree_twistedSwap_tensor`: if the automorphism of `X ⊗ Y` is the double
  braiding followed by the tensor product of the automorphisms of `X` and `Y` (the balancing
  axiom of a twist), then the twisted pairing of `X ⊗ Y`, for any dual of `X ⊗ Y`, agrees with
  the tensor product of the twisted pairings of `X` and of `Y`.

With these, the trace calculus of `Canon.Lemmas.Pivotal.Trace` applies to any braided monoidal
category with duals and a twist.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into a dual object is determined by its pairing with the evaluation. -/
theorem eq_of_whiskerLeft_comp_evaluation_eq {X X' W : C} [ExactPairing X' X] {g g' : W ⟶ X'}
    (h : X ◁ g ≫ ε_ X' X = X ◁ g' ≫ ε_ X' X) : g = g' := by
  have key : ∀ g : W ⟶ X', g = (λ_ W).inv ≫ η_ X' X ▷ W ≫ (α_ X' X W).hom ≫
      X' ◁ (X ◁ g ≫ ε_ X' X) ≫ (ρ_ X').hom := by
    intro g
    symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ X' X ▷ W ≫ (X' ⊗ X) ◁ g) ⊗≫ X' ◁ ε_ X' X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = g := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key g, key g', h]

variable [BraidedCategory C]

/-- A strand `Y` crossing a morphism `e : A ⊗ B ⟶ 𝟙`: braiding `Y` over `B` and then applying
`e` is the same as braiding `Y` under `A` first. -/
theorem whiskerLeft_braiding_comp_cap (A B Y : C) (e : A ⊗ B ⟶ 𝟙_ C) :
    A ◁ (β_ Y B).hom ≫ (α_ A B Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom =
      (α_ A Y B).inv ≫ (β_ Y A).inv ▷ B ≫ (α_ Y A B).hom ≫ Y ◁ e ≫ (ρ_ Y).hom := by
  have h1 : Y ◁ e ≫ (ρ_ Y).hom = (β_ Y (A ⊗ B)).hom ≫ e ▷ Y ≫ (λ_ Y).hom := by
    rw [← braiding_leftUnitor, braiding_naturality_right_assoc]
  rw [h1, braiding_tensor_right_hom]
  simp

/-- The evaluation of a pairing `(X, X')` precomposed with the braiding: the swapped
evaluation `X ⊗ X' ⟶ 𝟙`. -/
def swapEvaluation (X X' : C) [ExactPairing X X'] : X ⊗ X' ⟶ 𝟙_ C := (β_ X X').hom ≫ ε_ X X'

/-- Closing the unit object with any of its duals through the braiding gives the identity. -/
theorem coevaluation_comp_swapEvaluation_unit (Y : C) [ExactPairing (𝟙_ C) Y] :
    η_ (𝟙_ C) Y ≫ swapEvaluation (𝟙_ C) Y = 𝟙 (𝟙_ C) := by
  have h1 := ExactPairing.evaluation_coevaluation (𝟙_ C) Y
  have hc : (λ_ Y).hom ≫ (ρ_ Y).inv =
      (ρ_ (𝟙_ C ⊗ Y)).inv ≫ (α_ _ _ _).hom ≫ (λ_ (Y ⊗ 𝟙_ C)).hom := by
    monoidal
  dsimp only [swapEvaluation]
  calc
    _ = (ρ_ (𝟙_ C)).inv ≫ (η_ (𝟙_ C) Y ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ (𝟙_ C) Y) ≫
          (λ_ (𝟙_ C)).hom := by
      simp only [braiding_tensorUnit_left, Category.assoc]
      rw [reassoc_of% hc]
      simp
    _ = _ := by
      rw [h1]; simp [unitors_equal]

/-- Braiding `X ⊗ Y` over `X'` and then evaluating `X' ⊗ X`: the strand `Y` is braided under
`X`, and `X ⊗ X'` is closed by the swapped evaluation. -/
theorem braiding_tensor_comp_evaluation (X X' Y : C) [ExactPairing X X'] :
    (β_ (X ⊗ Y) X').hom ≫ (α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom =
      (β_ Y X).inv ▷ X' ≫ (α_ Y X X').hom ≫ Y ◁ swapEvaluation X X' ≫ (ρ_ Y).hom := by
  have h := whiskerLeft_braiding_comp_cap X X' Y (swapEvaluation X X')
  rw [braiding_tensor_left_hom]
  calc
    _ = (α_ X Y X').hom ≫ (X ◁ (β_ Y X').hom ≫ (α_ X X' Y).inv ≫ swapEvaluation X X' ▷ Y ≫
          (λ_ Y).hom) := by
      simp [swapEvaluation]
    _ = _ := by rw [h]; simp

/-- The tensor product `(X ⊗ Y) ⊗ (Y' ⊗ X') ⟶ 𝟙` of the swapped evaluations: the inner pair
`Y ⊗ Y'` is closed first. -/
def swapEvaluationTensor (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    (X ⊗ Y) ⊗ (Y' ⊗ X') ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ X ◁ (swapEvaluation Y Y' ▷ X') ⊗≫ swapEvaluation X X'

/-- The swapped evaluation of the tensor pairing differs from the tensor product of the
swapped evaluations by the double braiding. -/
theorem monodromy_comp_braiding_comp_tensor_evaluation (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] :
    monodromy X Y ▷ (Y' ⊗ X') ≫ (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫ ε_ (X ⊗ Y) (Y' ⊗ X') =
      swapEvaluationTensor X X' Y Y' := by
  have h1 := braiding_tensor_comp_evaluation X X' Y
  have h2 := braiding_tensor_comp_evaluation Y Y' X
  rw [ExactPairing.tensor_evaluation, braiding_tensor_right_hom]
  dsimp only [swapEvaluationTensor]
  calc
    _ = 𝟙 _ ⊗≫ monodromy X Y ▷ Y' ▷ X' ⊗≫ (β_ (X ⊗ Y) Y').hom ▷ X' ⊗≫
          Y' ◁ ((β_ (X ⊗ Y) X').hom ≫ (α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom) ⊗≫
          ε_ Y Y' := by
      monoidal
    _ = 𝟙 _ ⊗≫ monodromy X Y ▷ Y' ▷ X' ⊗≫ ((β_ (X ⊗ Y) Y').hom ≫ Y' ◁ (β_ Y X).inv) ▷ X' ⊗≫
          (Y' ⊗ Y) ◁ swapEvaluation X X' ⊗≫ ε_ Y Y' := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ (monodromy X Y ≫ (β_ Y X).inv) ▷ Y' ▷ X' ⊗≫ (β_ (Y ⊗ X) Y').hom ▷ X' ⊗≫
          ((Y' ⊗ Y) ◁ swapEvaluation X X' ≫ ε_ Y Y' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ X Y).hom ▷ Y' ▷ X' ⊗≫
          ((β_ (Y ⊗ X) Y').hom ≫ (α_ Y' Y X).inv ≫ ε_ Y Y' ▷ X ≫ (λ_ X).hom) ▷ X' ⊗≫
          swapEvaluation X X' := by
      rw [whisker_exchange]
      simp only [monodromy, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ≫ (β_ X Y).inv) ▷ Y' ▷ X' ⊗≫ X ◁ swapEvaluation Y Y' ▷ X' ⊗≫
          swapEvaluation X X' := by
      rw [h2]; monoidal
    _ = _ := by
      rw [Iso.hom_inv_id]; monoidal

/-- The pairing `(X', X)` obtained from a pairing `(X, X')` by the braiding and re-scaled by an
automorphism `t` of `X`: its evaluation `X ⊗ X' ⟶ 𝟙` is `t ⊗ 𝟙`, the braiding, and the
evaluation `X' ⊗ X ⟶ 𝟙`. -/
@[instance_reducible]
def twistedSwap (X X' : C) [ExactPairing X X'] (t : X ≅ X) : ExactPairing X' X :=
  letI := exactPairing_swap X X'
  exactPairingCongrRight t

/-- The evaluation of the twisted swapped pairing. -/
theorem twistedSwap_evaluation (X X' : C) [ExactPairing X X'] (t : X ≅ X) :
    @ExactPairing.evaluation C _ _ X' X (twistedSwap X X' t) =
      t.hom ▷ X' ≫ swapEvaluation X X' := rfl

/-- The coevaluation of the twisted swapped pairing. -/
theorem twistedSwap_coevaluation (X X' : C) [ExactPairing X X'] (t : X ≅ X) :
    @ExactPairing.coevaluation C _ _ X' X (twistedSwap X X' t) =
      (η_ X X' ≫ (β_ X' X).inv) ≫ X' ◁ t.inv := rfl

/-- For the twisted swapped pairings, the two mates of a morphism that commutes with the
twisting automorphisms agree. -/
theorem matesAgree_twistedSwap (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (tX : X ≅ X) (tY : Y ≅ Y) (f : X ⟶ Y) (h : tX.hom ≫ f = f ≫ tY.hom) :
    @MatesAgree C _ _ X X' Y Y' _ (twistedSwap X X' tX) _ (twistedSwap Y Y' tY) f := by
  let _ := twistedSwap X X' tX
  let _ := twistedSwap Y Y' tY
  apply eq_of_whiskerLeft_comp_evaluation_eq (X := X) (X' := X')
  rw [leftMate_evaluation X X' Y Y' f, twistedSwap_evaluation, twistedSwap_evaluation]
  dsimp only [swapEvaluation]
  calc
    _ = tX.hom ▷ Y' ≫ (X ◁ rightMate X X' Y Y' f ≫ (β_ X X').hom) ≫ ε_ X X' := by
      rw [whisker_exchange_assoc]; simp
    _ = tX.hom ▷ Y' ≫ (β_ X Y').hom ≫ (rightMate X X' Y Y' f ▷ X ≫ ε_ X X') := by
      rw [braiding_naturality_right]; simp
    _ = (tX.hom ≫ f) ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' := by
      rw [rightMate_evaluation X X' Y Y' f]; simp
    _ = _ := by
      rw [h]; simp

/-- Tensor compatibility of the twisted swapped pairings. Let `Z` be any dual of `X ⊗ Y`, and
let the automorphism `tXY` of `X ⊗ Y` be the double braiding followed by `tX ⊗ tY`. Then the
twisted swapped pairing `(Z, X ⊗ Y)` and the tensor product `(Y' ⊗ X', X ⊗ Y)` of the twisted
swapped pairings of `Y` and of `X` give the same identification of `Y' ⊗ X'` with `Z` as the
original pairings do: the two mates of the identity of `X ⊗ Y` agree. -/
theorem matesAgree_twistedSwap_tensor (X X' Y Y' Z : C) [ExactPairing X X'] [ExactPairing Y Y']
    [ExactPairing (X ⊗ Y) Z] (tX : X ≅ X) (tY : Y ≅ Y) (tXY : X ⊗ Y ≅ X ⊗ Y)
    (h : tXY.hom = monodromy X Y ≫ (tX.hom ⊗ₘ tY.hom)) :
    @MatesAgree C _ _ (X ⊗ Y) Z (X ⊗ Y) (Y' ⊗ X') _ (twistedSwap (X ⊗ Y) Z tXY) _
      (@ExactPairing.tensor C _ _ Y' X' Y X (twistedSwap Y Y' tY) (twistedSwap X X' tX))
      (𝟙 (X ⊗ Y)) := by
  let _ := twistedSwap X X' tX
  let _ := twistedSwap Y Y' tY
  let _ := twistedSwap (X ⊗ Y) Z tXY
  have hcomm : monodromy X Y ≫ (tX.hom ⊗ₘ tY.hom) = (tX.hom ⊗ₘ tY.hom) ≫ monodromy X Y := by
    rw [tensorHom_def, Category.assoc, monodromy_naturality_right, ← Category.assoc,
      ← Category.assoc, monodromy_naturality_left]
  apply eq_of_whiskerLeft_comp_evaluation_eq (X := X ⊗ Y) (X' := Z)
  rw [leftMate_evaluation (X ⊗ Y) Z (X ⊗ Y) (Y' ⊗ X') (𝟙 (X ⊗ Y)), twistedSwap_evaluation,
    ExactPairing.tensor_evaluation, twistedSwap_evaluation, twistedSwap_evaluation,
    show swapEvaluation (X ⊗ Y) Z = (β_ (X ⊗ Y) Z).hom ≫ ε_ (X ⊗ Y) Z from rfl]
  calc
    _ = tXY.hom ▷ (Y' ⊗ X') ≫
          ((X ⊗ Y) ◁ rightMate (X ⊗ Y) Z (X ⊗ Y) (Y' ⊗ X') (𝟙 (X ⊗ Y)) ≫ (β_ (X ⊗ Y) Z).hom) ≫
          ε_ (X ⊗ Y) Z := by
      rw [whisker_exchange_assoc]; simp
    _ = tXY.hom ▷ (Y' ⊗ X') ≫ (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫
          (rightMate (X ⊗ Y) Z (X ⊗ Y) (Y' ⊗ X') (𝟙 (X ⊗ Y)) ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) Z) := by
      rw [braiding_naturality_right]; simp
    _ = (tX.hom ⊗ₘ tY.hom) ▷ (Y' ⊗ X') ≫ (monodromy X Y ▷ (Y' ⊗ X') ≫
          (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫ ε_ (X ⊗ Y) (Y' ⊗ X')) := by
      rw [rightMate_evaluation (X ⊗ Y) Z (X ⊗ Y) (Y' ⊗ X') (𝟙 (X ⊗ Y)), h, hcomm]; simp
    _ = (tX.hom ⊗ₘ tY.hom) ▷ (Y' ⊗ X') ≫ swapEvaluationTensor X X' Y Y' := by
      rw [monodromy_comp_braiding_comp_tensor_evaluation]
    _ = 𝟙 _ ⊗≫ (tX.hom ▷ ((Y ⊗ Y') ⊗ X') ≫
          X ◁ ((tY.hom ▷ Y' ≫ swapEvaluation Y Y') ▷ X')) ⊗≫ swapEvaluation X X' := by
      dsimp only [swapEvaluationTensor]
      rw [tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((tY.hom ▷ Y' ≫ swapEvaluation Y Y') ▷ X') ⊗≫
          (tX.hom ▷ X' ≫ swapEvaluation X X') := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      monoidal

/-- Let `X'` be a right dual of `X`, `tX` an automorphism of `X` and `tX'` an endomorphism of
`X'`. If the evaluation absorbs the double braiding followed by `tX' ⊗ tX`, then `tX'`, the
double braiding and the evaluation compose to the inverse of `tX` followed by the
evaluation. -/
theorem whiskerRight_comp_monodromy_comp_evaluation (X X' : C) [ExactPairing X X']
    (tX : X ≅ X) (tX' : X' ⟶ X')
    (h : monodromy X' X ≫ (tX' ⊗ₘ tX.hom) ≫ ε_ X X' = ε_ X X') :
    tX' ▷ X ≫ monodromy X' X ≫ ε_ X X' = X' ◁ tX.inv ≫ ε_ X X' := by
  have hcomm : monodromy X' X ≫ (tX' ⊗ₘ tX.hom) =
      X' ◁ tX.hom ≫ tX' ▷ X ≫ monodromy X' X := by
    rw [tensorHom_def', ← Category.assoc, ← monodromy_naturality_right, Category.assoc,
      ← monodromy_naturality_left]
  rw [← Category.assoc, hcomm] at h
  calc
    _ = X' ◁ (tX.inv ≫ tX.hom) ≫ tX' ▷ X ≫ monodromy X' X ≫ ε_ X X' := by
      simp
    _ = X' ◁ tX.inv ≫ ((X' ◁ tX.hom ≫ tX' ▷ X ≫ monodromy X' X) ≫ ε_ X X') := by
      simp
    _ = _ := by rw [h]

end Pivotal
