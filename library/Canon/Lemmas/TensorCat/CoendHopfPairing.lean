import Canon.Lemmas.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.DualCoendMul

/-!
# The pairing of the coend is a Hopf pairing

Let `F = ∫ X ⊗ X∨` be the coend of a braided monoidal category `C` with duals, in a braided category
in which tensoring with an object on either side is a left adjoint, with its Hopf algebra structure
and its pairing `ω : F ⊗ F ⟶ 𝟙`, which links two evaluations by a double braiding.  Then `ω` is a
Hopf pairing: it turns the product of `F` into its coproduct and the unit into the counit.  With
`z₁ ⊗ z₂` for the coproduct of `z`,
`ω (x y, z) = ω (y, z₁) ω (x, z₂)`, `ω (x, y z) = ω (x₂, y) ω (x₁, z)` and
`ω (1, z) = ε (z) = ω (z, 1)`.

The proof takes place in `C`: the linked evaluations are an action of `M ⊗ M∨` on the strand `Y` of
`Y ⊗ Y∨`, or on the strand `X∨` of `X ⊗ X∨`, and these actions are those of an algebra.

## Main definitions

* `TensorCat.monodromyAction`, `TensorCat.monodromyRightAction`: the two actions.

## Main results

* `TensorCat.IsPairingOfCoend.mul_whiskerRight_comp`: the pairing with a product on the left.
* `TensorCat.IsPairingOfCoend.whiskerLeft_mul_comp`: the pairing with a product on the right.
* `TensorCat.IsPairingOfCoend.one_whiskerRight_comp`: the pairing with the unit on the left.
* `TensorCat.IsPairingOfCoend.whiskerLeft_one_comp`: the pairing with the unit on the right.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

section Monodromy

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- The action of `M ⊗ M∨` on an object `Y`: the double braiding of `M∨` with `Y`, and then the
evaluation of `M`. -/
def monodromyAction (M Y : C) : (M ⊗ (ᘁM : C)) ⊗ Y ⟶ Y :=
  (α_ M (ᘁM : C) Y).hom ≫ M ◁ ((β_ (ᘁM : C) Y).hom ≫ (β_ Y (ᘁM : C)).hom) ≫
    (α_ M (ᘁM : C) Y).inv ≫ ε_ (ᘁM : C) M ▷ Y ≫ (λ_ Y).hom

/-- The action of `M ⊗ M∨` on an object `V` from the right: the double braiding of `V` with `M`, and
then the evaluation of `M`. -/
def monodromyRightAction (V M : C) : V ⊗ (M ⊗ (ᘁM : C)) ⟶ V :=
  (α_ V M (ᘁM : C)).inv ≫ ((β_ V M).hom ≫ (β_ M V).hom) ▷ (ᘁM : C) ≫
    (α_ V M (ᘁM : C)).hom ≫ V ◁ ε_ (ᘁM : C) M ≫ (ρ_ V).hom

omit [LeftRigidCategory C] in
/-- The double braiding of a tensor product `A ⊗ B` with `Y`. -/
theorem doubleBraiding_tensor_left (A B Y : C) :
    (β_ (A ⊗ B) Y).hom ≫ (β_ Y (A ⊗ B)).hom =
      𝟙 _ ⊗≫ A ◁ (β_ B Y).hom ⊗≫ ((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B ⊗≫ A ◁ (β_ Y B).hom ⊗≫ 𝟙 _ := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

omit [LeftRigidCategory C] in
/-- The double braiding of `V` with a tensor product `A ⊗ B`. -/
theorem doubleBraiding_tensor_right (V A B : C) :
    (β_ V (A ⊗ B)).hom ≫ (β_ (A ⊗ B) V).hom =
      𝟙 _ ⊗≫ (β_ V A).hom ▷ B ⊗≫ A ◁ ((β_ V B).hom ≫ (β_ B V).hom) ⊗≫ (β_ A V).hom ▷ B ⊗≫ 𝟙 _ := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- The action is that of an algebra: a product of two factors acts as the second and then the
first. -/
theorem braid_whiskerRight_comp_monodromyAction (L M Y : C) :
    dualCoendBraidLM L M ▷ Y ≫ monodromyAction (L ⊗ M) Y =
      (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ monodromyAction M Y ≫ monodromyAction L Y := by
  have h₁ : (leftDualTensorIso L M).inv ▷ Y ≫ (β_ (ᘁ(L ⊗ M) : C) Y).hom ≫
      (β_ Y (ᘁ(L ⊗ M) : C)).hom = ((β_ ((ᘁM : C) ⊗ (ᘁL : C)) Y).hom ≫
        (β_ Y ((ᘁM : C) ⊗ (ᘁL : C))).hom) ≫ (leftDualTensorIso L M).inv ▷ Y :=
    whiskerRight_comp_doubleBraiding _ Y
  calc _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ Y) ⊗≫
          (L ⊗ M) ◁ ((leftDualTensorIso L M).inv ▷ Y ≫ (β_ (ᘁ(L ⊗ M) : C) Y).hom ≫
            (β_ Y (ᘁ(L ⊗ M) : C)).hom) ⊗≫ ε_ (ᘁ(L ⊗ M) : C) (L ⊗ M) ▷ Y ⊗≫ 𝟙 _ := by
        unfold dualCoendBraidLM monodromyAction; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ Y) ⊗≫
          (L ⊗ M) ◁ ((β_ ((ᘁM : C) ⊗ (ᘁL : C)) Y).hom ≫ (β_ Y ((ᘁM : C) ⊗ (ᘁL : C))).hom) ⊗≫
            ((L ⊗ M) ◁ (leftDualTensorIso L M).inv ≫ ε_ (ᘁ(L ⊗ M) : C) (L ⊗ M)) ▷ Y ⊗≫ 𝟙 _ := by
        rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ Y) ⊗≫
          L ◁ ((M ⊗ (ᘁM : C)) ◁ (β_ (ᘁL : C) Y).hom) ⊗≫
            L ◁ (M ◁ (((β_ (ᘁM : C) Y).hom ≫ (β_ Y (ᘁM : C)).hom) ▷ (ᘁL : C))) ⊗≫
              L ◁ ((M ⊗ (ᘁM : C)) ◁ (β_ Y (ᘁL : C)).hom ≫ ε_ (ᘁM : C) M ▷ ((ᘁL : C) ⊗ Y)) ⊗≫
                ε_ (ᘁL : C) L ▷ Y ⊗≫ 𝟙 _ := by
        rw [leftDualTensorIso_inv_comp_evaluation, doubleBraiding_tensor_left]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) ((M ⊗ (ᘁM : C)) ⊗ Y)).hom ≫ monodromyAction M Y ▷ (ᘁL : C) ≫
          (β_ Y (ᘁL : C)).hom) ⊗≫ ε_ (ᘁL : C) L ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, BraidedCategory.braiding_tensor_right_hom (ᘁL : C) _ Y]
        unfold monodromyAction; monoidal
    _ = _ := by
        rw [← BraidedCategory.braiding_naturality_right_assoc]
        unfold monodromyAction; monoidal

/-- The action from the right is that of an algebra: a product of two factors acts as the first and
then the second. -/
theorem whiskerLeft_braid_comp_monodromyRightAction (V M N : C) :
    V ◁ dualCoendBraidLM M N ≫ monodromyRightAction V (M ⊗ N) =
      (α_ _ _ _).inv ≫ monodromyRightAction V M ▷ (N ⊗ (ᘁN : C)) ≫ monodromyRightAction V N := by
  have h₁ : V ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ≫ (α_ _ _ _).inv ≫
      monodromyRightAction V N ▷ (ᘁM : C) =
        (α_ _ _ _).inv ≫ (β_ (ᘁM : C) V).inv ▷ (N ⊗ (ᘁN : C)) ≫ (α_ _ _ _).hom ≫
          (ᘁM : C) ◁ monodromyRightAction V N ≫ (β_ (ᘁM : C) V).hom := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
  have h₂ : M ◁ (β_ (ᘁM : C) V).hom ≫ (α_ _ _ _).inv ≫ (β_ M V).hom ▷ (ᘁM : C) ≫ (α_ _ _ _).hom ≫
      V ◁ ε_ (ᘁM : C) M = (α_ _ _ _).inv ≫ ε_ (ᘁM : C) M ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv := by
    rw [braiding_whiskerRight_comp_evaluation]
    simp
  calc _ = 𝟙 _ ⊗≫ V ◁ (M ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom) ⊗≫
          ((V ⊗ (M ⊗ N)) ◁ (leftDualTensorIso M N).inv ≫
            ((β_ V (M ⊗ N)).hom ≫ (β_ (M ⊗ N) V).hom) ▷ (ᘁ(M ⊗ N) : C)) ⊗≫
              V ◁ ε_ (ᘁ(M ⊗ N) : C) (M ⊗ N) ⊗≫ 𝟙 _ := by
        unfold dualCoendBraidLM monodromyRightAction; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (M ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom) ⊗≫
          ((β_ V (M ⊗ N)).hom ≫ (β_ (M ⊗ N) V).hom) ▷ ((ᘁN : C) ⊗ (ᘁM : C)) ⊗≫
            V ◁ ((M ⊗ N) ◁ (leftDualTensorIso M N).inv ≫ ε_ (ᘁ(M ⊗ N) : C) (M ⊗ N)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((V ⊗ M) ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ≫
          (β_ V M).hom ▷ ((N ⊗ (ᘁN : C)) ⊗ (ᘁM : C))) ⊗≫
            M ◁ (((β_ V N).hom ≫ (β_ N V).hom) ▷ ((ᘁN : C) ⊗ (ᘁM : C))) ⊗≫
              ((β_ M V).hom ▷ (N ⊗ (ᘁN : C)) ≫ (V ⊗ M) ◁ ε_ (ᘁN : C) N) ▷ (ᘁM : C) ⊗≫
                V ◁ ε_ (ᘁM : C) M ⊗≫ 𝟙 _ := by
        rw [leftDualTensorIso_inv_comp_evaluation, doubleBraiding_tensor_right]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V M).hom ▷ ((ᘁM : C) ⊗ (N ⊗ (ᘁN : C))) ⊗≫
          M ◁ (V ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ≫ (α_ _ _ _).inv ≫
            monodromyRightAction V N ▷ (ᘁM : C)) ⊗≫
              (β_ M V).hom ▷ (ᘁM : C) ⊗≫ V ◁ ε_ (ᘁM : C) M ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (β_ V M).hom (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom,
          ← whisker_exchange (β_ M V).hom (ε_ (ᘁN : C) N)]
        unfold monodromyRightAction; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V M).hom ▷ ((ᘁM : C) ⊗ (N ⊗ (ᘁN : C))) ⊗≫
          M ◁ ((β_ (ᘁM : C) V).inv ▷ (N ⊗ (ᘁN : C))) ⊗≫
            (M ⊗ (ᘁM : C)) ◁ monodromyRightAction V N ⊗≫
              (M ◁ (β_ (ᘁM : C) V).hom ≫ (α_ _ _ _).inv ≫ (β_ M V).hom ▷ (ᘁM : C) ≫
                (α_ _ _ _).hom ≫ V ◁ ε_ (ᘁM : C) M) ⊗≫ 𝟙 _ := by
        rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V M).hom ▷ ((ᘁM : C) ⊗ (N ⊗ (ᘁN : C))) ⊗≫
          M ◁ ((β_ (ᘁM : C) V).inv ▷ (N ⊗ (ᘁN : C))) ⊗≫
            ((M ⊗ (ᘁM : C)) ◁ monodromyRightAction V N ≫ ε_ (ᘁM : C) M ▷ V) ⊗≫ 𝟙 _ := by
        rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ V M).hom ▷ (ᘁM : C) ≫ ((α_ _ _ _).hom ≫ M ◁ (β_ (ᘁM : C) V).inv ≫
          (α_ _ _ _).inv ≫ ε_ (ᘁM : C) M ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv)) ▷ (N ⊗ (ᘁN : C)) ⊗≫
            monodromyRightAction V N := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [← braiding_whiskerRight_comp_evaluation]; unfold monodromyRightAction; monoidal

/-- The object `E ⊗ E∨`, for `E` the unit object, has a point that acts as the identity. -/
theorem exists_point_comp_monodromyAction : ∃ (E : C) (u : 𝟙_ C ⟶ E ⊗ (ᘁE : C)),
    (∀ Y : C, u ▷ Y ≫ monodromyAction E Y = (λ_ Y).hom) ∧
      ∀ V : C, V ◁ u ≫ monodromyRightAction V E = (ρ_ V).hom := by
  obtain ⟨E, ⟨e⟩⟩ : ∃ E : C, Nonempty (𝟙_ C ≅ E) := ⟨𝟙_ C, ⟨Iso.refl _⟩⟩
  let s : 𝟙_ C ⟶ (ᘁE : C) := η_ (ᘁE : C) E ≫ (ᘁE : C) ◁ e.inv ≫ (ρ_ _).hom
  have hs : s ≫ (λ_ _).inv ≫ e.hom ▷ (ᘁE : C) ≫ ε_ (ᘁE : C) E = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η_ (ᘁE : C) E ≫ (ᘁE : C) ◁ e.inv) ≫
            e.hom ▷ ((ᘁE : C) ⊗ 𝟙_ C)) ⊗≫ ε_ (ᘁE : C) E := by
          dsimp only [s]; monoidal
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ E ◁ η_ (ᘁE : C) E ⊗≫ ((E ⊗ (ᘁE : C)) ◁ e.inv ≫
            ε_ (ᘁE : C) E ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ (E ◁ η_ (ᘁE : C) E ≫ (α_ _ _ _).inv ≫ ε_ (ᘁE : C) E ▷ E) ⊗≫
            e.inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation]; monoidal
      _ = _ := by rw [e.hom_inv_id]; monoidal
  refine ⟨E, s ≫ (λ_ _).inv ≫ e.hom ▷ (ᘁE : C), fun Y => ?_, fun V => ?_⟩
  · calc _ = 𝟙 _ ⊗≫ (e.hom ▷ (𝟙_ C ⊗ Y) ≫ E ◁ (s ▷ Y ≫
            (β_ (ᘁE : C) Y).hom ≫ (β_ Y (ᘁE : C)).hom)) ⊗≫ ε_ (ᘁE : C) E ▷ Y ⊗≫ 𝟙 _ := by
          rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
          unfold monodromyAction; monoidal
      _ = 𝟙 _ ⊗≫ (e.hom ▷ (𝟙_ C ⊗ Y) ≫ E ◁ (s ▷ Y)) ⊗≫ ε_ (ᘁE : C) E ▷ Y ⊗≫ 𝟙 _ := by
          rw [whiskerRight_comp_doubleBraiding]; simp
      _ = 𝟙 _ ⊗≫ (s ≫ (λ_ _).inv ≫ e.hom ▷ (ᘁE : C) ≫ ε_ (ᘁE : C) E) ▷ Y ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [hs]; monoidal
  · calc _ = 𝟙 _ ⊗≫ V ◁ s ⊗≫ ((V ◁ e.hom) ≫ (β_ V E).hom ≫ (β_ E V).hom) ▷ (ᘁE : C) ⊗≫
            V ◁ ε_ (ᘁE : C) E ⊗≫ 𝟙 _ := by
          unfold monodromyRightAction; monoidal
      _ = 𝟙 _ ⊗≫ V ◁ s ⊗≫ (V ◁ e.hom) ▷ (ᘁE : C) ⊗≫ V ◁ ε_ (ᘁE : C) E ⊗≫ 𝟙 _ := by
          rw [whiskerLeft_comp_doubleBraiding]; simp
      _ = 𝟙 _ ⊗≫ V ◁ (s ≫ (λ_ _).inv ≫ e.hom ▷ (ᘁE : C) ≫ ε_ (ᘁE : C) E) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [hs]; monoidal

/-- The link of the two evaluations is the action on the first of the strands `Y`, `Y∨`, followed
by the evaluation of `Y`. -/
theorem coendPairingTangle_eq_monodromyAction (M Y : C) :
    coendPairingTangle M Y =
      (α_ (M ⊗ (ᘁM : C)) Y (ᘁY : C)).inv ≫ monodromyAction M Y ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y := by
  unfold coendPairingTangle monodromyAction
  rw [MonoidalCategory.tensorHom_def]
  monoidal

/-- The link of the two evaluations is the action from the right on the second of the strands `X`,
`X∨`, followed by the evaluation of `X`. -/
theorem coendPairingTangle_eq_monodromyRightAction (X M : C) :
    coendPairingTangle X M =
      (α_ X (ᘁX : C) (M ⊗ (ᘁM : C))).hom ≫ X ◁ monodromyRightAction (ᘁX : C) M ≫
        ε_ (ᘁX : C) X := by
  unfold coendPairingTangle monodromyRightAction
  rw [MonoidalCategory.tensorHom_def']
  monoidal

/-- The coproduct on the strands `Y`, `Y∨`, with its first factor paired with `M`, `M∨`, is the
action on the strand `Y`. -/
theorem coendComulLeg_comp_coendPairingTangle (M Y : C) :
    (M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫ (α_ _ _ _).inv ≫
        coendPairingTangle M Y ▷ (Y ⊗ (ᘁY : C)) ≫ (λ_ _).hom =
      (α_ (M ⊗ (ᘁM : C)) Y (ᘁY : C)).inv ≫ monodromyAction M Y ▷ (ᘁY : C) := by
  rw [coendPairingTangle_eq_monodromyAction]
  calc _ = 𝟙 _ ⊗≫ (((M ⊗ (ᘁM : C)) ⊗ Y) ◁ η_ (ᘁY : C) Y ≫
          monodromyAction M Y ▷ ((ᘁY : C) ⊗ Y)) ▷ (ᘁY : C) ⊗≫
            (ε_ (ᘁY : C) Y ▷ Y) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
        unfold coendComulLeg; monoidal
    _ = 𝟙 _ ⊗≫ monodromyAction M Y ▷ (ᘁY : C) ⊗≫
          (Y ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫ ε_ (ᘁY : C) Y ▷ Y) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- The coproduct on the strands `X`, `X∨`, with its second factor paired with `M`, `M∨`, is the
action on the strand `X∨`. -/
theorem coendComulLeg_whiskerRight_comp_coendPairingTangle (X M : C) :
    coendComulLeg X ▷ (M ⊗ (ᘁM : C)) ≫ (α_ _ _ _).hom ≫
        (X ⊗ (ᘁX : C)) ◁ coendPairingTangle X M ≫ (ρ_ _).hom =
      (α_ X (ᘁX : C) (M ⊗ (ᘁM : C))).hom ≫ X ◁ monodromyRightAction (ᘁX : C) M := by
  rw [coendPairingTangle_eq_monodromyRightAction]
  calc _ = 𝟙 _ ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ ((ᘁX : C) ⊗ (M ⊗ (ᘁM : C))) ≫
          ((ᘁX : C) ⊗ X) ◁ monodromyRightAction (ᘁX : C) M) ⊗≫
            X ◁ ((ᘁX : C) ◁ ε_ (ᘁX : C) X) ⊗≫ 𝟙 _ := by
        unfold coendComulLeg; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ monodromyRightAction (ᘁX : C) M ⊗≫
          X ◁ (η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫ (ᘁX : C) ◁ ε_ (ᘁX : C) X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- The product before the link is the action of the second factor before that of the first. -/
theorem braid_whiskerRight_comp_coendPairingTangle (L M Y : C) :
    dualCoendBraidLM L M ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle (L ⊗ M) Y =
      (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ ((α_ (M ⊗ (ᘁM : C)) Y (ᘁY : C)).inv ≫
        monodromyAction M Y ▷ (ᘁY : C)) ≫ coendPairingTangle L Y := by
  rw [coendPairingTangle_eq_monodromyAction, coendPairingTangle_eq_monodromyAction]
  calc _ = 𝟙 _ ⊗≫ (dualCoendBraidLM L M ▷ Y ≫ monodromyAction (L ⊗ M) Y) ▷ (ᘁY : C) ⊗≫
          ε_ (ᘁY : C) Y := by monoidal
    _ = _ := by rw [braid_whiskerRight_comp_monodromyAction]; monoidal

/-- A product in the second variable of the link is the action of the first factor before that of
the second. -/
theorem whiskerLeft_braid_comp_coendPairingTangle (X M N : C) :
    (X ⊗ (ᘁX : C)) ◁ dualCoendBraidLM M N ≫ coendPairingTangle X (M ⊗ N) =
      (α_ _ _ _).inv ≫ ((α_ X (ᘁX : C) (M ⊗ (ᘁM : C))).hom ≫
        X ◁ monodromyRightAction (ᘁX : C) M) ▷ (N ⊗ (ᘁN : C)) ≫ coendPairingTangle X N := by
  rw [coendPairingTangle_eq_monodromyRightAction, coendPairingTangle_eq_monodromyRightAction]
  calc _ = 𝟙 _ ⊗≫ X ◁ ((ᘁX : C) ◁ dualCoendBraidLM M N ≫
          monodromyRightAction (ᘁX : C) (M ⊗ N)) ⊗≫ ε_ (ᘁX : C) X := by monoidal
    _ = _ := by rw [whiskerLeft_braid_comp_monodromyRightAction]; monoidal

/-- The object `E ⊗ E∨`, for `E` the unit object, has a point whose link with `Y ⊗ Y∨` is the
evaluation of `Y`, in either order. -/
theorem exists_point_comp_coendPairingTangle (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] [LeftRigidCategory C] : ∃ (E : C) (u : 𝟙_ C ⟶ E ⊗ (ᘁE : C)), ∀ Y : C,
    u ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle E Y = (λ_ _).hom ≫ ε_ (ᘁY : C) Y ∧
      (Y ⊗ (ᘁY : C)) ◁ u ≫ coendPairingTangle Y E = (ρ_ _).hom ≫ ε_ (ᘁY : C) Y := by
  obtain ⟨E, u, h₁, h₂⟩ := exists_point_comp_monodromyAction (C := C)
  refine ⟨E, u, fun Y => ⟨?_, ?_⟩⟩
  · rw [coendPairingTangle_eq_monodromyAction, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, h₁]
    monoidal
  · rw [coendPairingTangle_eq_monodromyRightAction, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h₂]
    monoidal

end Monodromy

section Coend

open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} [HopfObj F] {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ D}

/-- On the components, the coproduct of the second variable with its first factor paired with the
first variable is the action by the double braiding. -/
theorem IsPairingOfCoend.tensorHom_comp_comul (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) (M Y : C) :
    (i M ⊗ₘ i Y) ≫ F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map ((α_ (M ⊗ (ᘁM : C)) Y (ᘁY : C)).inv ≫
        monodromyAction M Y ▷ (ᘁY : C)) ≫ i Y := by
  rw [← coendComulLeg_comp_coendPairingTangle]
  calc _ = ι.obj (M ⊗ (ᘁM : C)) ◁ (ι.map (coendComulLeg Y) ≫ Functor.OplaxMonoidal.δ ι _ _) ≫
        (α_ _ _ _).inv ≫ ((i M ⊗ₘ i Y) ≫ ω) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ (λ_ _).hom ≫ i Y := by
        have h₁ : (i M ⊗ₘ i Y) ≫ F ◁ Δ[F] =
            ι.obj (M ⊗ (ᘁM : C)) ◁ (ι.map (coendComulLeg Y) ≫ Functor.OplaxMonoidal.δ ι _ _) ≫
              (i M ⊗ₘ (i Y ⊗ₘ i Y)) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, hF.2.2, Category.comp_id,
            whiskerLeft_comp_tensorHom, Category.assoc]
        have h₂ : ((i M ⊗ₘ i Y) ⊗ₘ i Y) ≫ ω ▷ F ≫ (λ_ F).hom =
            ((i M ⊗ₘ i Y) ≫ ω) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ (λ_ _).hom ≫ i Y := by
          rw [← leftUnitor_naturality, ← tensorHom_def_assoc, ← tensorHom_id,
            tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rw [reassoc_of% h₁, associator_inv_naturality_assoc, h₂]
    _ = _ := by
        rw [hω.2]
        simp only [Functor.map_comp, Functor.Monoidal.map_associator_inv,
          Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
          MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- On the components, the coproduct of the first variable with its second factor paired with the
second variable is the action by the double braiding. -/
theorem IsPairingOfCoend.tensorHom_comp_comul_whiskerRight (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) (X M : C) :
    (i X ⊗ₘ i M) ≫ Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map ((α_ X (ᘁX : C) (M ⊗ (ᘁM : C))).hom ≫
        X ◁ monodromyRightAction (ᘁX : C) M) ≫ i X := by
  rw [← coendComulLeg_whiskerRight_comp_coendPairingTangle]
  calc _ = (ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _) ▷ ι.obj (M ⊗ (ᘁM : C)) ≫
        (α_ _ _ _).hom ≫ ι.obj (X ⊗ (ᘁX : C)) ◁ ((i X ⊗ₘ i M) ≫ ω) ≫ (ρ_ _).hom ≫ i X := by
        have h₁ : (i X ⊗ₘ i M) ≫ Δ[F] ▷ F =
            (ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _) ▷ ι.obj (M ⊗ (ᘁM : C)) ≫
              ((i X ⊗ₘ i X) ⊗ₘ i M) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, hF.2.2, Category.comp_id,
            whiskerRight_comp_tensorHom, Category.assoc]
        have h₂ : (i X ⊗ₘ (i X ⊗ₘ i M)) ≫ F ◁ ω ≫ (ρ_ F).hom =
            ι.obj (X ⊗ (ᘁX : C)) ◁ ((i X ⊗ₘ i M) ≫ ω) ≫ (ρ_ _).hom ≫ i X := by
          rw [← rightUnitor_naturality, ← tensorHom_def'_assoc, ← id_tensorHom,
            tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rw [reassoc_of% h₁, associator_naturality_assoc, h₂]
    _ = _ := by
        rw [hω.2]
        simp only [Functor.map_comp, Functor.Monoidal.map_associator,
          Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
          MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

omit [BraidedCategory C] [ι.Monoidal] [BraidedCategory D] [HopfObj F] in
/-- Where tensoring on either side is a left adjoint, the morphisms `(i_L ⊗ i_M) ⊗ i_Y` of a coend
are jointly epimorphic. -/
theorem IsDualCoend.tensorHom_tensorHom_jointly_epi (hF : IsDualCoend ι F i)
    [∀ Z : D, (tensorLeft Z).IsLeftAdjoint] [∀ Z : D, (tensorRight Z).IsLeftAdjoint] ⦃Z : D⦄
    (a b : (F ⊗ F) ⊗ F ⟶ Z)
    (h : ∀ L M Y : C, ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ a = ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ b) : a = b := by
  let adjR := Adjunction.ofIsLeftAdjoint (tensorRight F)
  refine (adjR.homEquiv _ _).injective (hF.tensorHom_jointly_epi _ _ fun L M => ?_)
  rw [← adjR.homEquiv_naturality_left, ← adjR.homEquiv_naturality_left]
  congr 1
  let adjL := Adjunction.ofIsLeftAdjoint
    (tensorLeft (ι.obj (L ⊗ (ᘁL : C)) ⊗ ι.obj (M ⊗ (ᘁM : C))))
  refine (adjL.homEquiv _ _).injective (hF.hom_ext fun Y => ?_)
  rw [← adjL.homEquiv_naturality_left, ← adjL.homEquiv_naturality_left]
  congr 1
  simpa [tensorHom_def'] using h L M Y

/-- **The pairing of the coend is a Hopf pairing**, in the first variable: pairing a product with
`z` is pairing its second factor with the first part of the coproduct of `z`, and its first factor
with the second part. -/
theorem IsPairingOfCoend.mul_whiskerRight_comp [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) :
    μ[F] ▷ F ≫ ω =
      (α_ F F F).hom ≫ F ◁ (F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω := by
  refine hω.1.tensorHom_tensorHom_jointly_epi _ _ fun L M Y => ?_
  have h₁ : ∀ {A : D} (u : A ⟶ F), u ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ (𝟙 F ⊗ₘ i Y) = (u ⊗ₘ i Y) :=
    fun u => by rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have h₂ : ∀ {A : D} (u : A ⟶ F), ι.obj (L ⊗ (ᘁL : C)) ◁ u ≫ (i L ⊗ₘ 𝟙 F) = (i L ⊗ₘ u) :=
    fun u => by rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have h₃ : ∀ {A B : D} (u : A ⟶ B) (g : B ⟶ F), (i L ⊗ₘ u) ≫ F ◁ g = (i L ⊗ₘ (u ≫ g)) :=
    fun u g => by rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  calc _ = ((i L ⊗ₘ i M) ≫ μ[F]) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ (𝟙 F ⊗ₘ i Y) ≫ ω := by
        rw [reassoc_of% h₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (α_ _ _ _).hom ≫ ι.obj (L ⊗ (ᘁL : C)) ◁ ((i M ⊗ₘ i Y) ≫
          F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ (i L ⊗ₘ 𝟙 F) ≫ ω := by
        rw [hF.1, hω.tensorHom_comp_comul hF]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% h₁, reassoc_of% h₂, hω.2, hω.2]
        rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
          ← ι.map_comp_assoc, braid_whiskerRight_comp_coendPairingTangle, ι.map_comp, ι.map_comp,
          Category.assoc, Category.assoc, Functor.LaxMonoidal.associativity_assoc]
    _ = _ := by
        rw [reassoc_of% h₂, associator_naturality_assoc, reassoc_of% h₃]

/-- **The pairing of the coend is a Hopf pairing**, in the second variable: pairing `x` with a
product is pairing the second part of the coproduct of `x` with the first factor, and the first part
with the second factor. -/
theorem IsPairingOfCoend.whiskerLeft_mul_comp [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) :
    F ◁ μ[F] ≫ ω =
      (α_ F F F).inv ≫ (Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom) ▷ F ≫ ω := by
  rw [← cancel_epi (α_ F F F).hom]
  refine hω.1.tensorHom_tensorHom_jointly_epi _ _ fun X M N => ?_
  rw [Iso.hom_inv_id_assoc, associator_naturality_assoc]
  have h₁ : ∀ {A : D} (u : A ⟶ F), ι.obj (X ⊗ (ᘁX : C)) ◁ u ≫ (i X ⊗ₘ 𝟙 F) = (i X ⊗ₘ u) :=
    fun u => by rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have h₂ : ∀ {A : D} (u : A ⟶ F), u ▷ ι.obj (N ⊗ (ᘁN : C)) ≫ (𝟙 F ⊗ₘ i N) = (u ⊗ₘ i N) :=
    fun u => by rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have h₃ : ∀ {A B : D} (u : A ⟶ B) (g : B ⟶ F), (u ⊗ₘ i N) ≫ g ▷ F = ((u ≫ g) ⊗ₘ i N) :=
    fun u g => by rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  calc _ = (α_ _ _ _).hom ≫ ι.obj (X ⊗ (ᘁX : C)) ◁ ((i M ⊗ₘ i N) ≫ μ[F]) ≫ (i X ⊗ₘ 𝟙 F) ≫ ω := by
        rw [reassoc_of% h₁, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((i X ⊗ₘ i M) ≫ Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom) ▷
          ι.obj (N ⊗ (ᘁN : C)) ≫ (𝟙 F ⊗ₘ i N) ≫ ω := by
        rw [hF.1, hω.tensorHom_comp_comul_whiskerRight hF]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% h₁, reassoc_of% h₂, hω.2, hω.2]
        rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← ι.map_comp_assoc,
          whiskerLeft_braid_comp_coendPairingTangle, ι.map_comp, Category.assoc,
          Functor.LaxMonoidal.associativity_inv_assoc, Iso.hom_inv_id_assoc, ι.map_comp,
          Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
    _ = _ := by
        rw [reassoc_of% h₂, reassoc_of% h₃]

/-- The coend has a point that is paired with everything by the counit. -/
theorem IsPairingOfCoend.exists_point (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) : ∃ p : 𝟙_ D ⟶ F,
      p ▷ F ≫ ω = (λ_ F).hom ≫ ε[F] ∧ F ◁ p ≫ ω = (ρ_ F).hom ≫ ε[F] := by
  obtain ⟨E, u, hu⟩ := exists_point_comp_coendPairingTangle C
  refine ⟨Functor.LaxMonoidal.ε ι ≫ ι.map u ≫ i E, ?_, ?_⟩
  · rw [← cancel_epi (λ_ F).inv, Iso.inv_hom_id_assoc]
    refine hω.1.hom_ext fun Y => ?_
    calc _ = (λ_ _).inv ≫ Functor.LaxMonoidal.ε ι ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫
          ι.map u ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ (i E ⊗ₘ i Y) ≫ ω := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            MonoidalCategory.tensorHom_def]
          simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
          rw [hω.2, Functor.LaxMonoidal.μ_natural_left_assoc, ← ι.map_comp_assoc, (hu Y).1, hF.2.1,
            ι.map_comp, Category.assoc, ← Functor.LaxMonoidal.left_unitality_assoc,
            Iso.inv_hom_id_assoc]
  · rw [← cancel_epi (ρ_ F).inv, Iso.inv_hom_id_assoc]
    refine hω.1.hom_ext fun Y => ?_
    calc _ = (ρ_ _).inv ≫ ι.obj (Y ⊗ (ᘁY : C)) ◁ Functor.LaxMonoidal.ε ι ≫
          ι.obj (Y ⊗ (ᘁY : C)) ◁ ι.map u ≫ (i Y ⊗ₘ i E) ≫ ω := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, tensorHom_def']
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by
          rw [hω.2, Functor.LaxMonoidal.μ_natural_right_assoc, ← ι.map_comp_assoc, (hu Y).2,
            hF.2.1, ι.map_comp, Category.assoc, ← Functor.LaxMonoidal.right_unitality_assoc,
            Iso.inv_hom_id_assoc]

/-- **The pairing of the coend is a Hopf pairing**: in the first variable, the unit is paired with
everything by the counit. -/
theorem IsPairingOfCoend.one_whiskerRight_comp [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) : η[F] ▷ F ≫ ω = (λ_ F).hom ≫ ε[F] := by
  obtain ⟨p, hp, -⟩ := hω.exists_point hF
  have h₁ : (η[F] ⊗ₘ p) ≫ μ[F] = (λ_ (𝟙_ D)).hom ≫ p := by
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
  have h₂ : p ▷ F ≫ F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom = (λ_ F).hom := by
    calc _ = 𝟙_ D ◁ Δ[F] ≫ (α_ (𝟙_ D) F F).inv ≫ (p ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom := by
          rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
            comp_whiskerRight_assoc]
      _ = (λ_ F).hom ≫ (Δ[F] ≫ ε[F] ▷ F) ≫ (λ_ F).hom := by rw [hp]; monoidal
      _ = _ := by rw [ComonObj.counit_comul, Iso.inv_hom_id, Category.comp_id]
  have h := congrArg ((η[F] ⊗ₘ p) ▷ F ≫ ·) (hω.mul_whiskerRight_comp hF)
  generalize F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom = Φ at h h₂
  rw [← cancel_epi ((λ_ (𝟙_ D)).hom ▷ F)]
  calc _ = (α_ _ _ _).hom ≫ 𝟙_ D ◁ (p ▷ F ≫ Φ) ≫ η[F] ▷ F ≫ ω := by rw [h₂]; monoidal
    _ = (η[F] ⊗ₘ p) ▷ F ≫ (α_ F F F).hom ≫ F ◁ Φ ≫ ω := by
        rw [tensorHom_def', comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
        rw [← h, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc, hp]

/-- **The pairing of the coend is a Hopf pairing**: in the second variable, the unit is paired with
everything by the counit. -/
theorem IsPairingOfCoend.whiskerLeft_one_comp [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] (hω : IsPairingOfCoend ι F i ω)
    (hF : IsCoendHopfAlgebra ι F i) : F ◁ η[F] ≫ ω = (ρ_ F).hom ≫ ε[F] := by
  obtain ⟨p, -, hp⟩ := hω.exists_point hF
  have h₁ : (p ⊗ₘ η[F]) ≫ μ[F] = (ρ_ (𝟙_ D)).hom ≫ p := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]
  have h₂ : F ◁ p ≫ Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom = (ρ_ F).hom := by
    calc _ = Δ[F] ▷ 𝟙_ D ≫ (α_ F F (𝟙_ D)).hom ≫ F ◁ (F ◁ p ≫ ω) ≫ (ρ_ F).hom := by
          rw [whisker_exchange_assoc, associator_naturality_right_assoc,
            MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (ρ_ F).hom ≫ (Δ[F] ≫ F ◁ ε[F]) ≫ (ρ_ F).hom := by rw [hp]; monoidal
      _ = _ := by rw [ComonObj.comul_counit, Iso.inv_hom_id, Category.comp_id]
  have h := congrArg (F ◁ (p ⊗ₘ η[F]) ≫ ·) (hω.whiskerLeft_mul_comp hF)
  generalize Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom = Φ at h h₂
  rw [← cancel_epi (F ◁ (ρ_ (𝟙_ D)).hom)]
  calc _ = (α_ _ _ _).inv ≫ (F ◁ p ≫ Φ) ▷ 𝟙_ D ≫ F ◁ η[F] ≫ ω := by rw [h₂]; monoidal
    _ = F ◁ (p ⊗ₘ η[F]) ≫ (α_ F F F).inv ≫ Φ ▷ F ≫ ω := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    _ = _ := by
        rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, h₁,
          MonoidalCategory.whiskerLeft_comp_assoc, hp]

end Coend

end TensorCat
