import Canon.Lemmas.TensorCat.CoendPairingMul
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lyubashenko.Proofs.MappingClass.Insertion

/-!
# The Hopf algebra structure of a quotient of the coend

A quotient of the coend of `X ⊗ X∨` to which the product, the counit, the coproduct and the antipode
descend is a Hopf monoid with these.

## Main results

* `TensorCat.IsLegFamily.comul_coassoc`, `TensorCat.IsLegFamily.mul_assoc`,
  `TensorCat.IsLegFamily.mul_comul`: the laws of the coproduct and the product.
* `TensorCat.IsLegFamily.exists_hopfObj`: the Hopf monoid.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory Lyubashenko Lyubashenko.MappingClass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]

/-- The evaluation of a product of legs is the product of the evaluations. -/
theorem dualCoendBraidLM_comp_evaluation (X Y : C) :
    dualCoendBraidLM X Y ≫ ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) =
      (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom := by
  calc _ = 𝟙 _ ⊗≫ X ◁ (β_ (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ⊗≫
        ((X ⊗ Y) ◁ (leftDualTensorIso X Y).inv ≫ ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y)) := by
        rw [dualCoendBraidLM]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫
        ε_ (ᘁX : C) X := by
        rw [leftDualTensorIso_inv_comp_evaluation]; monoidal
    _ = _ := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right,
          MonoidalCategory.tensorHom_def']
        monoidal

omit [BraidedCategory C] [RigidCategory C] in
/-- The coevaluation of the unit object followed by its evaluation. -/
theorem coevaluation_evaluation_unit [HasLeftDual (𝟙_ C)] :
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = 𝟙 _ := by
  have h := ExactPairing.coevaluation_evaluation (ᘁ(𝟙_ C) : C) (𝟙_ C)
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
        ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

namespace IsLegFamily

variable {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F} (hi : IsLegFamily i)
  (hm : IsLegMul i m)

omit [BraidedCategory C] in
include hi in
/-- The coproduct of the coend is coassociative. -/
theorem comul_coassoc {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) :
    Δ ≫ Δ ▷ F ≫ (α_ F F F).hom = Δ ≫ F ◁ Δ := by
  refine hi.hom_ext fun X => ?_
  rw [reassoc_of% hΔ X, reassoc_of% hΔ X, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.comp_id, hΔ]
  calc coendComulLeg X ≫ ((coendComulLeg X ≫ (i X ⊗ₘ i X)) ⊗ₘ i X) ≫ (α_ F F F).hom
      = coendComulLeg X ≫ coendComulLeg X ▷ (X ⊗ (ᘁX : C)) ≫
          (α_ _ _ _).hom ≫ (i X ⊗ₘ i X ⊗ₘ i X) := by
        rw [← associator_naturality, whiskerRight_comp_tensorHom_assoc]
    _ = coendComulLeg X ≫ (X ⊗ (ᘁX : C)) ◁ coendComulLeg X ≫ (i X ⊗ₘ i X ⊗ₘ i X) := by
        simp only [coendComulLeg]
        calc _ = 𝟙 _ ⊗≫ X ◁ ((η_ (ᘁX : C) X ▷ 𝟙_ C ≫ ((ᘁX : C) ⊗ X) ◁ η_ (ᘁX : C) X)) ▷
              (ᘁX : C) ⊗≫ (i X ⊗ₘ i X ⊗ₘ i X) := by
              rw [← whisker_exchange]; monoidal
          _ = _ := by monoidal
    _ = _ := by rw [whiskerLeft_comp_tensorHom]

omit [BraidedCategory C] in
include hi in
/-- The counit of the coend, on the left. -/
theorem comul_counit_left {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) : Δ ≫ ε ▷ F ≫ (λ_ F).hom = 𝟙 F := by
  refine hi.hom_ext fun X => ?_
  have h := coendComulLeg_evaluate_left (X := X) (𝟙 X)
  simp only [id_whiskerRight, Category.id_comp] at h
  rw [reassoc_of% hΔ X, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, he, Category.comp_id,
    MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, reassoc_of% h]

omit [BraidedCategory C] in
include hi in
/-- The counit of the coend, on the right. -/
theorem comul_counit_right {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) : Δ ≫ F ◁ ε ≫ (ρ_ F).hom = 𝟙 F := by
  refine hi.hom_ext fun X => ?_
  have h := coendComulLeg_evaluate_right (X := X) (𝟙 X)
  simp only [id_whiskerRight, Category.id_comp, leftAdjointMate_id,
    MonoidalCategory.whiskerLeft_id] at h
  rw [reassoc_of% hΔ X, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, he, Category.comp_id,
    MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality, reassoc_of% h]

include hi hm

/-- The product of the coend is associative. -/
theorem mul_assoc : m ▷ F ≫ m = (α_ F F F).hom ≫ F ◁ m ≫ m := by
  refine hi.triple_hom_ext fun L M N => ?_
  have hK : ∀ X : C, F ◁ i X ≫ m =
      (α_ F X (ᘁX : C)).inv ≫ (β_ F X).hom ▷ (ᘁX : C) ≫ insertMap i m X := fun X => by
    simp [insertMap]
  have key : (F ◁ i M) ▷ (N ⊗ (ᘁN : C)) ≫ m ▷ (N ⊗ (ᘁN : C)) ≫ F ◁ i N ≫ m =
      (α_ _ _ _).hom ≫ F ◁ ((i M ⊗ₘ i N) ≫ m) ≫ m := by
    have hL : (α_ _ _ _).hom ≫ F ◁ ((i M ⊗ₘ i N) ≫ m) ≫ m =
        𝟙 _ ⊗≫ F ◁ ((β_ (M ⊗ (ᘁM : C)) N).hom ▷ (ᘁN : C)) ⊗≫
          (β_ F (N ⊗ M)).hom ▷ ((ᘁM : C) ⊗ (ᘁN : C)) ⊗≫
          (N ◁ insertMap i m M) ▷ (ᘁN : C) ≫ insertMap i m N := by
      rw [hm.right, MonoidalCategory.whiskerLeft_comp_assoc, hK, dualCoendBraidML]
      calc _ = 𝟙 _ ⊗≫ F ◁ ((β_ (M ⊗ (ᘁM : C)) N).hom ▷ (ᘁN : C)) ⊗≫
            ((F ⊗ (N ⊗ M)) ◁ (leftDualTensorIso N M).inv ≫
              (β_ F (N ⊗ M)).hom ▷ (ᘁ(N ⊗ M) : C)) ≫
            insertMap i m (N ⊗ M) := by simp only [monoidalComp]; monoidal
        _ = 𝟙 _ ⊗≫ F ◁ ((β_ (M ⊗ (ᘁM : C)) N).hom ▷ (ᘁN : C)) ⊗≫
            (β_ F (N ⊗ M)).hom ▷ ((ᘁM : C) ⊗ (ᘁN : C)) ⊗≫
            (N ⊗ (M ⊗ F)) ◁ (leftDualTensorIso N M).inv ≫
              ((α_ N M F).inv ▷ (ᘁ(N ⊗ M) : C) ≫ insertMap i m (N ⊗ M)) := by
            rw [whisker_exchange]
            simp only [monoidalComp]
            monoidal
        _ = _ := by
            rw [insertMap_tensor hi hm]
            simp only [monoidalComp, whiskerLeft_inv_hom_assoc]
            monoidal
    rw [hL, hK, ← comp_whiskerRight_assoc, hK]
    calc _ = 𝟙 _ ⊗≫ (((α_ F M (ᘁM : C)).inv ≫ (β_ F M).hom ▷ (ᘁM : C) ≫ insertMap i m M) ▷ N ≫
          (β_ F N).hom) ▷ (ᘁN : C) ≫ insertMap i m N := by monoidal
      _ = 𝟙 _ ⊗≫ (β_ (F ⊗ (M ⊗ (ᘁM : C))) N).hom ▷ (ᘁN : C) ⊗≫
          (N ◁ ((β_ F M).hom ▷ (ᘁM : C))) ▷ (ᘁN : C) ⊗≫
          (N ◁ insertMap i m M) ▷ (ᘁN : C) ≫ insertMap i m N := by
          rw [braiding_naturality_left]; monoidal
      _ = _ := by
          rw [braiding_tensor_left_hom F (M ⊗ (ᘁM : C)) N, braiding_tensor_right_hom F N M]
          calc _ = 𝟙 _ ⊗≫ F ◁ ((β_ (M ⊗ (ᘁM : C)) N).hom ▷ (ᘁN : C)) ⊗≫
                ((β_ F N).hom ▷ M) ▷ ((ᘁM : C) ⊗ (ᘁN : C)) ⊗≫
                (N ◁ (β_ F M).hom) ▷ ((ᘁM : C) ⊗ (ᘁN : C)) ⊗≫
                (N ◁ insertMap i m M) ▷ (ᘁN : C) ≫ insertMap i m N := by monoidal
            _ = _ := by monoidal
  calc ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ m ▷ F ≫ m
      = (i L ▷ (M ⊗ (ᘁM : C))) ▷ (N ⊗ (ᘁN : C)) ≫ (F ◁ i M) ▷ (N ⊗ (ᘁN : C)) ≫
          m ▷ (N ⊗ (ᘁN : C)) ≫ F ◁ i N ≫ m := by
        rw [← whisker_exchange_assoc m (i N), MonoidalCategory.tensorHom_def (i L ⊗ₘ i M),
          MonoidalCategory.tensorHom_def (i L), comp_whiskerRight]
        simp only [Category.assoc]
    _ = ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ (α_ F F F).hom ≫ F ◁ m ≫ m := by
        rw [key, associator_naturality_assoc, MonoidalCategory.tensorHom_def (i L),
          MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_left_assoc]
        simp only [Category.assoc]

/-- The unit of the coend, on the right. -/
theorem mul_coendUnit : F ◁ coendUnit (𝟭 C) i ≫ m = (ρ_ F).hom := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  rw [← cancel_epi (ρ_ F).inv, Iso.inv_hom_id]
  change MappingClass.insert m (coendUnit (𝟭 C) i) = 𝟙 F
  refine hi.hom_ext fun X => ?_
  rw [leg_insert hi hm, Category.comp_id]
  obtain ⟨d, hd⟩ : ∃ d : 𝟙_ C ⟶ (ᘁ(𝟙_ C) : C),
      d = η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom := ⟨_, rfl⟩
  have hu : coendUnit (𝟭 C) i = d ≫ (λ_ _).inv ≫ i (𝟙_ C) := by
    simp [coendUnit, hd]
  have hd' : d = (leftDualUnitIso C).inv := by
    apply hom_ext_whiskerLeft_comp_evaluation
    refine Eq.trans ?_ areMates_leftDualUnitIso_inv.symm
    rw [hd, id_whiskerRight, Category.id_comp]
    calc _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation]
          change _ = (ρ_ (𝟙_ C)).hom
          monoidal
  have hr : (λ_ (ᘁX : C)).inv ≫ d ▷ (ᘁX : C) ≫ (leftDualTensorIso X (𝟙_ C)).inv =
      (ᘁ(ρ_ X).hom) := by
    rw [leftDualTensorIso_hom_right_unitality, hd']
    simp
  calc ((ρ_ X).inv ≫ X ◁ coendUnit (𝟭 C) i) ▷ (ᘁX : C) ≫ insertMap i m X
      = ((ρ_ X).inv ≫ X ◁ (d ≫ (λ_ _).inv)) ▷ (ᘁX : C) ≫ (X ◁ i (𝟙_ C)) ▷ (ᘁX : C) ≫
          insertMap i m X := by
        rw [hu]; simp
    _ = (ρ_ X).inv ▷ (ᘁX : C) ≫ (X ⊗ 𝟙_ C) ◁ ((λ_ (ᘁX : C)).inv ≫ d ▷ (ᘁX : C) ≫
          (leftDualTensorIso X (𝟙_ C)).inv) ≫ i (X ⊗ 𝟙_ C) := by
        rw [leg_insertMap hm, nest]
        simp only [monoidalComp]
        monoidal
    _ = i X := by
        rw [hr, ← hi.dinatural, inv_hom_whiskerRight_assoc]

/-- The unit of the coend, on the left. -/
theorem coendUnit_mul : coendUnit (𝟭 C) i ▷ F ≫ m = (λ_ F).hom := by
  rw [← cancel_epi (λ_ F).inv, Iso.inv_hom_id, ← insert_eq_left hi hm, MappingClass.insert,
    mul_coendUnit hi hm, Iso.inv_hom_id]

/-- The coproduct of the coend is multiplicative. -/
theorem mul_comul {Δ : F ⟶ F ⊗ F} (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) :
    m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ F F F F ≫ (m ⊗ₘ m) := by
  refine hi.pair_hom_ext fun X Y => ?_
  have hη : η_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) = (η_ (ᘁY : C) Y ⊗≫ ((ᘁY : C) ◁ η_ (ᘁX : C) X) ▷ Y ⊗≫
      𝟙 (((ᘁY : C) ⊗ (ᘁX : C)) ⊗ (X ⊗ Y))) ≫
        (leftDualTensorIso X Y).inv ▷ (X ⊗ Y) := by
    have := @coevaluation_comp_leftAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y) _
      ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (𝟙 _)
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at this
    refine this.symm.trans ?_
    rw [ExactPairing.tensor_coevaluation]
    rfl
  have h1 : dualCoendBraidLM X Y ≫ coendComulLeg (X ⊗ Y) =
      (coendComulLeg X ⊗ₘ coendComulLeg Y) ≫ tensorμ _ _ _ _ ≫
        (dualCoendBraidLM X Y ⊗ₘ dualCoendBraidLM X Y) := by
    set A : C := (ᘁX : C)
    set P : C := Y ⊗ (ᘁY : C)
    set j := (leftDualTensorIso X Y).inv
    obtain ⟨J, hJ⟩ : ∃ J : ((X ⊗ Y) ⊗ ((ᘁY : C) ⊗ A)) ⊗ ((X ⊗ Y) ⊗ ((ᘁY : C) ⊗ A)) ⟶
        ((X ⊗ Y) ⊗ (ᘁ(X ⊗ Y) : C)) ⊗ ((X ⊗ Y) ⊗ (ᘁ(X ⊗ Y) : C)),
        J = (X ⊗ Y) ◁ j ⊗ₘ (X ⊗ Y) ◁ j := ⟨_, rfl⟩
    calc dualCoendBraidLM X Y ≫ coendComulLeg (X ⊗ Y)
        = 𝟙 _ ⊗≫ X ◁ (β_ A P).hom ⊗≫ (X ⊗ Y) ◁ ((𝟙_ C) ◁ j ≫
            η_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) ▷ (ᘁ(X ⊗ Y) : C)) ⊗≫ 𝟙 _ := by
          simp only [dualCoendBraidLM, coendComulLeg, j, P, A]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ A P).hom ⊗≫ (X ⊗ Y) ◁ (η_ (ᘁY : C) Y ▷ ((ᘁY : C) ⊗ A)) ⊗≫
            (X ⊗ P) ◁ (η_ A X ▷ ((Y ⊗ (ᘁY : C)) ⊗ A)) ⊗≫
            J := by
          rw [whisker_exchange, hη]
          simp only [hJ, MonoidalCategory.tensorHom_def, j, P, A]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ A P).hom ≫ coendComulLeg Y ▷ A) ⊗≫
            (X ⊗ P) ◁ (η_ A X ▷ (P ⊗ A)) ⊗≫ J := by
          simp only [coendComulLeg, P, A]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (A ◁ coendComulLeg Y) ⊗≫ X ◁ ((β_ A P).hom ▷ P) ⊗≫
            (X ⊗ P) ◁ ((𝟙_ C) ◁ (β_ A P).hom ≫ η_ A X ▷ (P ⊗ A)) ⊗≫
            J := by
          rw [← braiding_naturality_right A (coendComulLeg Y), braiding_tensor_right_hom A P P]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (A ◁ coendComulLeg Y) ⊗≫ X ◁ ((β_ A P).hom ▷ P) ⊗≫
            X ◁ (((β_ (𝟙_ C) P).hom ≫ P ◁ η_ A X) ▷ (A ⊗ P)) ⊗≫
            (X ⊗ P ⊗ A ⊗ X) ◁ (β_ A P).hom ⊗≫
            J := by
          rw [whisker_exchange, braiding_tensorUnit_left]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (A ◁ coendComulLeg Y) ⊗≫
            X ◁ ((𝟙_ C) ◁ (β_ A P).hom ≫ η_ A X ▷ (P ⊗ A)) ▷ P ⊗≫
            X ◁ (β_ (A ⊗ X) P).hom ▷ (A ⊗ P) ⊗≫
            (X ⊗ P ⊗ A ⊗ X) ◁ (β_ A P).hom ⊗≫
            J := by
          rw [← braiding_naturality_left (η_ A X) P]; monoidal
      _ = 𝟙 _ ⊗≫ (((X ⊗ 𝟙_ C) ⊗ A) ◁ coendComulLeg Y ≫ (X ◁ η_ A X) ▷ A ▷ (P ⊗ P)) ⊗≫
            (X ⊗ A) ◁ (β_ (X ⊗ A) P).hom ▷ P ⊗≫
            X ◁ (β_ A P).hom ▷ ((X ⊗ A) ⊗ P) ⊗≫
            (X ⊗ P ⊗ A ⊗ X) ◁ (β_ A P).hom ⊗≫
            J := by
          rw [whisker_exchange, braiding_tensor_left_hom A X P, braiding_tensor_left_hom X A P]
          monoidal
      _ = _ := by
          have hb : dualCoendBraidLM X Y = (𝟙 _ ⊗≫ X ◁ (β_ A P).hom ⊗≫
              𝟙 ((X ⊗ Y) ⊗ ((ᘁY : C) ⊗ A))) ≫ (X ⊗ Y) ◁ j := by
            simp only [dualCoendBraidLM, j, P, A]; monoidal
          rw [hb, ← tensorHom_comp_tensorHom, ← hJ, tensorHom_def' (coendComulLeg X)]
          simp only [tensorμ, coendComulLeg, MonoidalCategory.tensorHom_def, P, A]
          monoidal
  calc (i X ⊗ₘ i Y) ≫ m ≫ Δ
      = (dualCoendBraidLM X Y ≫ coendComulLeg (X ⊗ Y)) ≫ (i (X ⊗ Y) ⊗ₘ i (X ⊗ Y)) := by
        rw [reassoc_of% hm.left X Y, hΔ, Category.assoc]
    _ = (coendComulLeg X ⊗ₘ coendComulLeg Y) ≫ tensorμ _ _ _ _ ≫
          (((i X ⊗ₘ i Y) ≫ m) ⊗ₘ ((i X ⊗ₘ i Y) ≫ m)) := by
        rw [h1, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, ← hm.left]
    _ = _ := by
        rw [tensorHom_comp_tensorHom_assoc, hΔ, hΔ, ← tensorHom_comp_tensorHom_assoc,
          ← tensorHom_comp_tensorHom, tensorμ_natural_assoc]

/-- The counit is multiplicative. -/
theorem mul_comp_counit {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) :
    m ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom :=
  hi.pair_hom_ext fun X Y => by
    rw [reassoc_of% hm.left X Y, he, tensorHom_comp_tensorHom_assoc, he, he,
      dualCoendBraidLM_comp_evaluation]

/-- **A quotient of the coend is a Hopf monoid**, with its product, counit, coproduct and
antipode. -/
theorem exists_hopfObj {ε : F ⟶ 𝟙_ C} (hε : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {γ : F ⟶ F}
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C)) :
    ∃ _ : HopfObj F, MonObj.mul = m ∧ ComonObj.counit = ε ∧ ComonObj.comul = Δ ∧
      HopfObj.antipode = γ := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  have ha := dualCoendAntipodeTangle_laws (ι := 𝟭 C) (i := i) (m := m) (γ := γ)
    (fun A B f => hi.dinatural f) (by simpa using hγ) (by simpa using hm.left)
    (by simpa using hm.right)
  have hu : coendUnit (𝟭 C) i = (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫
      i (𝟙_ C) := by simp [coendUnit]
  refine ⟨{ one := coendUnit (𝟭 C) i
            mul := m
            one_mul := coendUnit_mul hi hm
            mul_one := mul_coendUnit hi hm
            mul_assoc := mul_assoc hi hm
            counit := ε
            comul := Δ
            counit_comul := ?_
            comul_counit := ?_
            comul_assoc := (comul_coassoc hi hΔ).symm
            mul_comul := mul_comul hi hm hΔ
            one_comul := ?_
            mul_counit := ?_
            one_counit := ?_
            antipode := γ
            antipode_left := ?_
            antipode_right := ?_ }, rfl, rfl, rfl, rfl⟩
  · rw [← cancel_mono (λ_ F).hom, Category.assoc, Iso.inv_hom_id, comul_counit_left hi hΔ hε]
  · rw [← cancel_mono (ρ_ F).hom, Category.assoc, Iso.inv_hom_id, comul_counit_right hi hΔ hε]
  · change _ = (λ_ _).inv ≫ (coendUnit (𝟭 C) i ⊗ₘ coendUnit (𝟭 C) i)
    have h : (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫ coendComulLeg (𝟙_ C) =
        (λ_ _).inv ≫ (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv ⊗ₘ
          η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) := by
      rw [MonoidalCategory.tensorHom_def', coendComulLeg]
      monoidal
    rw [hu, Category.assoc, hΔ, ← Category.assoc _ (coendComulLeg _), h, Category.assoc,
      tensorHom_comp_tensorHom]
  · exact mul_comp_counit hi hm hε
  · rw [hu, Category.assoc, hε, Category.assoc, Category.assoc]
    exact coevaluation_evaluation_unit
  · refine hi.hom_ext fun X => ?_
    have h := (ha X).1
    simp only [Functor.id_map, Functor.OplaxMonoidal.id_δ, Functor.OplaxMonoidal.id_η,
      Category.id_comp] at h
    change i X ≫ Δ ≫ γ ▷ F ≫ m = i X ≫ ε ≫ coendUnit (𝟭 C) i
    rw [reassoc_of% hΔ X, reassoc_of% hε X, ← h, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
  · refine hi.hom_ext fun X => ?_
    have h := (ha X).2
    simp only [Functor.id_map, Functor.OplaxMonoidal.id_δ, Functor.OplaxMonoidal.id_η,
      Category.id_comp] at h
    change i X ≫ Δ ≫ F ◁ γ ≫ m = i X ≫ ε ≫ coendUnit (𝟭 C) i
    rw [reassoc_of% hΔ X, reassoc_of% hε X, ← h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]

end IsLegFamily

end TensorCat
