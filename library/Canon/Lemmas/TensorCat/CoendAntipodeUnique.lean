import Canon.Lemmas.TensorCat.CoendPairingMul
import Canon.Lemmas.TensorCat.DualCoendStructure

/-!
# The coend of `X ⊗ X∨` has one antipode

The multiplication of the coend `F` of `X ⊗ X∨` in a braided rigid category is associative, with the
unit `i_𝟙`. So the axiom of the antipode has one solution, the morphism given by the tangle.

* `TensorCat.IsDualCoendMul.mul_assoc`, `TensorCat.IsDualCoendMul.coendUnit_mul`,
  `TensorCat.IsDualCoendMul.mul_coendUnit`: the coend is a monoid.
* `TensorCat.IsCoendAntipode.unique`: uniqueness.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Legs

variable [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- Three legs multiplied from the left are three legs multiplied from the right. -/
theorem dualCoendBraidLM_associativity
    (hi : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A) (L M N : C) :
    dualCoendBraidLM L M ▷ (N ⊗ (ᘁN : C)) ≫ dualCoendBraidLM (L ⊗ M) N ≫ i ((L ⊗ M) ⊗ N) =
      (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ dualCoendBraidLM M N ≫ dualCoendBraidLM L (M ⊗ N) ≫
        i (L ⊗ (M ⊗ N)) := by
  -- the comparison of the duals of the two triple products
  have hk : ((leftDualTensorIso M N).inv ▷ (ᘁL : C) ≫ (leftDualTensorIso L (M ⊗ N)).inv) ≫
      (ᘁ(α_ L M N).hom) = (α_ (ᘁN : C) (ᘁM) (ᘁL)).hom ≫ (ᘁN : C) ◁ (leftDualTensorIso L M).inv ≫
        (leftDualTensorIso (L ⊗ M) N).inv := by
    have h := leftDualTensorIso_hom_associativity L M N
    rw [← cancel_mono (leftDualTensorIso (L ⊗ M) N).hom,
      ← cancel_mono ((ᘁN : C) ◁ (leftDualTensorIso L M).hom)]
    simp only [Category.assoc]
    rw [h]
    simp
  have hnat : (ᘁL : C) ◁ dualCoendBraidLM M N ≫ (β_ (ᘁL : C) ((M ⊗ N) ⊗ (ᘁ(M ⊗ N) : C))).hom =
      (β_ (ᘁL : C) ((M ⊗ (ᘁM : C)) ⊗ (N ⊗ (ᘁN : C)))).hom ≫ dualCoendBraidLM M N ▷ (ᘁL : C) :=
    braiding_naturality_right _ _
  have hnat' : (leftDualTensorIso L M).inv ▷ (N ⊗ (ᘁN : C)) ≫
      (β_ (ᘁ(L ⊗ M) : C) (N ⊗ (ᘁN : C))).hom =
      (β_ ((ᘁM : C) ⊗ (ᘁL : C)) (N ⊗ (ᘁN : C))).hom ≫
        (N ⊗ (ᘁN : C)) ◁ (leftDualTensorIso L M).inv :=
    braiding_naturality_left _ _
  have hR : (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ dualCoendBraidLM M N ≫ dualCoendBraidLM L (M ⊗ N) =
      𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
        (L ⊗ M ⊗ (ᘁM : C)) ◁ (β_ (ᘁL : C) (N ⊗ (ᘁN : C))).hom ⊗≫
        (L ⊗ M) ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ▷ (ᘁL : C) ⊗≫
        (L ⊗ (M ⊗ N)) ◁ ((leftDualTensorIso M N).inv ▷ (ᘁL : C) ≫
          (leftDualTensorIso L (M ⊗ N)).inv) := by
    calc _ = 𝟙 _ ⊗≫ L ◁ ((ᘁL : C) ◁ dualCoendBraidLM M N ≫
            (β_ (ᘁL : C) ((M ⊗ N) ⊗ (ᘁ(M ⊗ N) : C))).hom) ⊗≫
          (L ⊗ (M ⊗ N)) ◁ (leftDualTensorIso L (M ⊗ N)).inv := by
          generalize dualCoendBraidLM M N = b
          rw [dualCoendBraidLM]
          monoidal
      _ = _ := by
          rw [hnat, braiding_tensor_right_hom, dualCoendBraidLM]
          monoidal
  have hL : dualCoendBraidLM L M ▷ (N ⊗ (ᘁN : C)) ≫ dualCoendBraidLM (L ⊗ M) N =
      𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
        (L ⊗ M ⊗ (ᘁM : C)) ◁ (β_ (ᘁL : C) (N ⊗ (ᘁN : C))).hom ⊗≫
        (L ⊗ M) ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ▷ (ᘁL : C) ⊗≫
        ((L ⊗ M) ⊗ N) ◁ ((α_ (ᘁN : C) (ᘁM) (ᘁL)).hom ≫ (ᘁN : C) ◁ (leftDualTensorIso L M).inv ≫
          (leftDualTensorIso (L ⊗ M) N).inv) := by
    calc _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
          (L ⊗ M) ◁ ((leftDualTensorIso L M).inv ▷ (N ⊗ (ᘁN : C)) ≫
            (β_ (ᘁ(L ⊗ M) : C) (N ⊗ (ᘁN : C))).hom) ⊗≫
          ((L ⊗ M) ⊗ N) ◁ (leftDualTensorIso (L ⊗ M) N).inv := by
          simp only [dualCoendBraidLM]; monoidal
      _ = _ := by
          rw [hnat', braiding_tensor_left_hom]
          monoidal
  have hα := hi (α_ L M N).hom
  have hR' := congrArg (· ≫ i (L ⊗ (M ⊗ N))) hR
  simp only [Category.assoc] at hR'
  rw [← Category.assoc, hL, hR', ← hk]
  generalize (leftDualTensorIso M N).inv ▷ (ᘁL : C) ≫ (leftDualTensorIso L (M ⊗ N)).inv = k
  calc _ = (𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
        (L ⊗ M ⊗ (ᘁM : C)) ◁ (β_ (ᘁL : C) (N ⊗ (ᘁN : C))).hom ⊗≫
        (L ⊗ M) ◁ (β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ▷ (ᘁL : C) ⊗≫
        ((L ⊗ M) ⊗ N) ◁ k) ≫
          (((L ⊗ M) ⊗ N) ◁ leftAdjointMate (α_ L M N).hom ≫ i ((L ⊗ M) ⊗ N)) := by
        monoidal
    _ = _ := by
        rw [← hα]
        monoidal

omit [BraidedCategory C] in
/-- The coevaluation of the unit object is the isomorphism `𝟙 ≅ 𝟙∨`. -/
theorem coevaluation_unit :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom = (leftDualUnitIso C).inv := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  apply hom_ext_whiskerLeft_comp_evaluation
  refine Eq.trans ?_ areMates_leftDualUnitIso_inv.symm
  rw [id_whiskerRight, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
        ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]
        change _ = (ρ_ (𝟙_ C)).hom
        monoidal

/-- The leg at `X` times the unit of the coend. -/
theorem whiskerLeft_unit_dualCoendBraidLM
    (hi : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A) (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    (X ⊗ (ᘁX : C)) ◁ ((leftDualUnitIso C).inv ≫ (λ_ _).inv) ≫
      dualCoendBraidLM X (𝟙_ C) ≫ i (X ⊗ 𝟙_ C) = (ρ_ _).hom ≫ i X := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  have hr : (λ_ (ᘁX : C)).inv ≫ (leftDualUnitIso C).inv ▷ (ᘁX : C) ≫
      (leftDualTensorIso X (𝟙_ C)).inv = (ᘁ(ρ_ X).hom) := by
    rw [leftDualTensorIso_hom_right_unitality]; simp
  generalize (leftDualUnitIso C).inv = d at hr ⊢
  calc _ = 𝟙 _ ⊗≫ X ◁ ((ᘁX : C) ◁ (d ≫ (λ_ _).inv) ≫
        (β_ (ᘁX : C) (𝟙_ C ⊗ (ᘁ(𝟙_ C) : C))).hom) ⊗≫
        (X ⊗ 𝟙_ C) ◁ (leftDualTensorIso X (𝟙_ C)).inv ≫ i (X ⊗ 𝟙_ C) := by
        rw [dualCoendBraidLM]; monoidal
    _ = (ρ_ _).hom ≫ (ρ_ X).inv ▷ (ᘁX : C) ≫ (X ⊗ 𝟙_ C) ◁ ((λ_ (ᘁX : C)).inv ≫ d ▷ (ᘁX : C) ≫
          (leftDualTensorIso X (𝟙_ C)).inv) ≫ i (X ⊗ 𝟙_ C) := by
        rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = _ := by rw [hr, ← hi, inv_hom_whiskerRight_assoc]

/-- The unit of the coend times the leg at `X`. -/
theorem unit_whiskerRight_dualCoendBraidLM
    (hi : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A) (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    ((leftDualUnitIso C).inv ≫ (λ_ _).inv) ▷ (X ⊗ (ᘁX : C)) ≫
      dualCoendBraidLM (𝟙_ C) X ≫ i (𝟙_ C ⊗ X) = (λ_ _).hom ≫ i X := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  have hr : (ρ_ (ᘁX : C)).inv ≫ (ᘁX : C) ◁ (leftDualUnitIso C).inv ≫
      (leftDualTensorIso (𝟙_ C) X).inv = (ᘁ(λ_ X).hom) := by
    rw [leftDualTensorIso_hom_left_unitality]; simp
  generalize (leftDualUnitIso C).inv = d at hr ⊢
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ (d ▷ (X ⊗ (ᘁX : C)) ≫
        (β_ (ᘁ(𝟙_ C) : C) (X ⊗ (ᘁX : C))).hom) ⊗≫
        (𝟙_ C ⊗ X) ◁ (leftDualTensorIso (𝟙_ C) X).inv ≫ i (𝟙_ C ⊗ X) := by
        rw [dualCoendBraidLM]; monoidal
    _ = (λ_ _).hom ≫ (λ_ X).inv ▷ (ᘁX : C) ≫ (𝟙_ C ⊗ X) ◁ ((ρ_ (ᘁX : C)).inv ≫ (ᘁX : C) ◁ d ≫
          (leftDualTensorIso (𝟙_ C) X).inv) ≫ i (𝟙_ C ⊗ X) := by
        rw [braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    _ = _ := by rw [hr, ← hi, inv_hom_whiskerRight_assoc]

end Legs

variable [RigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i}
  {m : F ⊗ F ⟶ F}

namespace IsDualCoendMul

variable (hm : IsDualCoendMul (𝟭 C) hF m)
include hm

/-- The multiplication of the coend is associative. -/
theorem mul_assoc : m ▷ F ≫ m = (α_ F F F).hom ≫ F ◁ m ≫ m := by
  refine hF.triple_hom_ext fun L M N => ?_
  have h := hm.isLegMul.left
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
    associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, h,
    Category.comp_id, ← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom,
    Category.assoc, Category.assoc, h, h]
  exact dualCoendBraidLM_associativity (fun f => hF.1 f) L M N

/-- The unit of the coend, on the left. -/
theorem coendUnit_mul : coendUnit (𝟭 C) i ▷ F ≫ m = (λ_ F).hom := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  have hu : coendUnit (𝟭 C) i = ((leftDualUnitIso C).inv ≫ (λ_ _).inv) ≫ i (𝟙_ C) := by
    rw [← coevaluation_unit]; simp [coendUnit]
  refine hF.isLegFamily.left_hom_ext fun X => ?_
  rw [whisker_exchange_assoc, hu, comp_whiskerRight_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    hm.isLegMul.left, unit_whiskerRight_dualCoendBraidLM fun f => hF.1 f, leftUnitor_naturality]

/-- The unit of the coend, on the right. -/
theorem mul_coendUnit : F ◁ coendUnit (𝟭 C) i ≫ m = (ρ_ F).hom := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  have hu : coendUnit (𝟭 C) i = ((leftDualUnitIso C).inv ≫ (λ_ _).inv) ≫ i (𝟙_ C) := by
    rw [← coevaluation_unit]; simp [coendUnit]
  refine hF.isLegFamily.right_hom_ext fun X => ?_
  rw [← whisker_exchange_assoc, hu, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.tensorHom_def'_assoc, hm.isLegMul.left,
    whiskerLeft_unit_dualCoendBraidLM fun f => hF.1 f, rightUnitor_naturality]

end IsDualCoendMul

/-- The coend has at most one antipode. -/
theorem IsCoendAntipode.unique {hm : IsDualCoendMul (𝟭 C) hF m} {γ γ' : F ⟶ F}
    (h : IsCoendAntipode (𝟭 C) hm γ) (h' : IsCoendAntipode (𝟭 C) hm γ') : γ = γ' := by
  refine hF.hom_ext fun X => ?_
  let : MonObj F :=
    { one := coendUnit (𝟭 C) i
      mul := m
      one_mul := hm.coendUnit_mul
      mul_one := hm.mul_coendUnit
      mul_assoc := hm.mul_assoc }
  let : ComonObj (X ⊗ (ᘁX : C)) :=
    { counit := ε_ (ᘁX : C) X
      comul := coendComulLeg X
      counit_comul := by
        have := coendComulLeg_evaluate_left (𝟙 X)
        rw [id_whiskerRight, Category.id_comp] at this
        rw [← cancel_mono (λ_ _).hom, Category.assoc, this, Iso.inv_hom_id]
      comul_counit := by
        have := coendComulLeg_evaluate_right (𝟙 X)
        rw [id_whiskerRight, Category.id_comp, leftAdjointMate_id,
          MonoidalCategory.whiskerLeft_id] at this
        rw [← cancel_mono (ρ_ _).hom, Category.assoc, this, Iso.inv_hom_id]
      comul_assoc := by
        simp only [coendComulLeg]
        calc _ = 𝟙 _ ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ 𝟙_ C ≫ ((ᘁX : C) ⊗ X) ◁ η_ (ᘁX : C) X) ▷
              (ᘁX : C) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal }
  have h₁ : coendComulLeg X ≫ (i X ≫ γ) ▷ (X ⊗ (ᘁX : C)) ≫ F ◁ i X ≫ m =
      ε_ (ᘁX : C) X ≫ coendUnit (𝟭 C) i := by
    rw [← MonoidalCategory.tensorHom_def_assoc]; simpa using (h X).1
  have h₂ : coendComulLeg X ≫ i X ▷ (X ⊗ (ᘁX : C)) ≫ F ◁ (i X ≫ γ') ≫ m =
      ε_ (ᘁX : C) X ≫ coendUnit (𝟭 C) i := by
    rw [← MonoidalCategory.tensorHom_def_assoc]; simpa using (h' X).2
  exact left_inv_eq_right_inv (M := Conv (X ⊗ (ᘁX : C)) F) h₁ h₂

end TensorCat
