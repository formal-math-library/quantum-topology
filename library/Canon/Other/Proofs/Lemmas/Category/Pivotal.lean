import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualPairing
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Lemmas on quantum traces and pivotal structures
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

open PivotalCategory (pivotalIso)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The dual of the unit that the rigid structure chooses. -/
@[instance_reducible]
def unitChosenDual : HasRightDual (𝟙_ C) :=
  RightRigidCategory.rightDual _

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- Cyclicity of the left quantum trace. -/
theorem leftQuantumTrace_comp {X Y : C} (c : X ⟶ Y) (a : Y ⟶ (Xᘁ)ᘁ) :
    leftQuantumTrace (c ≫ a) = leftQuantumTrace (a ≫ (cᘁ)ᘁ) := by
  unfold leftQuantumTrace
  rw [comp_whiskerRight, Category.assoc, ← coevaluation_comp_rightAdjointMate_assoc c,
    whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation (cᘁ)]

/-- Cyclicity of the right quantum trace. -/
theorem rightQuantumTrace_comp {X Y : C} (c : X ⟶ Y) (b : (Yᘁ)ᘁ ⟶ X) :
    rightQuantumTrace (b ≫ c) = rightQuantumTrace ((cᘁ)ᘁ ≫ b) := by
  unfold rightQuantumTrace
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    coevaluation_comp_rightAdjointMate_assoc (cᘁ), ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation c]

/-- The left trace of `a` is the right trace of its transpose. -/
theorem rightQuantumTrace_rightAdjointMate {X : C} (a : X ⟶ (Xᘁ)ᘁ) :
    rightQuantumTrace (X := Xᘁ) (aᘁ) = leftQuantumTrace a :=
  coevaluation_comp_rightAdjointMate_assoc a _

/-- The right trace of `b` is the left trace of its transpose. -/
theorem leftQuantumTrace_rightAdjointMate {X : C} (b : (Xᘁ)ᘁ ⟶ X) :
    leftQuantumTrace (X := Xᘁ) (bᘁ) = rightQuantumTrace b := by
  unfold leftQuantumTrace rightQuantumTrace
  rw [rightAdjointMate_comp_evaluation b]

variable (C) in
/-- The dual of the tensor unit is the unit. -/
def unitRightDualIso : (𝟙_ C)ᘁ ≅ 𝟙_ C :=
  rightDualIso HasRightDual.exact exactPairingUnit

/-- The double dual of the unit is the unit. -/
def unitDoubleDualIso : ((𝟙_ C)ᘁ)ᘁ ≅ 𝟙_ C :=
  (rightDualMapIso (unitRightDualIso C)).symm ≪≫ unitRightDualIso C

theorem evaluation_unit :
    ε_ (𝟙_ C) (𝟙_ C)ᘁ = (unitRightDualIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom :=
  (rightDualIso_hom_comp_evaluation HasRightDual.exact exactPairingUnit).symm

/-- The transpose of a state `g : 𝟙_ C ⟶ W` is the evaluation against it. -/
theorem rightAdjointMate_state {W : C} (g : 𝟙_ C ⟶ W) :
    gᘁ ≫ (unitRightDualIso C).hom = (ρ_ Wᘁ).inv ≫ Wᘁ ◁ g ≫ ε_ W Wᘁ := by
  rw [← rightAdjointMate_comp_evaluation g, evaluation_unit, Iso.eq_inv_comp,
    ← rightUnitor_naturality, comp_whiskerRight, Category.assoc]

theorem rightDualTensorIso_hom_comp_evaluation (X Y : C) :
    (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      ε_ (X ⊗ Y) (X ⊗ Y)ᘁ :=
  rightDualIso_hom_comp_evaluation _ _

theorem rightDualTensorIso_inv_comp_evaluation (X Y : C) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ =
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor := by
  rw [← rightDualTensorIso_hom_comp_evaluation, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

theorem tensor_evaluation (X Y : C) :
    @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      (𝟙 ((Yᘁ ⊗ Xᘁ) ⊗ X ⊗ Y) ⊗≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ ε_ Y Yᘁ) :=
  rfl

/-- The double dual applied to a pairing `A ⊗ B ⟶ 𝟙_ C`, through any state `g` representing
the transpose of the pairing. -/
theorem doubleDual_pairing {A B : C} (f : A ⊗ B ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ (Bᘁ : C) ⊗ (Aᘁ : C))
    (hg : g ▷ (A ⊗ B) ≫
      @ExactPairing.evaluation C _ _ (A ⊗ B) (Bᘁ ⊗ Aᘁ) ExactPairing.tensor =
        (λ_ (A ⊗ B)).hom ≫ f) :
    (doubleDualTensorIso A B).inv ≫ (fᘁ)ᘁ ≫ (unitDoubleDualIso (C := C)).hom =
      (ρ_ _).inv ≫ (((Aᘁ)ᘁ : C) ⊗ ((Bᘁ)ᘁ : C)) ◁ g ≫
        @ExactPairing.evaluation C _ _ ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ)ᘁ : C) ⊗ ((Bᘁ)ᘁ : C))
          ExactPairing.tensor := by
  have hA : (unitRightDualIso C).inv ≫ fᘁ ≫ (rightDualTensorIso A B).hom = g := by
    let : ExactPairing (A ⊗ B) (Bᘁ ⊗ Aᘁ) := ExactPairing.tensor
    apply hom_rightDual_ext (X := A ⊗ B)
    rw [hg, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, unitors_equal.symm, leftUnitor_naturality]
  calc
    _ = (rightDualTensorIso Bᘁ Aᘁ).inv ≫
        ((unitRightDualIso C).inv ≫ fᘁ ≫ (rightDualTensorIso A B).hom)ᘁ ≫
          (unitRightDualIso C).hom := by
      simp [doubleDualTensorIso, unitDoubleDualIso, rightDualMapIso, comp_rightAdjointMate]
    _ = (rightDualTensorIso Bᘁ Aᘁ).inv ≫ gᘁ ≫ (unitRightDualIso C).hom := by rw [hA]
    _ = _ := by
      rw [rightAdjointMate_state, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        rightDualTensorIso_inv_comp_evaluation]

variable [PivotalCategory C]

/-- The pivotal isomorphism at the unit is the canonical one. -/
theorem pivotalIso_unit :
    (pivotalIso (𝟙_ C)).hom ≫ (unitDoubleDualIso (C := C)).hom = 𝟙 (𝟙_ C) := by
  set u := (unitDoubleDualIso (C := C)).hom with hu
  set p := (pivotalIso (𝟙_ C)).hom with hp
  have key : (doubleDualTensorIso (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).homᘁ)ᘁ ≫ u =
      (u ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom := by
    let U : C := (𝟙_ C)ᘁ
    let r : 𝟙_ C ⟶ U := (unitRightDualIso C).inv
    have h1 : r ▷ (𝟙_ C) ≫ ε_ (𝟙_ C) U = (ρ_ (𝟙_ C)).hom := by
      rw [evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp]
    have h2 : u = (ρ_ Uᘁ).inv ≫ (Uᘁ : C) ◁ r ≫ ε_ U Uᘁ := by
      rw [hu, ← rightAdjointMate_state]
      simp [unitDoubleDualIso, rightDualMapIso, r]
    rw [doubleDual_pairing (λ_ (𝟙_ C)).hom ((λ_ (𝟙_ C)).inv ≫ (r ⊗ₘ r))]
    · rw [h2, tensor_evaluation, tensorHom_def, tensorHom_def']
      calc
        _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (((Uᘁ : C) ◁ r) ▷ 𝟙_ C ≫ ((Uᘁ : C) ⊗ U) ◁ r ≫
            ε_ U Uᘁ ▷ U) ⊗≫ ε_ U Uᘁ := by monoidal
        _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (((Uᘁ : C) ◁ r) ▷ 𝟙_ C ≫ ε_ U Uᘁ ▷ 𝟙_ C ≫
            (𝟙_ C) ◁ r) ⊗≫ ε_ U Uᘁ := by rw [whisker_exchange]
        _ = _ := by monoidal
    · rw [tensor_evaluation, tensorHom_def']
      calc
        _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (r ▷ 𝟙_ C) ⊗≫
            (r ▷ (U ⊗ 𝟙_ C) ≫ U ◁ ε_ (𝟙_ C) U)) ▷ 𝟙_ C ⊗≫ ε_ (𝟙_ C) U := by monoidal
        _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (r ▷ 𝟙_ C) ⊗≫
            ((𝟙_ C) ◁ ε_ (𝟙_ C) U ≫ r ▷ 𝟙_ C)) ▷ 𝟙_ C ⊗≫ ε_ (𝟙_ C) U := by
          rw [← whisker_exchange]
        _ = 𝟙 _ ⊗≫ (r ▷ 𝟙_ C ≫ ε_ (𝟙_ C) U) ⊗≫ (r ▷ 𝟙_ C ≫ ε_ (𝟙_ C) U) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [h1]; monoidal
  have h11 : (λ_ (𝟙_ C)).hom ≫ p ≫ u = ((p ≫ u) ⊗ₘ (p ≫ u)) ≫ (λ_ (𝟙_ C)).hom := by
    rw [PivotalCategory.pivotalIso_naturality_assoc, ← tensorHom_comp_tensorHom, Category.assoc,
      ← key, ← PivotalCategory.pivotalIso_tensor]
    simp
  have h : p ≫ u = (p ≫ u) ≫ (p ≫ u) := by
    have := congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ t) h11
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality] at this
    simpa [unitors_equal, unitors_inv_equal] using this
  have hiso : IsIso (p ≫ u) := inferInstance
  exact ((cancel_epi (p ≫ u)).1 ((Category.comp_id _).trans h)).symm

/-- The pivotal isomorphism of a dual is the transpose of the inverse pivotal isomorphism. -/
theorem pivotalIso_rightDual (X : C) : (pivotalIso Xᘁ).hom = (pivotalIso X).invᘁ := by
  have key : (doubleDualTensorIso Xᘁ X).inv ≫ ((ε_ X Xᘁ)ᘁ)ᘁ ≫
      (unitDoubleDualIso (C := C)).hom = ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ := by
    rw [doubleDual_pairing (ε_ X Xᘁ) (η_ Xᘁ (Xᘁ)ᘁ)]
    · rw [tensor_evaluation]
      calc
        _ = 𝟙 _ ⊗≫ (((Xᘁ)ᘁ)ᘁ : C) ◁ (((Xᘁ)ᘁ : C) ◁ η_ Xᘁ (Xᘁ)ᘁ ⊗≫
            ε_ Xᘁ (Xᘁ)ᘁ ▷ ((Xᘁ)ᘁ : C)) ⊗≫
            ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ := by monoidal
        _ = _ := by rw [coevaluation_evaluation'']; monoidal
    · rw [tensor_evaluation]
      calc
        _ = 𝟙 _ ⊗≫ (η_ Xᘁ (Xᘁ)ᘁ ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ Xᘁ (Xᘁ)ᘁ) ▷ X ⊗≫
            ε_ X Xᘁ := by
          monoidal
        _ = _ := by rw [evaluation_coevaluation'']; monoidal
  have h : ((pivotalIso Xᘁ).hom ≫ (pivotalIso X).homᘁ) ▷ X ≫ ε_ X Xᘁ =
      𝟙 Xᘁ ▷ X ≫ ε_ X Xᘁ := by
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← tensorHom_def_assoc, ← key, ← PivotalCategory.pivotalIso_tensor_assoc,
      Iso.hom_inv_id_assoc, ← PivotalCategory.pivotalIso_naturality_assoc, pivotalIso_unit,
      Category.comp_id, id_whiskerRight, Category.id_comp]
  have h' := hom_rightDual_ext (X := X) h
  rw [← Category.comp_id (pivotalIso Xᘁ).hom, ← rightAdjointMate_id, ← (pivotalIso X).inv_hom_id,
    comp_rightAdjointMate, reassoc_of% h']

/-- The right trace is cyclic. -/
theorem rightCatTrace_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightCatTrace (f ≫ g) = rightCatTrace (g ≫ f) := by
  unfold rightCatTrace
  rw [← Category.assoc, rightQuantumTrace_comp g]
  congr 1
  have := PivotalCategory.pivotalIso_naturality g
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, this, Iso.inv_hom_id_assoc]

theorem catTrace_id (X : C) : catTrace (𝟙 X) = catDim X := by
  rw [catTrace, Category.id_comp]; rfl

/-- The dimension of a dual is the right trace of the identity. -/
theorem catDim_rightDual (X : C) : catDim Xᘁ = rightCatTrace (𝟙 X) := by
  rw [catDim, rightCatTrace, Category.comp_id, pivotalIso_rightDual,
    leftQuantumTrace_rightAdjointMate]

/-- In a spherical category an object and its dual have the same dimension. -/
theorem catDim_rightDual_eq [IsSpherical C] (X : C) : catDim Xᘁ = catDim X := by
  rw [catDim_rightDual, ← IsSpherical.trace_eq, catTrace_id]

/-- Isomorphic objects have the same dimension. -/
theorem catDim_congr {X Y : C} (e : X ≅ Y) : catDim X = catDim Y := by
  rw [← catTrace_id, ← catTrace_id, ← e.hom_inv_id, catTrace_comp_comm, e.inv_hom_id]

/-- The unit has dimension one. -/
theorem catDim_unit : catDim (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have h : (pivotalIso (𝟙_ C)).hom = (unitDoubleDualIso (C := C)).inv :=
    (Iso.comp_hom_eq_id _).1 pivotalIso_unit
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  rw [catDim, h, leftQuantumTrace]
  simp only [unitDoubleDualIso, rightDualMapIso, Iso.trans_inv, Iso.symm_inv, comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, reassoc_of% hη, evaluation_unit, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The pivotal structure makes every object a right dual of its own dual. -/
@[instance_reducible]
def exactPairingDualSelf (X : C) : ExactPairing Xᘁ X :=
  exactPairingCongrRight (pivotalIso X)

/-- The trace is multiplicative on tensor products, once the trace of the right-hand factor
commutes with the left-hand object. -/
theorem catTrace_tensor {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (hcentral : X ◁ catTrace g = (ρ_ X).hom ≫ (λ_ X).inv ≫ catTrace g ▷ X ≫
      (λ_ X).hom ≫ (ρ_ X).inv) :
    catTrace (f ⊗ₘ g) = catTrace g ≫ catTrace f := by
  let T := rightDualTensorIso X Y
  let : ExactPairing (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := ExactPairing.tensor
  have hη : η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ T.hom =
      η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y)
      ⟨(Yᘁ : C) ⊗ (Xᘁ : C)⟩ (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  set a := f ≫ (pivotalIso X).hom with ha
  set b := g ≫ (pivotalIso Y).hom with hb
  calc
    catTrace (f ⊗ₘ g)
      = η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫
          ((a ⊗ₘ b) ≫ (doubleDualTensorIso X Y).inv) ▷ (X ⊗ Y)ᘁ ≫
          ε_ (X ⊗ Y)ᘁ ((X ⊗ Y)ᘁ)ᘁ := by
      rw [catTrace, leftQuantumTrace, ha, hb, ← tensorHom_comp_tensorHom,
        ← PivotalCategory.pivotalIso_tensor]
      simp
    _ = η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (a ⊗ₘ b) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
          @ExactPairing.evaluation C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C))
            (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) ExactPairing.tensor := by
      simp only [doubleDualTensorIso, rightDualMapIso, Iso.trans_inv, Iso.symm_inv,
        comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% hη,
        rightDualTensorIso_inv_comp_evaluation]
    _ = η_ X Xᘁ ⊗≫ (X ◁ catTrace g) ▷ (Xᘁ : C) ⊗≫ a ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by
      rw [catTrace, ← hb, leftQuantumTrace, tensor_evaluation, tensorHom_def']
      change (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ (Xᘁ : C) ⊗≫ 𝟙 _) ≫ _ = _
      calc
        _ = η_ X Xᘁ ⊗≫ (X ◁ (η_ Y Yᘁ ≫ b ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
            (a ▷ ((((Yᘁ)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
              ((Xᘁ)ᘁ : C) ◁ (ε_ Yᘁ (Yᘁ)ᘁ ▷ (Xᘁ : C))) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by monoidal
        _ = η_ X Xᘁ ⊗≫ (X ◁ (η_ Y Yᘁ ≫ b ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
            (X ◁ (ε_ Yᘁ (Yᘁ)ᘁ ▷ (Xᘁ : C)) ≫ a ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫
              ε_ Xᘁ (Xᘁ)ᘁ := by rw [← whisker_exchange]
        _ = _ := by monoidal
    _ = _ := by
      rw [hcentral, catTrace, catTrace, ← ha, leftQuantumTrace, leftQuantumTrace]
      calc
        _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ X Xᘁ ≫
            (η_ Y Yᘁ ≫ b ▷ (Yᘁ : C) ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ (X ⊗ (Xᘁ : C))) ⊗≫
              a ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by monoidal
        _ = 𝟙 _ ⊗≫ ((η_ Y Yᘁ ≫ b ▷ (Yᘁ : C) ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ 𝟙_ C ≫
            (𝟙_ C) ◁ η_ X Xᘁ) ⊗≫ a ▷ (Xᘁ : C) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by rw [whisker_exchange]
        _ = _ := by monoidal

end Canon
