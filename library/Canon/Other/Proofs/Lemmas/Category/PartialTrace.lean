import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Lemmas on partial traces in pivotal categories

Naturality, sliding, linearity, the partial trace over a tensor product, and the commutation of a
left partial trace with a right one.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- The pivotal evaluation is dinatural. -/
@[reassoc]
lemma pivotalEvaluation_naturality {W W' : C} (u : W ⟶ W') :
    u ▷ W'ᘁ ≫ pivotalEvaluation W' = W ◁ uᘁ ≫ pivotalEvaluation W := by
  rw [pivotalEvaluation, pivotalEvaluation, ← comp_whiskerRight_assoc,
    PivotalCategory.pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- The pivotal evaluation of a tensor product is the nesting of those of the factors. -/
@[reassoc]
lemma pivotalEvaluation_tensor (V W : C) :
    pivotalEvaluation (V ⊗ W) = (V ⊗ W) ◁ (rightDualTensorIso V W).hom ≫
      (𝟙 ((V ⊗ W) ⊗ Wᘁ ⊗ Vᘁ) ⊗≫ V ◁ pivotalEvaluation W ▷ Vᘁ ⊗≫ pivotalEvaluation V) := by
  have hφ : (PivotalCategory.pivotalIso (V ⊗ W)).hom =
      ((PivotalCategory.pivotalIso V).hom ⊗ₘ (PivotalCategory.pivotalIso W).hom) ≫
        (doubleDualTensorIso V W).inv := by
    rw [← PivotalCategory.pivotalIso_tensor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have inv_eval : (rightDualTensorIso Wᘁ Vᘁ).inv ▷ (Wᘁ ⊗ Vᘁ) ≫ ε_ (Wᘁ ⊗ Vᘁ) (Wᘁ ⊗ Vᘁ)ᘁ =
      ε_ (Wᘁ ⊗ Vᘁ) ((Vᘁ)ᘁ ⊗ (Wᘁ)ᘁ) :=
    rightDualIso_hom_whiskerRight_comp_evaluation ExactPairing.tensor HasRightDual.exact
  calc
    pivotalEvaluation (V ⊗ W)
      = (((PivotalCategory.pivotalIso V).hom ⊗ₘ (PivotalCategory.pivotalIso W).hom) ≫
          (rightDualTensorIso Wᘁ Vᘁ).inv) ▷ (V ⊗ W)ᘁ ≫
            ((rightDualTensorIso V W).homᘁ ▷ (V ⊗ W)ᘁ ≫ ε_ (V ⊗ W)ᘁ ((V ⊗ W)ᘁ)ᘁ) := by
        simp [pivotalEvaluation, hφ, doubleDualTensorIso, rightDualMapIso]
    _ = (V ⊗ W) ◁ (rightDualTensorIso V W).hom ≫
          ((PivotalCategory.pivotalIso V).hom ⊗ₘ (PivotalCategory.pivotalIso W).hom) ▷
            (Wᘁ ⊗ Vᘁ) ≫ ε_ (Wᘁ ⊗ Vᘁ) ((Vᘁ)ᘁ ⊗ (Wᘁ)ᘁ) := by
        rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, comp_whiskerRight_assoc,
          inv_eval]
    _ = _ := by
        congr 1
        rw [ExactPairing.tensor_evaluation, pivotalEvaluation, pivotalEvaluation, tensorHom_def]
        calc
          _ = 𝟙 _ ⊗≫ ((PivotalCategory.pivotalIso V).hom ▷ (W ⊗ Wᘁ ⊗ Vᘁ) ≫ (Vᘁ)ᘁ ◁
                ((PivotalCategory.pivotalIso W).hom ▷ (Wᘁ ⊗ Vᘁ) ⊗≫
                  ε_ Wᘁ (Wᘁ)ᘁ ▷ Vᘁ)) ⊗≫ ε_ Vᘁ (Vᘁ)ᘁ := by
            monoidal
          _ = _ := by
            rw [← whisker_exchange]; monoidal

/-- The pivotal coevaluation of a tensor product is the nesting of those of the factors. -/
@[reassoc]
lemma pivotalCoevaluation_tensor (V W : C) :
    pivotalCoevaluation (V ⊗ W) ≫ (rightDualTensorIso V W).hom ▷ (V ⊗ W) =
      pivotalCoevaluation W ⊗≫ Wᘁ ◁ pivotalCoevaluation V ▷ W ⊗≫
        𝟙 ((Wᘁ ⊗ Vᘁ) ⊗ V ⊗ W) := by
  have hφ : (PivotalCategory.pivotalIso (V ⊗ W)).inv = (doubleDualTensorIso V W).hom ≫
      ((PivotalCategory.pivotalIso V).inv ⊗ₘ (PivotalCategory.pivotalIso W).inv) := by
    rw [← cancel_epi (PivotalCategory.pivotalIso (V ⊗ W)).hom, Iso.hom_inv_id,
      PivotalCategory.pivotalIso_tensor_assoc]
    simp
  have hom_eta : η_ (Wᘁ ⊗ Vᘁ) (Wᘁ ⊗ Vᘁ)ᘁ ≫ (Wᘁ ⊗ Vᘁ) ◁ (rightDualTensorIso Wᘁ Vᘁ).hom =
      η_ (Wᘁ ⊗ Vᘁ) ((Vᘁ)ᘁ ⊗ (Wᘁ)ᘁ) := by
    have h := @coevaluation_comp_rightAdjointMate C _ _ (Wᘁ ⊗ Vᘁ) (Wᘁ ⊗ Vᘁ)
      ⟨(Vᘁ)ᘁ ⊗ (Wᘁ)ᘁ⟩ ⟨(Wᘁ ⊗ Vᘁ)ᘁ⟩ (𝟙 (Wᘁ ⊗ Vᘁ))
    simp only [id_whiskerRight, Category.comp_id] at h
    exact h
  calc
    pivotalCoevaluation (V ⊗ W) ≫ (rightDualTensorIso V W).hom ▷ (V ⊗ W)
      = (η_ (V ⊗ W)ᘁ ((V ⊗ W)ᘁ)ᘁ ≫ (V ⊗ W)ᘁ ◁ (rightDualTensorIso V W).invᘁ) ≫
          (rightDualTensorIso V W).hom ▷ _ ≫ (Wᘁ ⊗ Vᘁ) ◁ ((rightDualTensorIso Wᘁ Vᘁ).hom ≫
            ((PivotalCategory.pivotalIso V).inv ⊗ₘ (PivotalCategory.pivotalIso W).inv)) := by
        simp only [pivotalCoevaluation, hφ, doubleDualTensorIso, rightDualMapIso, Iso.trans_hom,
          Iso.symm_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange,
          whisker_exchange_assoc]
    _ = η_ (Wᘁ ⊗ Vᘁ) ((Vᘁ)ᘁ ⊗ (Wᘁ)ᘁ) ≫ (Wᘁ ⊗ Vᘁ) ◁
          ((PivotalCategory.pivotalIso V).inv ⊗ₘ (PivotalCategory.pivotalIso W).inv) := by
        rw [coevaluation_comp_rightAdjointMate, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
          Category.id_comp, ← Category.assoc, hom_eta]
    _ = _ := by
        rw [ExactPairing.tensor_coevaluation, pivotalCoevaluation, pivotalCoevaluation,
          tensorHom_def']
        calc
          _ = 𝟙 _ ⊗≫ η_ Wᘁ (Wᘁ)ᘁ ⊗≫ (Wᘁ ◁ ((η_ Vᘁ (Vᘁ)ᘁ ▷ (Wᘁ)ᘁ) ≫
                (Vᘁ ⊗ (Vᘁ)ᘁ) ◁ (PivotalCategory.pivotalIso W).inv)) ⊗≫
                (Wᘁ ⊗ Vᘁ) ◁ ((PivotalCategory.pivotalIso V).inv ▷ W) ⊗≫ 𝟙 _ := by
            monoidal
          _ = _ := by
            rw [← whisker_exchange]; monoidal

/-- The partial trace in a form convenient for coherence computations. -/
lemma rightPartialTrace_eq {X Y : C} (W : C) (f : X ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace W f =
      𝟙 _ ⊗≫ X ◁ η_ W Wᘁ ⊗≫ f ▷ Wᘁ ⊗≫ Y ◁ pivotalEvaluation W ⊗≫ 𝟙 _ := by
  rw [rightPartialTrace]; monoidal

/-- The left partial trace in a form convenient for coherence computations. -/
lemma leftPartialTrace_eq {X Y : C} (W : C) (f : W ⊗ X ⟶ W ⊗ Y) :
    leftPartialTrace W f =
      𝟙 _ ⊗≫ pivotalCoevaluation W ▷ X ⊗≫ Wᘁ ◁ f ⊗≫ ε_ W Wᘁ ▷ Y ⊗≫ 𝟙 _ := by
  rw [leftPartialTrace]; monoidal

/-- The right partial trace is natural in the factor that is left open. -/
lemma rightPartialTrace_naturality {X' X Y Y' W : C} (a : X' ⟶ X) (f : X ⊗ W ⟶ Y ⊗ W)
    (b : Y ⟶ Y') :
    rightPartialTrace W (a ▷ W ≫ f ≫ b ▷ W) = a ≫ rightPartialTrace W f ≫ b := by
  calc
    rightPartialTrace W (a ▷ W ≫ f ≫ b ▷ W)
      = 𝟙 _ ⊗≫ (X' ◁ η_ W Wᘁ ≫ a ▷ (W ⊗ Wᘁ)) ⊗≫ f ▷ Wᘁ ⊗≫
          (b ▷ (W ⊗ Wᘁ) ≫ Y' ◁ pivotalEvaluation W) ⊗≫ 𝟙 _ := by
        rw [rightPartialTrace_eq]; monoidal
    _ = a ≫ rightPartialTrace W f ≫ b := by
        rw [whisker_exchange a, ← whisker_exchange b, rightPartialTrace_eq]; monoidal

/-- The left partial trace is natural in the factor that is left open. -/
lemma leftPartialTrace_naturality {X' X Y Y' W : C} (a : X' ⟶ X) (f : W ⊗ X ⟶ W ⊗ Y)
    (b : Y ⟶ Y') :
    leftPartialTrace W (W ◁ a ≫ f ≫ W ◁ b) = a ≫ leftPartialTrace W f ≫ b := by
  calc
    leftPartialTrace W (W ◁ a ≫ f ≫ W ◁ b)
      = 𝟙 _ ⊗≫ (pivotalCoevaluation W ▷ X' ≫ (Wᘁ ⊗ W) ◁ a) ⊗≫ Wᘁ ◁ f ⊗≫
          ((Wᘁ ⊗ W) ◁ b ≫ ε_ W Wᘁ ▷ Y') ⊗≫ 𝟙 _ := by
        rw [leftPartialTrace_eq]; monoidal
    _ = a ≫ leftPartialTrace W f ≫ b := by
        rw [← whisker_exchange (pivotalCoevaluation W) a, whisker_exchange (ε_ W Wᘁ) b,
          leftPartialTrace_eq]
        monoidal

/-- A morphism on the closed factor slides round the loop. -/
lemma rightPartialTrace_slide {X Y W W' : C} (f : X ⊗ W ⟶ Y ⊗ W') (u : W' ⟶ W) :
    rightPartialTrace W (f ≫ Y ◁ u) = rightPartialTrace W' (X ◁ u ≫ f) := by
  calc
    rightPartialTrace W (f ≫ Y ◁ u)
      = 𝟙 _ ⊗≫ X ◁ η_ W Wᘁ ⊗≫ f ▷ Wᘁ ⊗≫ Y ◁ (u ▷ Wᘁ ≫ pivotalEvaluation W) ⊗≫ 𝟙 _ := by
        rw [rightPartialTrace_eq]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ W Wᘁ ⊗≫ (f ▷ Wᘁ ≫ (Y ⊗ W') ◁ uᘁ) ⊗≫
          Y ◁ pivotalEvaluation W' ⊗≫ 𝟙 _ := by
        rw [pivotalEvaluation_naturality]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ W Wᘁ ≫ W ◁ uᘁ) ⊗≫ f ▷ W'ᘁ ⊗≫
          Y ◁ pivotalEvaluation W' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = rightPartialTrace W' (X ◁ u ≫ f) := by
        rw [coevaluation_comp_rightAdjointMate, rightPartialTrace_eq]; monoidal

/-- Closing up a tensor product is closing up its factors one after the other. -/
lemma rightPartialTrace_tensor {X Y : C} (V W : C) (f : X ⊗ V ⊗ W ⟶ Y ⊗ V ⊗ W) :
    rightPartialTrace (V ⊗ W) f =
      rightPartialTrace V
        (rightPartialTrace W ((α_ X V W).hom ≫ f ≫ (α_ Y V W).inv)) := by
  have hη : η_ (V ⊗ W) (V ⊗ W)ᘁ ≫ (V ⊗ W) ◁ (rightDualTensorIso V W).hom =
      η_ (V ⊗ W) (Wᘁ ⊗ Vᘁ) := by
    have h := @coevaluation_comp_rightAdjointMate C _ _ (V ⊗ W) (V ⊗ W) ⟨Wᘁ ⊗ Vᘁ⟩ ⟨(V ⊗ W)ᘁ⟩
      (𝟙 (V ⊗ W))
    simp only [id_whiskerRight, Category.comp_id] at h
    exact h
  calc
    rightPartialTrace (V ⊗ W) f
      = 𝟙 _ ⊗≫ X ◁ η_ (V ⊗ W) (V ⊗ W)ᘁ ⊗≫
          (f ▷ (V ⊗ W)ᘁ ≫ (Y ⊗ V ⊗ W) ◁ (rightDualTensorIso V W).hom) ⊗≫
            Y ◁ (𝟙 ((V ⊗ W) ⊗ Wᘁ ⊗ Vᘁ) ⊗≫ V ◁ pivotalEvaluation W ▷
              Vᘁ ⊗≫ pivotalEvaluation V) ⊗≫ 𝟙 _ := by
        rw [rightPartialTrace_eq, pivotalEvaluation_tensor]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (V ⊗ W) (V ⊗ W)ᘁ ≫ (V ⊗ W) ◁ (rightDualTensorIso V W).hom) ⊗≫
          f ▷ (Wᘁ ⊗ Vᘁ) ⊗≫
            Y ◁ (𝟙 ((V ⊗ W) ⊗ Wᘁ ⊗ Vᘁ) ⊗≫ V ◁ pivotalEvaluation W ▷
              Vᘁ ⊗≫ pivotalEvaluation V) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [hη, ExactPairing.tensor_coevaluation, rightPartialTrace_eq, rightPartialTrace_eq]
        monoidal

/-- A factor on the left that is not touched comes out of the right partial trace. -/
lemma rightPartialTrace_whiskerLeft {X Y : C} (A W : C) (g : X ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace W ((α_ A X W).hom ≫ A ◁ g ≫ (α_ A Y W).inv) =
      A ◁ rightPartialTrace W g := by
  rw [rightPartialTrace_eq, rightPartialTrace_eq]; monoidal

/-- A factor on the right that is not touched comes out of the left partial trace. -/
lemma leftPartialTrace_whiskerRight {X Y : C} (W A : C) (g : W ⊗ X ⟶ W ⊗ Y) :
    leftPartialTrace W ((α_ W X A).inv ≫ g ▷ A ≫ (α_ W Y A).hom) =
      leftPartialTrace W g ▷ A := by
  rw [leftPartialTrace_eq, leftPartialTrace_eq]; monoidal

/-- A left partial trace commutes with a right one. -/
lemma leftPartialTrace_rightPartialTrace {X Y : C} (V W : C)
    (f : (V ⊗ X) ⊗ W ⟶ (V ⊗ Y) ⊗ W) :
    leftPartialTrace V (rightPartialTrace W f) =
      rightPartialTrace W (leftPartialTrace V ((α_ V X W).inv ≫ f ≫ (α_ V Y W).hom)) := by
  calc
    leftPartialTrace V (rightPartialTrace W f)
      = 𝟙 _ ⊗≫ (pivotalCoevaluation V ▷ (X ⊗ 𝟙_ C) ≫ (Vᘁ ⊗ V) ◁ (X ◁ η_ W Wᘁ)) ⊗≫
          Vᘁ ◁ f ▷ Wᘁ ⊗≫
            ((Vᘁ ⊗ V) ◁ (Y ◁ pivotalEvaluation W) ≫ ε_ V Vᘁ ▷ (Y ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [leftPartialTrace_eq, rightPartialTrace_eq]; monoidal
    _ = _ := by
        rw [← whisker_exchange (pivotalCoevaluation V), whisker_exchange (ε_ V Vᘁ),
          leftPartialTrace_eq, rightPartialTrace_eq]
        monoidal

/-- Closing up a tensor product on the left is closing up its factors one after the other,
the outer one last. -/
lemma leftPartialTrace_tensor {X Y : C} (V W : C) (f : (V ⊗ W) ⊗ X ⟶ (V ⊗ W) ⊗ Y) :
    leftPartialTrace (V ⊗ W) f =
      leftPartialTrace W
        (leftPartialTrace V ((α_ V W X).inv ≫ f ≫ (α_ V W Y).hom)) := by
  have hε : (rightDualTensorIso V W).hom ▷ (V ⊗ W) ≫ ε_ (V ⊗ W) (Wᘁ ⊗ Vᘁ) =
      ε_ (V ⊗ W) (V ⊗ W)ᘁ :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor
  calc
    leftPartialTrace (V ⊗ W) f
      = 𝟙 _ ⊗≫ pivotalCoevaluation (V ⊗ W) ▷ X ⊗≫
          ((V ⊗ W)ᘁ ◁ f ≫ (rightDualTensorIso V W).hom ▷ ((V ⊗ W) ⊗ Y)) ⊗≫
            ε_ (V ⊗ W) (Wᘁ ⊗ Vᘁ) ▷ Y ⊗≫ 𝟙 _ := by
        rw [leftPartialTrace_eq, ← hε]; monoidal
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation (V ⊗ W) ≫
            (rightDualTensorIso V W).hom ▷ (V ⊗ W)) ▷ X ⊗≫
          (Wᘁ ⊗ Vᘁ) ◁ f ⊗≫ ε_ (V ⊗ W) (Wᘁ ⊗ Vᘁ) ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [pivotalCoevaluation_tensor, ExactPairing.tensor_evaluation, leftPartialTrace_eq,
          leftPartialTrace_eq]
        monoidal

/-- The trace is the right partial trace onto the unit. -/
lemma catTrace_eq_rightPartialTrace {X : C} (f : X ⟶ X) :
    catTrace f = rightPartialTrace X ((λ_ X).hom ≫ f ≫ (λ_ X).inv) := by
  rw [rightPartialTrace_eq, catTrace, leftQuantumTrace, pivotalEvaluation]; monoidal

/-- The right trace is the left partial trace onto the unit. -/
lemma rightCatTrace_eq_leftPartialTrace {X : C} (f : X ⟶ X) :
    rightCatTrace f = leftPartialTrace X ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv) := by
  rw [leftPartialTrace_eq, rightCatTrace, rightQuantumTrace, pivotalCoevaluation]; monoidal

/-- The trace on a tensor product is the trace of the right partial trace. -/
lemma catTrace_tensor_eq {X W : C} (h : X ⊗ W ⟶ X ⊗ W) :
    catTrace h = catTrace (rightPartialTrace W h) := by
  rw [catTrace_eq_rightPartialTrace, rightPartialTrace_tensor, catTrace_eq_rightPartialTrace,
    ← rightPartialTrace_naturality]
  congr 2
  simp

/-- The right trace on a tensor product is the right trace of the left partial trace. -/
lemma rightCatTrace_tensor_eq {X W : C} (h : W ⊗ X ⟶ W ⊗ X) :
    rightCatTrace h = rightCatTrace (leftPartialTrace W h) := by
  rw [rightCatTrace_eq_leftPartialTrace, leftPartialTrace_tensor,
    rightCatTrace_eq_leftPartialTrace, ← leftPartialTrace_naturality]
  congr 2
  simp

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The right partial trace is additive. -/
lemma rightPartialTrace_add {X Y : C} (W : C) (f g : X ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace W (f + g) = rightPartialTrace W f + rightPartialTrace W g := by
  simp [rightPartialTrace, MonoidalPreadditive.add_whiskerRight]

variable {k : Type w} [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- The right partial trace is homogeneous. -/
lemma rightPartialTrace_smul {X Y : C} (W : C) (c : k) (f : X ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace W (c • f) = c • rightPartialTrace W f := by
  simp [rightPartialTrace]

end Linear

end Canon
