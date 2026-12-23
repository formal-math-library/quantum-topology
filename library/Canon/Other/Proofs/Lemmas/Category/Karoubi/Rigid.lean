import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Monoidal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals, braiding and twist on an idempotent completion

The idempotent completion of a rigid, braided or ribbon category is again one: the dual of `(X, p)`
is the dual of `X` with the mate of `p`, and braidings and twists are composed with the idempotents.
-/

noncomputable section

universe w v u

namespace Canon

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

attribute [local instance] karoubiMonoidal

/-- The tensor product of an idempotent completion is biadditive. -/
theorem karoubiMonoidalPreadditive [Preadditive C] [MonoidalPreadditive C] :
    MonoidalPreadditive (Karoubi C) where
  whiskerLeft_zero := Karoubi.hom_ext _ _ (MonoidalPreadditive.tensor_zero _)
  zero_whiskerRight := Karoubi.hom_ext _ _ (MonoidalPreadditive.zero_tensor _)
  whiskerLeft_add _ _ := Karoubi.hom_ext _ _ (MonoidalPreadditive.tensor_add _ _ _)
  add_whiskerRight _ _ := Karoubi.hom_ext _ _ (MonoidalPreadditive.add_tensor _ _ _)

attribute [local instance] karoubiMonoidalPreadditive karoubiLinear

/-- The tensor product of an idempotent completion is bilinear. -/
theorem karoubiMonoidalLinear (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : MonoidalLinear k (Karoubi C) where
  whiskerLeft_smul X _ _ r f := Karoubi.hom_ext _ _ <| by
    change X.p ⊗ₘ (r • f.f) = r • (X.p ⊗ₘ f.f)
    simp [tensorHom_def]
  smul_whiskerRight r _ _ f X := Karoubi.hom_ext _ _ <| by
    change (r • f.f) ⊗ₘ X.p = r • (f.f ⊗ₘ X.p)
    simp [tensorHom_def]

/-- The embedding of a monoidal category in its idempotent completion is monoidal. -/
@[instance_reducible]
def toKaroubiMonoidal : (toKaroubi C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y =>
        { hom := ⟨𝟙 (X ⊗ Y), by change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = _; simp⟩
          inv := ⟨𝟙 (X ⊗ Y), by change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) = _; simp⟩
          hom_inv_id := Karoubi.hom_ext _ _ <| by
            change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y)
            simp
          inv_hom_id := Karoubi.hom_ext _ _ <| by
            change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y)
            simp }
      μIso_hom_natural_left := fun {X Y} f Z => Karoubi.hom_ext _ _ <| by
        change (f ⊗ₘ 𝟙 Z) ≫ 𝟙 (Y ⊗ Z) = 𝟙 (X ⊗ Z) ≫ f ▷ Z
        simp
      μIso_hom_natural_right := fun {X Y} Z f => Karoubi.hom_ext _ _ <| by
        change (𝟙 Z ⊗ₘ f) ≫ 𝟙 (Z ⊗ Y) = 𝟙 (Z ⊗ X) ≫ Z ◁ f
        simp
      associativity := fun X Y Z => Karoubi.hom_ext _ _ <| by
        change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (α_ X Y Z).hom) ≫ (𝟙 X ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ 𝟙 (X ⊗ Y ⊗ Z)
        simp
      left_unitality := fun X => Karoubi.hom_ext _ _ <| by
        change (λ_ X).hom ≫ 𝟙 X = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
        simp
      right_unitality := fun X => Karoubi.hom_ext _ _ <| by
        change (ρ_ X).hom ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
        simp }

section Rigid

variable {C}

/-- An exact pairing with compatible idempotents on both objects gives one on the direct
summands cut out by them. -/
@[instance_reducible]
def karoubiExactPairing (P Q : Karoubi C) [ExactPairing P.X Q.X]
    (hη : η_ P.X Q.X ≫ P.p ▷ Q.X = η_ P.X Q.X ≫ P.X ◁ Q.p)
    (hε : Q.X ◁ P.p ≫ ε_ P.X Q.X = Q.p ▷ P.X ≫ ε_ P.X Q.X) : ExactPairing P Q where
  coevaluation' := ⟨η_ P.X Q.X ≫ (P.p ⊗ₘ Q.p), by
    change 𝟙 _ ≫ (η_ P.X Q.X ≫ (P.p ⊗ₘ Q.p)) ≫ (P.p ⊗ₘ Q.p) = _
    simp⟩
  evaluation' := ⟨(Q.p ⊗ₘ P.p) ≫ ε_ P.X Q.X, by
    change (Q.p ⊗ₘ P.p) ≫ ((Q.p ⊗ₘ P.p) ≫ ε_ P.X Q.X) ≫ 𝟙 _ = _
    simp⟩
  coevaluation_evaluation' := Karoubi.hom_ext _ _ <| by
    change (Q.p ⊗ₘ (η_ P.X Q.X ≫ (P.p ⊗ₘ Q.p))) ≫
        ((Q.p ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ (α_ Q.X P.X Q.X).inv) ≫
          (((Q.p ⊗ₘ P.p) ≫ ε_ P.X Q.X) ⊗ₘ Q.p) =
      ((ρ_ Q.X).hom ≫ Q.p) ≫ Q.p ≫ (λ_ Q.X).inv
    have h₁ : η_ P.X Q.X ≫ (P.p ⊗ₘ Q.p) = η_ P.X Q.X ≫ P.X ◁ Q.p := by
      rw [tensorHom_def, reassoc_of% hη, ← MonoidalCategory.whiskerLeft_comp, Q.idem]
    have h₂ : (Q.p ⊗ₘ P.p) ≫ ε_ P.X Q.X = Q.p ▷ P.X ≫ ε_ P.X Q.X := by
      rw [tensorHom_def, Category.assoc, hε, ← comp_whiskerRight_assoc, Q.idem]
    rw [Category.assoc (Q.p ⊗ₘ (P.p ⊗ₘ Q.p)), tensorHom_comp_tensorHom_assoc, Category.assoc,
      tensorHom_comp_tensorHom P.p, P.idem, Q.idem, h₁, h₂, tensorHom_def, tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ Q.p ⊗≫ Q.X ◁ η_ P.X Q.X ⊗≫
          (Q.X ◁ (P.X ◁ Q.p) ≫ Q.p ▷ (P.X ⊗ Q.X)) ⊗≫ ε_ P.X Q.X ▷ Q.X ⊗≫ Q.p ⊗≫ 𝟙 _ := by
            monoidal
      _ = 𝟙 _ ⊗≫ Q.p ⊗≫ (Q.X ◁ η_ P.X Q.X ≫ Q.p ▷ (P.X ⊗ Q.X)) ⊗≫
          ((Q.X ⊗ P.X) ◁ Q.p ≫ ε_ P.X Q.X ▷ Q.X) ⊗≫ Q.p ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Q.p ⊗≫ Q.p ▷ 𝟙_ C ⊗≫ Q.X ◁ η_ P.X Q.X ⊗≫
          ((Q.X ⊗ P.X) ◁ Q.p ≫ ε_ P.X Q.X ▷ Q.X) ⊗≫ Q.p ⊗≫ 𝟙 _ := by
            rw [whisker_exchange (Q.p) (η_ P.X Q.X)]; monoidal
      _ = 𝟙 _ ⊗≫ Q.p ⊗≫ Q.p ⊗≫ (Q.X ◁ η_ P.X Q.X ⊗≫ ε_ P.X Q.X ▷ Q.X) ⊗≫ Q.p ⊗≫ Q.p ⊗≫
          𝟙 _ := by rw [whisker_exchange (ε_ P.X Q.X) Q.p]; monoidal
      _ = 𝟙 _ ⊗≫ ((Q.p ≫ Q.p) ≫ Q.p ≫ Q.p) ⊗≫ 𝟙 _ := by
            rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = _ := by rw [Q.idem, Q.idem, Category.assoc, reassoc_of% Q.idem]; monoidal
  evaluation_coevaluation' := Karoubi.hom_ext _ _ <| by
    change ((η_ P.X Q.X ≫ (P.p ⊗ₘ Q.p)) ⊗ₘ P.p) ≫
        (((P.p ⊗ₘ Q.p) ⊗ₘ P.p) ≫ (α_ P.X Q.X P.X).hom) ≫
          (P.p ⊗ₘ ((Q.p ⊗ₘ P.p) ≫ ε_ P.X Q.X)) =
      ((λ_ P.X).hom ≫ P.p) ≫ P.p ≫ (ρ_ P.X).inv
    have h₁ : η_ P.X Q.X ≫ (P.p ⊗ₘ Q.p) = η_ P.X Q.X ≫ P.p ▷ Q.X := by
      rw [tensorHom_def', ← reassoc_of% hη, ← comp_whiskerRight, P.idem]
    have h₂ : (Q.p ⊗ₘ P.p) ≫ ε_ P.X Q.X = Q.X ◁ P.p ≫ ε_ P.X Q.X := by
      rw [tensorHom_def', Category.assoc, ← hε, ← MonoidalCategory.whiskerLeft_comp_assoc, P.idem]
    rw [Category.assoc (((P.p ⊗ₘ Q.p)) ⊗ₘ P.p), tensorHom_comp_tensorHom_assoc, Category.assoc,
      tensorHom_comp_tensorHom P.p, P.idem, Q.idem, h₁, h₂, tensorHom_def', tensorHom_def']
    calc _ = 𝟙 _ ⊗≫ P.p ⊗≫ η_ P.X Q.X ▷ P.X ⊗≫
          (P.p ▷ Q.X ▷ P.X ≫ (P.X ⊗ Q.X) ◁ P.p) ⊗≫ P.X ◁ ε_ P.X Q.X ⊗≫ P.p ⊗≫ 𝟙 _ := by
            monoidal
      _ = 𝟙 _ ⊗≫ P.p ⊗≫ (η_ P.X Q.X ▷ P.X ≫ (P.X ⊗ Q.X) ◁ P.p) ⊗≫
          (P.p ▷ (Q.X ⊗ P.X) ≫ P.X ◁ ε_ P.X Q.X) ⊗≫ P.p ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ P.p ⊗≫ P.p ⊗≫ (η_ P.X Q.X ▷ P.X ⊗≫ P.X ◁ ε_ P.X Q.X) ⊗≫ P.p ⊗≫ P.p ⊗≫
          𝟙 _ := by rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((P.p ≫ P.p) ≫ P.p ≫ P.p) ⊗≫ 𝟙 _ := by
            rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by rw [P.idem, P.idem, Category.assoc, reassoc_of% P.idem]; monoidal

variable (C)

/-- An idempotent completion of a right rigid category is right rigid. -/
@[instance_reducible]
def karoubiRightRigidCategory [RightRigidCategory C] : RightRigidCategory (Karoubi C) where
  rightDual P :=
    { rightDual := ⟨P.Xᘁ, P.pᘁ, by rw [← comp_rightAdjointMate, P.idem]⟩
      exact := @karoubiExactPairing C _ _ P ⟨P.Xᘁ, P.pᘁ, _⟩ HasRightDual.exact
        (coevaluation_comp_rightAdjointMate P.p).symm (rightAdjointMate_comp_evaluation P.p).symm }

/-- An idempotent completion of a left rigid category is left rigid. -/
@[instance_reducible]
def karoubiLeftRigidCategory [LeftRigidCategory C] : LeftRigidCategory (Karoubi C) where
  leftDual P :=
    { leftDual := ⟨(ᘁP.X : C), (ᘁP.p), by rw [← comp_leftAdjointMate, P.idem]⟩
      exact := @karoubiExactPairing C _ _ ⟨(ᘁP.X : C), (ᘁP.p), _⟩ P HasLeftDual.exact
        (coevaluation_comp_leftAdjointMate P.p) (leftAdjointMate_comp_evaluation P.p) }

/-- An idempotent completion of a rigid category is rigid. -/
@[instance_reducible]
def karoubiRigidCategory [RigidCategory C] : RigidCategory (Karoubi C) where
  toRightRigidCategory := karoubiRightRigidCategory C
  toLeftRigidCategory := karoubiLeftRigidCategory C

variable {C}

attribute [local instance] karoubiRightRigidCategory

/-- The mate of a morphism of an idempotent completion is its mate in the category. -/
@[simp]
theorem karoubi_rightAdjointMate_f [RightRigidCategory C] {P Q : Karoubi C} (f : P ⟶ Q) :
    (fᘁ).f = (f.f)ᘁ := by
  have hg : (fᘁ).f ▷ P.X ≫ ε_ P.X P.Xᘁ = (f.f)ᘁ ▷ P.X ≫ ε_ P.X P.Xᘁ := by
    have h : (((fᘁ).f ⊗ₘ P.p) ≫ (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ) =
        (Q.pᘁ ⊗ₘ f.f) ≫ (Q.pᘁ ⊗ₘ Q.p) ≫ ε_ Q.X Q.Xᘁ :=
      congrArg Karoubi.Hom.f (rightAdjointMate_comp_evaluation (C := Karoubi C) f)
    have hq : Q.pᘁ ≫ Q.pᘁ = Q.pᘁ := by rw [← comp_rightAdjointMate, Q.idem]
    have hg₁ : (fᘁ).f ≫ P.pᘁ = (fᘁ).f := Karoubi.comp_p (rightAdjointMate f)
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hq, P.idem,
      Karoubi.comp_p f, hg₁, tensorHom_def, tensorHom_def, Category.assoc, Category.assoc,
      ← rightAdjointMate_comp_evaluation P.p, ← rightAdjointMate_comp_evaluation f.f,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hg₁, ← comp_rightAdjointMate,
      Karoubi.comp_p f] at h
    exact h
  have h := congrArg (tensorRightHomEquiv _ P.X P.Xᘁ _) hg
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at h
  exact (cancel_mono _).1 h

end Rigid

section Braided

/-- An idempotent completion of a braided category is braided. -/
@[instance_reducible]
def karoubiBraidedCategory [BraidedCategory C] : BraidedCategory (Karoubi C) where
  braiding P Q :=
    { hom := ⟨(P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom, by
        change (P.p ⊗ₘ Q.p) ≫ ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (Q.p ⊗ₘ P.p) = _
        simp⟩
      inv := ⟨(Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv, by
        change (Q.p ⊗ₘ P.p) ≫ ((Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv) ≫ (P.p ⊗ₘ Q.p) = _
        rw [← cancel_mono (β_ P.X Q.X).hom]
        simp⟩
      hom_inv_id := Karoubi.hom_ext _ _ <| by
        change ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv = P.p ⊗ₘ Q.p
        simp
      inv_hom_id := Karoubi.hom_ext _ _ <| by
        change ((Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv) ≫ (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom = Q.p ⊗ₘ P.p
        simp }
  braiding_naturality_right P {Q R} f := Karoubi.hom_ext _ _ <| by
    change (P.p ⊗ₘ f.f) ≫ (P.p ⊗ₘ R.p) ≫ (β_ P.X R.X).hom =
      ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (f.f ⊗ₘ P.p)
    simp
  braiding_naturality_left {P Q} f R := Karoubi.hom_ext _ _ <| by
    change (f.f ⊗ₘ R.p) ≫ (Q.p ⊗ₘ R.p) ≫ (β_ Q.X R.X).hom =
      ((P.p ⊗ₘ R.p) ≫ (β_ P.X R.X).hom) ≫ (R.p ⊗ₘ f.f)
    simp
  hexagon_forward P Q R := Karoubi.hom_ext _ _ <| by
    change (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ _ _ _).hom) ≫
        ((P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (β_ P.X (Q.X ⊗ R.X)).hom) ≫
          (((Q.p ⊗ₘ R.p) ⊗ₘ P.p) ≫ (α_ _ _ _).hom) =
      (((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ⊗ₘ R.p) ≫
        (((Q.p ⊗ₘ P.p) ⊗ₘ R.p) ≫ (α_ _ _ _).hom) ≫ (Q.p ⊗ₘ (P.p ⊗ₘ R.p) ≫ (β_ P.X R.X).hom)
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft_assoc,
      BraidedCategory.braiding_naturality, associator_naturality_assoc,
      associator_inv_naturality_assoc, associator_naturality,
      ← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom,
      tensorHom_comp_tensorHom, Karoubi.idem,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  hexagon_reverse P Q R := Karoubi.hom_ext _ _ <| by
    change ((P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ _ _ _).inv) ≫
        (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (β_ (P.X ⊗ Q.X) R.X).hom) ≫
          ((R.p ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ (α_ _ _ _).inv) =
      (P.p ⊗ₘ (Q.p ⊗ₘ R.p) ≫ (β_ Q.X R.X).hom) ≫
        ((P.p ⊗ₘ (R.p ⊗ₘ Q.p)) ≫ (α_ _ _ _).inv) ≫ (((P.p ⊗ₘ R.p) ≫ (β_ P.X R.X).hom) ⊗ₘ Q.p)
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft_assoc,
      BraidedCategory.braiding_naturality, associator_naturality_assoc,
      associator_inv_naturality_assoc, associator_inv_naturality,
      ← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom,
      tensorHom_comp_tensorHom, Karoubi.idem,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

attribute [local instance] karoubiBraidedCategory karoubiRightRigidCategory

/-- An idempotent completion of a ribbon category is a ribbon category. -/
@[instance_reducible]
def karoubiRibbonCategory [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] :
    RibbonCategory (Karoubi C) where
  twist P :=
    { hom := ⟨(RibbonCategory.twist P.X).hom ≫ P.p, by
        simp [RibbonCategory.twist_naturality_assoc]⟩
      inv := ⟨(RibbonCategory.twist P.X).inv ≫ P.p, by
        rw [← cancel_epi (RibbonCategory.twist P.X).hom]
        simp [← RibbonCategory.twist_naturality_assoc]⟩
      hom_inv_id := Karoubi.hom_ext _ _ <| by
        change ((RibbonCategory.twist P.X).hom ≫ P.p) ≫ (RibbonCategory.twist P.X).inv ≫ P.p = P.p
        simp [← RibbonCategory.twist_naturality_assoc]
      inv_hom_id := Karoubi.hom_ext _ _ <| by
        change ((RibbonCategory.twist P.X).inv ≫ P.p) ≫ (RibbonCategory.twist P.X).hom ≫ P.p = P.p
        simp [RibbonCategory.twist_naturality_assoc] }
  twist_naturality {P Q} f := Karoubi.hom_ext _ _ <| by
    change f.f ≫ (RibbonCategory.twist Q.X).hom ≫ Q.p =
      ((RibbonCategory.twist P.X).hom ≫ P.p) ≫ f.f
    simp [RibbonCategory.twist_naturality_assoc]
  twist_tensor P Q := Karoubi.hom_ext _ _ <| by
    change (RibbonCategory.twist (P.X ⊗ Q.X)).hom ≫ (P.p ⊗ₘ Q.p) =
      ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ ((Q.p ⊗ₘ P.p) ≫ (β_ Q.X P.X).hom) ≫
        (((RibbonCategory.twist P.X).hom ≫ P.p) ⊗ₘ ((RibbonCategory.twist Q.X).hom ≫ Q.p))
    rw [RibbonCategory.twist_tensor]
    simp [RibbonCategory.twist_naturality_assoc]
  twist_rightDual P := Karoubi.hom_ext _ _ <| by
    rw [karoubi_rightAdjointMate_f]
    change (RibbonCategory.twist P.Xᘁ).hom ≫ P.pᘁ = ((RibbonCategory.twist P.X).hom ≫ P.p)ᘁ
    rw [comp_rightAdjointMate, ← RibbonCategory.twist_rightDual,
      RibbonCategory.twist_naturality]

attribute [local instance] toKaroubiMonoidal

/-- The embedding of a braided category in its idempotent completion is braided. -/
@[instance_reducible]
def toKaroubiBraided [BraidedCategory C] : (toKaroubi C).Braided where
  braided X Y := Karoubi.hom_ext _ _ <| by
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (β_ X Y).hom) ≫ 𝟙 (Y ⊗ X)
    simp

end Braided

end Canon
