import Canon.Lyubashenko.Proofs.Contraction.AbsorbIntegral
import Canon.Lyubashenko.Proofs.Contraction.KinkValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding
import Mathlib.CategoryTheory.Linear.Basic

/-!
# A kinked circle round an object

The circle of colour `U` with one kink round an object `A` is, as a family in `U`, a form on the
coend beside `A`. At an element that absorbs a parallel strand it is the value of the kinked
circle times the twist of `A` of the opposite sign: the circle is blown down.

## Main definitions

* `Lyubashenko.Bichrome.circleBody`: two crossings and the kink.

## Main results

* `Lyubashenko.Bichrome.exists_kinkedCircleForm`: the form and its value at an absorbing element.
* `Lyubashenko.Bichrome.exists_kinkedCircleForm_integral`: for a two-sided integral.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Canon Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction (kinkMap)

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- A strand `U` passes `A` twice and gets a kink of the same sign. -/
def circleBody (o : Bool) (A U : C) : A ⊗ U ⟶ A ⊗ U :=
  overUnder A U o ≫ overUnder U A o ≫ A ◁ kinkMap o U

/-- The twist of a product with that of the first factor taken off is the body of the circle. -/
theorem kinkMap_whiskerRight_comp_kinkMap (o : Bool) (A U : C) :
    kinkMap (!o) A ▷ U ≫ kinkMap o (A ⊗ U) = circleBody o A U := by
  cases o
  · simp only [circleBody, kinkMap, Bool.not_false, cond_true, cond_false]
    rw [← cancel_epi ((twist A).inv ▷ U), inv_hom_whiskerRight_assoc,
      ← cancel_mono (twist (A ⊗ U)).hom, Iso.inv_hom_id, twist_tensor]
    simp only [Category.assoc, MonoidalCategory.tensorHom_def]
    rw [← BraidedCategory.braiding_inv_naturality_left_assoc,
      ← BraidedCategory.braiding_inv_naturality_right_assoc]
    simp [whisker_exchange_assoc]
  · simp only [circleBody, kinkMap, Bool.not_true, cond_true, cond_false]
    rw [twist_tensor, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc, MonoidalCategory.tensorHom_def]
    simp

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- The twisted leg followed by the form of a kinked circle is the kinked twisted evaluation. -/
theorem twistedLeg_comp_form (o : Bool) {g : F ⟶ 𝟙_ C}
    (hg : ∀ X : C, j X ≫ g = (Xᘁ : C) ◁ kinkMap o X ≫ ε_ X (Xᘁ : C)) (X : C) :
    (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X ≫ g =
      kinkMap o X ▷ (Xᘁ : C) ≫ leftEvaluation X := by
  rw [hg, ← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    leftEvaluation, ← comp_whiskerRight_assoc]
  congr 2
  cases o <;> simp [kinkMap]

/-- **A kinked circle round an object is blown down.** If putting `α` in for a strand inside a
strand of colour `A` leaves a maximum, then the kinked circle round `A` is a form on the coend
beside `A`, and at `α` it is a multiple of the twist of `A` of the opposite sign. -/
theorem exists_kinkedCircleForm {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (o : Bool) (A : C) {α : 𝟙_ C ⟶ F}
    (hΨ : ∃ Ψ : A ⊗ (F ⊗ (Aᘁ : C)) ⟶ F,
      (∀ U : C, A ◁ (((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ▷ (Aᘁ : C)) ≫ Ψ =
        𝟙 _ ⊗≫ (A ⊗ U) ◁ (rightDualTensorIso A U).inv ≫
          (twist (A ⊗ U)).hom ▷ ((A ⊗ U : C)ᘁ : C) ≫ (β_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C)).hom ≫
            j (A ⊗ U)) ∧
      A ◁ ((λ_ (Aᘁ : C)).inv ≫ α ▷ (Aᘁ : C)) ≫ Ψ = leftEvaluation A ≫ α)
    {g : F ⟶ 𝟙_ C} (hg : ∀ X : C, j X ≫ g = (Xᘁ : C) ◁ kinkMap o X ≫ ε_ X (Xᘁ : C)) {δ : k}
    (hα : α ≫ g = δ • 𝟙 (𝟙_ C)) :
    ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = δ • ((ρ_ A).hom ≫ kinkMap (!o) A) := by
  obtain ⟨Ψ, hΨU, hΨα⟩ := hΨ
  obtain ⟨t, ht⟩ : ∃ t : A ⟶ A, t = kinkMap (!o) A := ⟨_, rfl⟩
  have hz : A ◁ leftCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫ leftEvaluation A ▷ A =
      (ρ_ A).hom ≫ (λ_ A).inv := by
    have h := @coevaluation_evaluation C _ _ (Aᘁ : C) A (leftExactPairing A)
    rwa [leftExactPairing_evaluation, leftExactPairing_coevaluation] at h
  refine ⟨t ▷ F ⊗≫ (A ⊗ F) ◁ leftCoevaluation A ⊗≫ (Ψ ≫ g) ▷ A ⊗≫ 𝟙 A, fun U => ?_, ?_⟩
  · obtain ⟨L, hL⟩ : ∃ L, (twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U = L := ⟨_, rfl⟩
    have hR : A ◁ (L ▷ (Aᘁ : C)) ≫ Ψ ≫ g = 𝟙 _ ⊗≫ kinkMap o (A ⊗ U) ▷ ((Uᘁ : C) ⊗ (Aᘁ : C)) ⊗≫
        A ◁ leftEvaluation U ▷ (Aᘁ : C) ⊗≫ leftEvaluation A := by
      subst hL
      calc _ = 𝟙 _ ⊗≫ ((A ⊗ U) ◁ (rightDualTensorIso A U).inv ≫
            (twist (A ⊗ U)).hom ▷ ((A ⊗ U : C)ᘁ : C) ≫ (β_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C)).hom ≫
              j (A ⊗ U) ≫ g) := by
            rw [reassoc_of% hΨU U]
            monoidal
        _ = 𝟙 _ ⊗≫ kinkMap o (A ⊗ U) ▷ ((Uᘁ : C) ⊗ (Aᘁ : C)) ≫
            (twist (A ⊗ U)).hom ▷ ((Uᘁ : C) ⊗ (Aᘁ : C)) ≫
              (β_ (A ⊗ U) ((Uᘁ : C) ⊗ (Aᘁ : C))).hom ≫
                (rightDualTensorIso A U).inv ▷ (A ⊗ U) ≫ ε_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C) := by
            rw [twistedLeg_comp_form o hg, whisker_exchange_assoc, leftEvaluation,
              whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc]
        _ = _ := by
            rw [Contraction.rightDualTensorIso_inv_whiskerRight_evaluation,
              tensor_twistedEvaluation (twist_tensor A U)]
            rw [leftEvaluation, leftEvaluation]
            monoidal
    rw [pivotalEvaluation_eq_leftEvaluation, hL]
    calc _ = (A ◁ L ≫ t ▷ F) ⊗≫ (A ⊗ F) ◁ leftCoevaluation A ⊗≫ (Ψ ≫ g) ▷ A ⊗≫ 𝟙 A := by
          monoidal
      _ = t ▷ (U ⊗ (Uᘁ : C)) ⊗≫ ((A ◁ L) ▷ 𝟙_ C ≫ (A ⊗ F) ◁ leftCoevaluation A) ⊗≫
          (Ψ ≫ g) ▷ A ⊗≫ 𝟙 A := by
          rw [whisker_exchange]
          monoidal
      _ = t ▷ (U ⊗ (Uᘁ : C)) ⊗≫ (A ⊗ (U ⊗ (Uᘁ : C))) ◁ leftCoevaluation A ⊗≫
          (A ◁ (L ▷ (Aᘁ : C)) ≫ Ψ ≫ g) ▷ A ⊗≫ 𝟙 A := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (t ▷ U ≫ kinkMap o (A ⊗ U)) ▷ (Uᘁ : C) ⊗≫ A ◁ leftEvaluation U ⊗≫
          (A ◁ leftCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫ leftEvaluation A ▷ A) ⊗≫ 𝟙 A := by
          rw [hR]
          calc _ = t ▷ (U ⊗ (Uᘁ : C)) ⊗≫ ((A ⊗ (U ⊗ (Uᘁ : C))) ◁ leftCoevaluation A ≫
                (𝟙 _ ⊗≫ kinkMap o (A ⊗ U) ▷ (Uᘁ : C) ⊗≫ A ◁ leftEvaluation U) ▷
                  ((Aᘁ : C) ⊗ A)) ⊗≫ leftEvaluation A ▷ A ⊗≫ 𝟙 A := by monoidal
            _ = _ := by
              rw [whisker_exchange]
              monoidal
      _ = _ := by
          rw [hz, ht, kinkMap_whiskerRight_comp_kinkMap]
          monoidal
  · calc _ = (A ◁ α ≫ t ▷ F) ⊗≫ (A ⊗ F) ◁ leftCoevaluation A ⊗≫ (Ψ ≫ g) ▷ A ⊗≫ 𝟙 A := by
          monoidal
      _ = t ▷ 𝟙_ C ⊗≫ ((A ◁ α) ▷ 𝟙_ C ≫ (A ⊗ F) ◁ leftCoevaluation A) ⊗≫ (Ψ ≫ g) ▷ A ⊗≫
          𝟙 A := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ t ⊗≫ A ◁ leftCoevaluation A ⊗≫
          (A ◁ ((λ_ (Aᘁ : C)).inv ≫ α ▷ (Aᘁ : C)) ≫ Ψ ≫ g) ▷ A ⊗≫ 𝟙 A := by
          rw [← whisker_exchange]
          monoidal
      _ = δ • (𝟙 _ ⊗≫ t ⊗≫ (A ◁ leftCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫
          leftEvaluation A ▷ A) ⊗≫ 𝟙 A) := by
          rw [reassoc_of% hΨα, hα, Linear.comp_smul, Category.comp_id,
            MonoidalLinear.smul_whiskerRight]
          simp [monoidalComp, MonoidalCoherence.iso]
      _ = _ := by
          rw [hz, ht]
          congr 1
          monoidal

end Lyubashenko.Bichrome

namespace Lyubashenko.Bichrome

universe w' v' u'

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The circle with a kink round an object, at a two-sided integral fixed by the antipode. -/
theorem exists_kinkedCircleForm_integral {k : Type w'} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hθ : IsRibbon θ) (hi : IsDualCoend (𝟭 C) F i)
    {γ : F ⟶ F} (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hi m) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
    (hΛ : IsTwoSidedIntegral m ε Λ) (hΛγ : Λ ≫ γ = Λ) :
    letI := toOtherRibbonCategory θ hθ
    ∀ (o : Bool) (A : C) {g : F ⟶ 𝟙_ C},
      (∀ X : C, toRightCoendLeg i X ≫ g = (Xᘁ : C) ◁ kinkMap o X ≫ ε_ X (Xᘁ : C)) →
      ∀ {δ : k}, Λ ≫ g = δ • 𝟙 (𝟙_ C) →
        ∃ Φ : A ⊗ F ⟶ A,
          (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ toRightCoendLeg i U) ≫
              Φ = (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫
                (α_ A U (Uᘁ : C)).hom ≫ A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
          A ◁ Λ ≫ Φ = δ • ((ρ_ A).hom ≫ kinkMap (!o) A) := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨d, hd, hl⟩ := Contraction.exists_turningIso hθ hi hγ he
  exact fun o A g hg δ hδ =>
    exists_kinkedCircleForm o A (Contraction.exists_absorber hi hd hl hm he hΛ hΛγ A) hg hδ

end Lyubashenko.Bichrome
