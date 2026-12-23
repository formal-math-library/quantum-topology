/-
Objects with a unital multiplication whose unit does not split are not ambidextrous.
-/
import Canon.ModifiedTrace

/-!
# Partial traces of an object with a unital multiplication

Let `J` be an object of a braided monoidal category with duals, with a morphism
`m : J ⊗ J ⟶ J` that has a right unit `ι : 𝟙 ⟶ J`, and let `f` be the endomorphism
`m ≫ (ρ_ J).inv ≫ J ◁ ι` of `J ⊗ J`. For every automorphism `θ` of the identity functor the
right partial trace of `f` is an automorphism of `J`, while the left partial trace of `f`
factors through `ι`. So the two partial traces of `f` differ unless `ι` is a split epimorphism:
this is how a simple object fails to be ambidextrous.

## Main results

* `ModifiedTrace.rightPartialTrace_comp_whiskerLeft_unit`: the right partial trace of `f`.
* `ModifiedTrace.exists_leftPartialTrace_comp_whiskerLeft_unit`: the left partial trace of `f`
  factors through `ι`.
* `ModifiedTrace.leftPartialTrace_ne_rightPartialTrace_of_unit`: they differ when `ι` is not a
  split epimorphism.
-/

universe v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

omit [BraidedCategory C] in
/-- A morphism `ι : 𝟙 ⟶ J` is recovered from the functional `J^* ⟶ 𝟙` that evaluates at it. -/
theorem coevaluation_comp_whiskerLeft_evaluation_at {J : C} (ι : 𝟙_ C ⟶ J) :
    η_ J Jᘁ ≫ J ◁ ((ρ_ Jᘁ).inv ≫ Jᘁ ◁ ι ≫ ε_ J Jᘁ) ≫ (ρ_ J).hom = ι := by
  have h1 : η_ J Jᘁ ≫ J ◁ (ρ_ Jᘁ).inv ≫ J ◁ Jᘁ ◁ ι =
      (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ι ≫ η_ J Jᘁ ▷ J ≫ (α_ J Jᘁ J).hom := by
    rw [whisker_exchange_assoc, associator_naturality_right, ← rightUnitor_inv_naturality_assoc]
    simp
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h1, ExactPairing.evaluation_coevaluation_assoc]
  simp [unitors_equal]

/-- The braiding followed by the evaluation, composed with a morphism `ι : 𝟙 ⟶ J`, is the
functional that evaluates at `ι`. -/
theorem unit_whiskerRight_comp_braiding_comp_evaluation {J : C} (ι : 𝟙_ C ⟶ J) :
    (λ_ Jᘁ).inv ≫ ι ▷ Jᘁ ≫ (β_ J Jᘁ).hom ≫ ε_ J Jᘁ = (ρ_ Jᘁ).inv ≫ Jᘁ ◁ ι ≫ ε_ J Jᘁ := by
  rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
  simp

/-- The evaluation on the other side composed with a morphism `ι : 𝟙 ⟶ J` is the functional
that evaluates at `ι` followed by `θ_J`. -/
theorem unit_whiskerRight_comp_twistedEvaluation (θ : 𝟭 C ≅ 𝟭 C) {J : C} (ι : 𝟙_ C ⟶ J) :
    (λ_ Jᘁ).inv ≫ ι ▷ Jᘁ ≫ twistedEvaluation θ J =
      (ρ_ Jᘁ).inv ≫ Jᘁ ◁ (ι ≫ θ.hom.app J) ≫ ε_ J Jᘁ := by
  rw [twistedEvaluation, ← comp_whiskerRight_assoc]
  exact unit_whiskerRight_comp_braiding_comp_evaluation (ι ≫ θ.hom.app J)

/-- The right partial trace of `m ≫ (ρ_ J).inv ≫ J ◁ ι`, for a morphism `m : J ⊗ J ⟶ J` with
right unit `ι : 𝟙 ⟶ J`, is the twist of the unit object acting on `J`. -/
theorem rightPartialTrace_comp_whiskerLeft_unit (θ : 𝟭 C ≅ 𝟭 C) {J : C} (ι : 𝟙_ C ⟶ J)
    (m : J ⊗ J ⟶ J) (hm : J ◁ ι ≫ m = (ρ_ J).hom) :
    rightPartialTrace θ J (m ≫ (ρ_ J).inv ≫ J ◁ ι) =
      (ρ_ J).inv ≫ J ◁ θ.hom.app (𝟙_ C) ≫ (ρ_ J).hom := by
  have hθ : ι ≫ θ.hom.app J = θ.hom.app (𝟙_ C) ≫ ι := θ.hom.naturality ι
  have h1 : (m ≫ (ρ_ J).inv ≫ J ◁ ι) ▷ Jᘁ ≫ (α_ J J Jᘁ).hom ≫ J ◁ twistedEvaluation θ J =
      (J ⊗ J) ◁ ((ρ_ Jᘁ).inv ≫ Jᘁ ◁ (ι ≫ θ.hom.app J) ≫ ε_ J Jᘁ) ≫ m ▷ 𝟙_ C := by
    rw [← unit_whiskerRight_comp_twistedEvaluation, whisker_exchange]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [associator_naturality_middle_assoc]
    simp
  have h2 : J ◁ η_ J Jᘁ ≫
      J ◁ J ◁ ((ρ_ Jᘁ).inv ≫ Jᘁ ◁ (ι ≫ θ.hom.app J) ≫ ε_ J Jᘁ) ≫ J ◁ (ρ_ J).hom =
      J ◁ θ.hom.app (𝟙_ C) ≫ J ◁ ι := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      coevaluation_comp_whiskerLeft_evaluation_at, hθ, MonoidalCategory.whiskerLeft_comp]
  have h3 : (α_ J J (𝟙_ C)).inv ≫ m ▷ 𝟙_ C ≫ (ρ_ J).hom = J ◁ (ρ_ J).hom ≫ m := by
    rw [rightUnitor_naturality]
    simp
  rw [rightPartialTrace, reassoc_of% h1, ← associator_inv_naturality_right_assoc, h3,
    reassoc_of% h2, hm]

/-- The left partial trace of `m ≫ (ρ_ J).inv ≫ J ◁ ι` factors through `ι : 𝟙 ⟶ J`. -/
theorem exists_leftPartialTrace_comp_whiskerLeft_unit (θ : 𝟭 C ≅ 𝟭 C) {J : C} (ι : 𝟙_ C ⟶ J)
    (m : J ⊗ J ⟶ J) :
    ∃ φ : J ⟶ 𝟙_ C, leftPartialTrace θ J (m ≫ (ρ_ J).inv ≫ J ◁ ι) = φ ≫ ι := by
  refine ⟨(λ_ J).inv ≫ twistedCoevaluation θ J ▷ J ≫ (α_ Jᘁ J J).hom ≫ Jᘁ ◁ m ≫
    Jᘁ ◁ (ρ_ J).inv ≫ (α_ Jᘁ J (𝟙_ C)).inv ≫ ε_ J Jᘁ ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom, ?_⟩
  have h1 : Jᘁ ◁ J ◁ ι ≫ (α_ Jᘁ J J).inv ≫ ε_ J Jᘁ ▷ J ≫ (λ_ J).hom =
      (α_ Jᘁ J (𝟙_ C)).inv ≫ ε_ J Jᘁ ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ ι := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [leftPartialTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc, h1]

/-- An object `J` with a morphism `m : J ⊗ J ⟶ J` that has a right unit `ι : 𝟙 ⟶ J` which is
not a split epimorphism has an endomorphism of `J ⊗ J` whose two partial traces differ: the
right one is an isomorphism and the left one factors through `ι`. -/
theorem leftPartialTrace_ne_rightPartialTrace_of_unit (θ : 𝟭 C ≅ 𝟭 C) {J : C} (ι : 𝟙_ C ⟶ J)
    (m : J ⊗ J ⟶ J) (hm : J ◁ ι ≫ m = (ρ_ J).hom) (hι : ∀ ψ : J ⟶ 𝟙_ C, ψ ≫ ι ≠ 𝟙 J) :
    leftPartialTrace θ J (m ≫ (ρ_ J).inv ≫ J ◁ ι) ≠
      rightPartialTrace θ J (m ≫ (ρ_ J).inv ≫ J ◁ ι) := by
  obtain ⟨φ, hφ⟩ := exists_leftPartialTrace_comp_whiskerLeft_unit θ ι m
  rw [hφ, rightPartialTrace_comp_whiskerLeft_unit θ ι m hm]
  intro h
  refine hι (((ρ_ J).inv ≫ J ◁ θ.inv.app (𝟙_ C) ≫ (ρ_ J).hom) ≫ φ) ?_
  rw [Category.assoc, h]
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

end ModifiedTrace
