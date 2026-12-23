import Canon.Lemmas.TensorCat.FactorizableUnimodular
import Canon.Lemmas.TensorCat.StrandTwist
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.TensorCat.CoendMonodromy
import Canon.TensorCat.CoendTwist

/-!
# The twist of neighbouring strands on the legs of the coend

In a ribbon category with the coend `F = ∫ X ⊗ X∨` the twist and the monodromies of the coend are,
on the legs, ribbon twists of neighbouring strands: of the second strand of a leg together with all
that follows it, and of the two inner strands of two legs.

## Main results

* `StatementNotions.isCoendTwist_iff`
* `StatementNotions.leg_comp_tailTwist`, `StatementNotions.legs_comp_joinTwist`
* `StatementNotions.twist_eq_id_of_tailTwist_eq`
-/

universe v u

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i} {T : F ⟶ F}

/-- The twist of the coend may be taken on the second strand of a leg. -/
theorem leg_comp_twist (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T) (X : C) :
    i X ≫ T = X ◁ (θ.hom.app (ᘁX : C) : (ᘁX : C) ⟶ (ᘁX : C)) ≫ i X := by
  have h := (hT X).trans (hF.1 (θ.hom.app X))
  rwa [hθ.leftAdjointMate_app] at h

/-- **The twist of the coend on either strand.**  For a ribbon twist the endomorphism of the coend
that the twist of the first strand induces is the one that the twist of the second strand does. -/
theorem isCoendTwist_iff (hθ : IsRibbon θ) :
    IsCoendTwist θ hF T ↔
      ∀ X : C, i X ≫ T = X ◁ (θ.hom.app (ᘁX : C) : (ᘁX : C) ⟶ (ᘁX : C)) ≫ i X := by
  refine ⟨fun hT => leg_comp_twist hθ hT, fun hT X => ?_⟩
  have h := hF.1 (θ.hom.app X)
  rw [hθ.leftAdjointMate_app] at h
  exact (hT X).trans h.symm

/-- The twist of a product is the twist of both factors followed by the double braiding. -/
theorem twist_tensor_eq (hθ : IsRibbon θ) {t : ∀ X : C, X ⟶ X} (ht : t = fun X => θ.hom.app X)
    (X Y : C) : t (X ⊗ Y) = (X ◁ t Y ≫ t X ▷ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  have h : t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y) := by
    subst ht; exact hθ.1 X Y
  rw [h, MonoidalCategory.tensorHom_def', Category.assoc, doubleBraiding_naturality_left,
    reassoc_of% doubleBraiding_naturality_snd X (t Y)]

/-- **The twist of the second strand of a leg with all that follows it.** -/
theorem leg_comp_tailTwist (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T) {Y : C}
    {r : F ⊗ Y ⟶ F ⊗ Y} (hr : IsRightMonodromy (𝟭 C) F i Y r) (X : C) :
    i X ▷ Y ≫ (T ⊗ₘ θ.hom.app Y) ≫ r =
      (α_ X (ᘁX : C) Y).hom ≫ X ◁ θ.hom.app ((ᘁX : C) ⊗ Y) ≫ (α_ X (ᘁX : C) Y).inv ≫ i X ▷ Y := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have h1 : i X ≫ T = X ◁ t (ᘁX : C) ≫ i X := by subst ht; exact leg_comp_twist hθ hT X
  have h5 : i X ▷ Y ≫ r = ((α_ X (ᘁX : C) Y).hom ≫
      X ◁ ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ≫ (α_ X (ᘁX : C) Y).inv) ≫ i X ▷ Y :=
    (hr.2 X).trans (by simp [onTensor])
  suffices i X ▷ Y ≫ (T ⊗ₘ t Y) ≫ r = (α_ X (ᘁX : C) Y).hom ≫ X ◁ t ((ᘁX : C) ⊗ Y) ≫
      (α_ X (ᘁX : C) Y).inv ≫ i X ▷ Y by subst ht; exact this
  have h6 : i X ▷ Y ≫ (T ⊗ₘ t Y) = ((X ⊗ (ᘁX : C)) ◁ t Y ≫ (X ◁ t (ᘁX : C)) ▷ Y) ≫ i X ▷ Y := by
    rw [MonoidalCategory.tensorHom_def', ← whisker_exchange_assoc, ← comp_whiskerRight, h1,
      comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h6, h5, twist_tensor_eq hθ ht]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **The twist of the two inner strands of two legs.** -/
theorem legs_comp_joinTwist (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T) {Ω : F ⊗ F ⟶ F ⊗ F}
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ Ω ≫ (T ⊗ₘ T) =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        θ.hom.app ((ᘁX : C) ⊗ Y) ▷ (ᘁY : C) ≫ (α_ (ᘁX : C) Y (ᘁY : C)).hom) ≫
          (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y) := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have h1 : i X ≫ T = X ◁ t (ᘁX : C) ≫ i X := by subst ht; exact leg_comp_twist hθ hT X
  have h2 : i Y ≫ T = t Y ▷ (ᘁY : C) ≫ i Y := by subst ht; exact hT Y
  have h3 : (i X ⊗ₘ i Y) ≫ (T ⊗ₘ T) =
      ((X ◁ t (ᘁX : C)) ⊗ₘ (t Y ▷ (ᘁY : C))) ≫ (i X ⊗ₘ i Y) := by
    rw [tensorHom_comp_tensorHom, h1, h2, ← tensorHom_comp_tensorHom]
  have h4 : (i X ⊗ₘ i Y) ≫ Ω = (𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C)
      ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) := by
    refine (hΩ.2.2 X Y).trans ?_
    congr 1
    simp only [onTensor, Functor.id_map, Functor.id_obj, Functor.LaxMonoidal.id_μ,
      Functor.OplaxMonoidal.id_δ, Category.id_comp, Category.comp_id]
    monoidal
  suffices (i X ⊗ₘ i Y) ≫ Ω ≫ (T ⊗ₘ T) =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        t ((ᘁX : C) ⊗ Y) ▷ (ᘁY : C) ≫ (α_ (ᘁX : C) Y (ᘁY : C)).hom) ≫
          (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y) by subst ht; exact this
  have h5 : t ((ᘁX : C) ⊗ Y) =
      (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom ≫ (t (ᘁX : C) ⊗ₘ t Y) := by
    subst ht; exact hθ.1 _ _
  rw [reassoc_of% h4, h3, h5]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The twist of a leg with all that follows it differs from the twist of the leg alone, unless the
twist of what follows is trivial. -/
theorem twist_eq_id_of_tailTwist_eq (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T) {ε : F ⟶ 𝟙_ C}
    (hε : IsCoendCounit (𝟭 C) F i ε) {Y : C} {r : F ⊗ Y ⟶ F ⊗ Y}
    (hr : IsRightMonodromy (𝟭 C) F i Y r) (h : (T ⊗ₘ θ.hom.app Y) ≫ r = T ▷ Y) :
    θ.hom.app Y = 𝟙 Y := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hn : ∀ {X Z : C} (f : X ⟶ Z), f ≫ t Z = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let a : 𝟙_ C ⟶ (ᘁ(𝟙_ C) : C) := η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom
  let c : 𝟙_ C ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) := a ≫ (λ_ _).inv
  have hc : c ≫ i (𝟙_ C) ≫ ε = 𝟙 _ := by
    have he : i (𝟙_ C) ≫ ε = ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) := by simpa using hε.2 (𝟙_ C)
    calc _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
          rw [he]; simp only [c, a, unitors_equal]; monoidal
      _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation]; simp
  have h1 : i (𝟙_ C) ≫ T = i (𝟙_ C) := by
    have h2 : i (𝟙_ C) ≫ T = t (𝟙_ C) ▷ (ᘁ(𝟙_ C) : C) ≫ i (𝟙_ C) := by subst ht; exact hT _
    have h3 : t (𝟙_ C) = 𝟙 _ := ht ▸ hθ.1.app_tensorUnit
    rw [h2, h3, id_whiskerRight, Category.id_comp]
  have h4 : i (𝟙_ C) ▷ Y ≫ T ▷ Y = (α_ _ _ Y).hom ≫ 𝟙_ C ◁ t ((ᘁ(𝟙_ C) : C) ⊗ Y) ≫
      (α_ _ _ Y).inv ≫ i (𝟙_ C) ▷ Y := by
    rw [← h]
    subst ht
    exact leg_comp_tailTwist hθ hT hr _
  rw [← comp_whiskerRight, h1] at h4
  have h5 := congrArg (fun f => (λ_ Y).inv ≫ c ▷ Y ≫ f ≫ ε ▷ Y ≫ (λ_ Y).hom) h4
  have h6 : (λ_ Y).inv ≫ c ▷ Y ≫ i (𝟙_ C) ▷ Y ≫ ε ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hc]
    simp
  have h7 : (λ_ Y).inv ≫ c ▷ Y ≫ (α_ _ _ Y).hom ≫ 𝟙_ C ◁ t ((ᘁ(𝟙_ C) : C) ⊗ Y) ≫ (α_ _ _ Y).inv =
      t Y ≫ (λ_ Y).inv ≫ c ▷ Y := by
    have h8 := hn ((λ_ Y).inv ≫ a ▷ Y)
    have h9 : c ▷ Y ≫ (α_ _ _ Y).hom = a ▷ Y ≫ (λ_ _).inv := by simp only [c]; monoidal
    rw [reassoc_of% h9, ← leftUnitor_inv_naturality_assoc (t ((ᘁ(𝟙_ C) : C) ⊗ Y))]
    simp only [Category.assoc] at h8
    rw [reassoc_of% h8, ← reassoc_of% h9, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc] at h5
  rw [h6] at h5
  have h10 := congrArg (· ≫ i (𝟙_ C) ▷ Y ≫ ε ▷ Y ≫ (λ_ Y).hom) h7
  simp only [Category.assoc] at h10
  rw [h6, Category.comp_id] at h10
  exact (congrFun ht Y).symm.trans (h5.trans h10).symm

end StatementNotions
