import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.LegTwist
import Canon.Lemmas.TensorCat.DualCoendFunctor

/-!
# Operators on the inner strands of the coend

On a leg `X ⊗ X∨` of the coend `F` the ribbon twists of neighbouring strands leave the first strand
alone. So those of nested or disjoint groups of strands commute.

## Main definitions

* `StatementNotions.ActsInside i φ ψ`: on the legs `φ` leaves the first strand alone and acts by `ψ`
  on the rest.

## Main results

* `StatementNotions.ActsInside.tailTwist_comm`, `StatementNotions.ActsInside.joinTwist_comm`
-/

universe v u

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i}
  {T : F ⟶ F} {Y Z : C}

/-- On each leg `X ⊗ X∨` the endomorphism `φ` of `F ⊗ Y` is `ψ X` on `X∨ ⊗ Y`. -/
def ActsInside (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (φ : F ⊗ Y ⟶ F ⊗ Y)
    (ψ : ∀ X : C, (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) : Prop :=
  ∀ X : C, i X ▷ Y ≫ φ = (α_ X (ᘁX : C) Y).hom ≫ X ◁ ψ X ≫ (α_ X (ᘁX : C) Y).inv ≫ i X ▷ Y

theorem ActsInside.comm (hF : IsDualCoend (𝟭 C) F i) {φ φ' : F ⊗ Y ⟶ F ⊗ Y}
    {ψ ψ' : ∀ X : C, (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y} (h : ActsInside i φ ψ)
    (h' : ActsInside i φ' ψ') (hψ : ∀ X, ψ X ≫ ψ' X = ψ' X ≫ ψ X) : φ ≫ φ' = φ' ≫ φ := by
  refine (hF.whiskerRight Y).hom_ext fun X => ?_
  change i X ▷ Y ≫ φ ≫ φ' = i X ▷ Y ≫ φ' ≫ φ
  rw [reassoc_of% h X, h' X, reassoc_of% h' X, h X]
  simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hψ]

/-- The twist of the coend. -/
theorem actsInside_twist (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T) (Y : C) :
    ActsInside i (T ▷ Y) fun X => (θ.hom.app (ᘁX : C) : (ᘁX : C) ⟶ (ᘁX : C)) ▷ Y := fun X => by
  rw [← comp_whiskerRight, leg_comp_twist hθ hT]
  simp

omit [BraidedCategory C] in
/-- An endomorphism of what follows the leg. -/
theorem actsInside_whiskerLeft (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (g : Y ⟶ Y) :
    ActsInside i (F ◁ g) fun X => (ᘁX : C) ◁ g := fun X => by
  rw [← whisker_exchange]
  simp

/-- The twist of the second strand with all that follows it commutes with whatever leaves the first
strand alone. -/
theorem ActsInside.tailTwist_comm (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T)
    {r : F ⊗ Y ⟶ F ⊗ Y} (hr : IsRightMonodromy (𝟭 C) F i Y r) {φ : F ⊗ Y ⟶ F ⊗ Y}
    {ψ : ∀ X : C, (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y} (h : ActsInside i φ ψ) :
    φ ≫ (T ⊗ₘ θ.hom.app Y) ≫ r = ((T ⊗ₘ θ.hom.app Y) ≫ r) ≫ φ :=
  h.comm hF (leg_comp_tailTwist hθ hT hr) fun X => θ.hom.naturality (ψ X)

omit [BraidedCategory C] in
/-- The twist of an object with the first strand of a leg. -/
theorem exists_headTwist (θ : 𝟭 C ≅ 𝟭 C) (hF : IsDualCoend (𝟭 C) F i) (B : C) :
    ∃ j : B ⊗ F ⟶ B ⊗ F, ∀ X : C, B ◁ i X ≫ j = ((α_ B X (ᘁX : C)).inv ≫
      θ.hom.app (B ⊗ X) ▷ (ᘁX : C) ≫ (α_ B X (ᘁX : C)).hom) ≫ B ◁ i X := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  refine ((hF.whiskerLeft B).existsUnique_endo (fun X Y => (α_ B X (ᘁY : C)).inv ≫
    t (B ⊗ X) ▷ (ᘁY : C) ≫ (α_ B X (ᘁY : C)).hom) (fun X Y f => ?_) fun X Y f => ?_).exists.imp
      fun j hj X => (hj X).trans (by subst ht; rfl)
  · change B ◁ (f ▷ (ᘁY : C)) ≫ _ = _ ≫ B ◁ (f ▷ (ᘁY : C))
    have h := congrArg (· ▷ (ᘁY : C)) (hn (B ◁ f))
    simp only [comp_whiskerRight] at h
    rw [associator_inv_naturality_middle_assoc, reassoc_of% h, associator_naturality_middle]
    simp only [Category.assoc]
  · change B ◁ (X ◁ (ᘁf)) ≫ _ = _ ≫ B ◁ (X ◁ (ᘁf))
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
    simp only [Category.assoc]

/-- The twist of the inner strands of two legs, followed by another object. -/
theorem exists_actsInside_joinTwist (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T)
    {Ω : F ⊗ F ⟶ F ⊗ F} (hΩ : IsCoendMonodromy (𝟭 C) F i Ω) :
    ∃ j : ∀ B : C, B ⊗ F ⟶ B ⊗ F,
      (∀ B X : C, B ◁ i X ≫ j B = ((α_ B X (ᘁX : C)).inv ≫
        θ.hom.app (B ⊗ X) ▷ (ᘁX : C) ≫ (α_ B X (ᘁX : C)).hom) ≫ B ◁ i X) ∧
      ∀ Z : C, ActsInside i ((α_ F F Z).inv ≫ (Ω ≫ (T ⊗ₘ T)) ▷ Z ≫ (α_ F F Z).hom) fun X =>
        (α_ (ᘁX : C) F Z).inv ≫ j (ᘁX : C) ▷ Z ≫ (α_ (ᘁX : C) F Z).hom := by
  choose j hj using exists_headTwist θ hF
  refine ⟨j, hj, fun Z X => ?_⟩
  have h1 : i X ▷ F ≫ Ω ≫ (T ⊗ₘ T) =
      (α_ X (ᘁX : C) F).hom ≫ X ◁ j (ᘁX : C) ≫ (α_ X (ᘁX : C) F).inv ≫ i X ▷ F := by
    refine (hF.whiskerLeft (X ⊗ (ᘁX : C))).hom_ext fun Y => ?_
    change (X ⊗ (ᘁX : C)) ◁ i Y ≫ i X ▷ F ≫ _ = (X ⊗ (ᘁX : C)) ◁ i Y ≫ _
    have h2 := legs_comp_joinTwist hθ hT hΩ X Y
    rw [MonoidalCategory.tensorHom_def', Category.assoc] at h2
    rw [h2, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hj]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc]
  have h3 := congrArg (fun f => (α_ (X ⊗ (ᘁX : C)) F Z).inv ≫ f ▷ Z ≫ (α_ F F Z).hom) h1
  simp only [comp_whiskerRight, Category.assoc] at h3 ⊢
  rw [associator_inv_naturality_left_assoc, h3]
  monoidal

/-- The twist of the inner strands of two legs commutes with the twist of the first leg and with
whatever leaves the first strand of the second leg alone. -/
theorem ActsInside.joinTwist_comm (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T)
    {Ω : F ⊗ F ⟶ F ⊗ F} (hΩ : IsCoendMonodromy (𝟭 C) F i Ω) {g : F ⊗ Z ⟶ F ⊗ Z}
    {ψ : ∀ X : C, (ᘁX : C) ⊗ Z ⟶ (ᘁX : C) ⊗ Z} (h : ActsInside i g ψ) :
    F ◁ g ≫ (α_ F F Z).inv ≫ (Ω ≫ (T ⊗ₘ T)) ▷ Z ≫ (α_ F F Z).hom =
      ((α_ F F Z).inv ≫ (Ω ≫ (T ⊗ₘ T)) ▷ Z ≫ (α_ F F Z).hom) ≫ F ◁ g := by
  obtain ⟨j, hj, h1⟩ := exists_actsInside_joinTwist hθ hT hΩ
  refine (actsInside_whiskerLeft i g).comm hF (h1 Z) fun X => ?_
  refine ((hF.whiskerRight Z).comp_of_adjunction
    (tensorLeftAdjunction (ᘁ(ᘁX) : C) (ᘁX : C))).hom_ext fun Y => ?_
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have h2 : (ᘁX : C) ◁ i Y ≫ j (ᘁX : C) = ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
      t ((ᘁX : C) ⊗ Y) ▷ (ᘁY : C) ≫ (α_ (ᘁX : C) Y (ᘁY : C)).hom) ≫ (ᘁX : C) ◁ i Y := by
    subst ht; exact hj _ Y
  have h3 : (ᘁX : C) ◁ (i Y ▷ Z) ≫ (α_ (ᘁX : C) F Z).inv ≫ j (ᘁX : C) ▷ Z =
      𝟙 _ ⊗≫ t ((ᘁX : C) ⊗ Y) ▷ ((ᘁY : C) ⊗ Z) ⊗≫ ((ᘁX : C) ◁ i Y) ▷ Z := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h2]
    monoidal
  have h4 : ((ᘁX : C) ◁ i Y) ▷ Z ≫ (α_ (ᘁX : C) F Z).hom ≫ (ᘁX : C) ◁ g =
      𝟙 _ ⊗≫ ((ᘁX : C) ⊗ Y) ◁ ψ Y ⊗≫ (ᘁX : C) ◁ (i Y ▷ Z) := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, h Y]
    monoidal
  change (ᘁX : C) ◁ (i Y ▷ Z) ≫ (ᘁX : C) ◁ g ≫ _ = (ᘁX : C) ◁ (i Y ▷ Z) ≫ _ ≫ (ᘁX : C) ◁ g
  calc _ = 𝟙 _ ⊗≫ (((ᘁX : C) ⊗ Y) ◁ ψ Y ≫ t ((ᘁX : C) ⊗ Y) ▷ ((ᘁY : C) ⊗ Z)) ⊗≫
        (ᘁX : C) ◁ (i Y ▷ Z) := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, h Y]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% h3]
        monoidal
    _ = (𝟙 _ ⊗≫ t ((ᘁX : C) ⊗ Y) ▷ ((ᘁY : C) ⊗ Z) ⊗≫ ((ᘁX : C) ◁ i Y) ▷ Z) ≫
        (α_ (ᘁX : C) F Z).hom ≫ (ᘁX : C) ◁ g := by
        rw [whisker_exchange]
        simp only [monoidalComp, Category.assoc]
        rw [h4]
        monoidal
    _ = _ := by
        rw [← h3]
        simp only [Category.assoc]

/-- The twist of the inner strands of two legs commutes with the twist of the first leg. -/
theorem joinTwist_comm_twist (hθ : IsRibbon θ) (hT : IsCoendTwist θ hF T) {Ω : F ⊗ F ⟶ F ⊗ F}
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω) (Z : C) :
    T ▷ (F ⊗ Z) ≫ (α_ F F Z).inv ≫ (Ω ≫ (T ⊗ₘ T)) ▷ Z ≫ (α_ F F Z).hom =
      ((α_ F F Z).inv ≫ (Ω ≫ (T ⊗ₘ T)) ▷ Z ≫ (α_ F F Z).hom) ≫ T ▷ (F ⊗ Z) := by
  obtain ⟨j, hj, h1⟩ := exists_actsInside_joinTwist hθ hT hΩ
  refine (actsInside_twist hθ hT _).comm hF (h1 Z) fun X => ?_
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  have h2 : t (ᘁX : C) ▷ F ≫ j (ᘁX : C) = j (ᘁX : C) ≫ t (ᘁX : C) ▷ F := by
    refine (hF.whiskerLeft (ᘁX : C)).hom_ext fun Y => ?_
    have h3 : (ᘁX : C) ◁ i Y ≫ j (ᘁX : C) = ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        t ((ᘁX : C) ⊗ Y) ▷ (ᘁY : C) ≫ (α_ (ᘁX : C) Y (ᘁY : C)).hom) ≫ (ᘁX : C) ◁ i Y := by
      subst ht; exact hj _ Y
    have h4 := congrArg (· ▷ (ᘁY : C)) (hn (t (ᘁX : C) ▷ Y))
    simp only [comp_whiskerRight] at h4
    change (ᘁX : C) ◁ i Y ≫ t (ᘁX : C) ▷ F ≫ _ = (ᘁX : C) ◁ i Y ≫ _ ≫ t (ᘁX : C) ▷ F
    rw [whisker_exchange_assoc, h3, reassoc_of% h3, whisker_exchange]
    simp only [Category.assoc, associator_inv_naturality_left_assoc, reassoc_of% h4,
      associator_naturality_left_assoc]
  suffices t (ᘁX : C) ▷ (F ⊗ Z) ≫ (α_ (ᘁX : C) F Z).inv ≫ j (ᘁX : C) ▷ Z ≫
      (α_ (ᘁX : C) F Z).hom = ((α_ (ᘁX : C) F Z).inv ≫ j (ᘁX : C) ▷ Z ≫
        (α_ (ᘁX : C) F Z).hom) ≫ t (ᘁX : C) ▷ (F ⊗ Z) by subst ht; exact this
  have h5 := congrArg (· ▷ Z) h2
  simp only [comp_whiskerRight] at h5
  simp only [Category.assoc, associator_inv_naturality_left_assoc, reassoc_of% h5,
    associator_naturality_left]

end StatementNotions
