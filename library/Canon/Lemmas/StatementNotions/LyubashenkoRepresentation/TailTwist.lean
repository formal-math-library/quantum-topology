import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.TensorCat.CoendTwist

/-!
# The twist of a strand and of all that follows it

In a ribbon category with the coend `F = ∫ X ⊗ X∨` the twist of the second strand of `F` together
with an object `Y` is `R ∘ (T ⊗ θ)`, for the twist `T` and the right monodromy `R` of the coend.  On
the morphisms `𝟙 ⟶ F ⊗ Y` it acts as the twist of the first strand, which is `T`.

## Main results

* `StatementNotions.comp_tailTwist`
-/

universe v u

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

omit [BraidedCategory C] in
/-- On a morphism `𝟙 ⟶ L ⊗ Z` the twists of `L` and of `Z` agree. -/
private theorem comp_whiskerLeft_twist {t : ∀ X : C, X ⟶ X}
    (hn : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ t Y = t X ≫ f)
    (hr : ∀ X : C, rightAdjointMate (t X) = t (Xᘁ : C)) {L Z : C} (f : 𝟙_ C ⟶ L ⊗ Z) :
    f ≫ L ◁ t Z = f ≫ t L ▷ Z := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Lᘁ : C)) f
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hn,
    MonoidalCategory.whiskerLeft_comp, ← hr, coevaluation_comp_rightAdjointMate_assoc,
    whisker_exchange]

/-- The law on a morphism from the unit to one leg. -/
private theorem comp_leg_twist {t t' : ∀ X : C, X ⟶ X}
    (hn : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ t Y = t X ≫ f) (ht : ∀ X, t X ≫ t' X = 𝟙 X)
    (hr : ∀ X : C, rightAdjointMate (t X) = t (Xᘁ : C))
    (hl : ∀ X : C, leftAdjointMate (t X) = t (ᘁX : C))
    (h2 : ∀ X Y : C, t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y))
    (hi : ∀ ⦃A B : C⦄ (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A) {L Y : C}
    (f : 𝟙_ C ⟶ L ⊗ ((ᘁL : C) ⊗ Y)) :
    f ≫ t L ▷ _ ≫ L ◁ ((ᘁL : C) ◁ t Y ≫ (β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom) ≫
        (α_ L (ᘁL : C) Y).inv ≫ i L ▷ Y =
      f ≫ t L ▷ _ ≫ (α_ L (ᘁL : C) Y).inv ≫ i L ▷ Y := by
  have h3 : (ᘁL : C) ◁ t Y ≫ (β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom =
      t ((ᘁL : C) ⊗ Y) ≫ t' (ᘁL : C) ▷ Y := by
    rw [h2, MonoidalCategory.tensorHom_def', doubleBraiding_naturality_snd]
    simp only [Category.assoc, ← comp_whiskerRight, ht]
    simp
  have h4 : t L ▷ (ᘁL : C) ≫ L ◁ t' (ᘁL : C) ≫ i L = i L := by
    rw [← whisker_exchange_assoc, hi, hl, ← MonoidalCategory.whiskerLeft_comp_assoc, hn, ht]
    simp
  have h5 : t L ▷ ((ᘁL : C) ⊗ Y) ≫ L ◁ t' (ᘁL : C) ▷ Y ≫ (α_ L (ᘁL : C) Y).inv ≫ i L ▷ Y =
      (α_ L (ᘁL : C) Y).inv ≫ i L ▷ Y := by
    conv_rhs => rw [← h4]
    monoidal
  have h6 := comp_whiskerLeft_twist hn hr (f ≫ t L ▷ _)
  simp only [Category.assoc] at h6
  rw [h3, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h6, h5]

omit [BraidedCategory C] in
/-- The duals of the legs of the coend determine the morphisms `𝟙 ⟶ F ⊗ F∨`. -/
private theorem hom_ext_whiskerLeft_mate (hF : IsDualCoend (𝟭 C) F i)
    {a b : 𝟙_ C ⟶ F ⊗ (Fᘁ : C)}
    (h : ∀ M : C, a ≫ F ◁ rightAdjointMate (i M) = b ≫ F ◁ rightAdjointMate (i M)) : a = b := by
  have e : ∀ (c : 𝟙_ C ⟶ F ⊗ (Fᘁ : C)) (M : C), 𝟙_ C ◁ i M ≫ c ▷ F ≫ (α_ F (Fᘁ : C) F).hom ≫
      F ◁ ε_ F (Fᘁ : C) = (c ≫ F ◁ rightAdjointMate (i M)) ▷ _ ≫ (α_ F _ _).hom ≫
        F ◁ ε_ (M ⊗ (ᘁM : C)) ((M ⊗ (ᘁM : C))ᘁ : C) := fun c M => by
    rw [whisker_exchange_assoc, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, rightAdjointMate_comp_evaluation,
      associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
  have e' : a ▷ F ≫ (α_ F (Fᘁ : C) F).hom ≫ F ◁ ε_ F (Fᘁ : C) =
      b ▷ F ≫ (α_ F (Fᘁ : C) F).hom ≫ F ◁ ε_ F (Fᘁ : C) :=
    (hF.whiskerLeft (𝟙_ C)).hom_ext fun M =>
      (e a M).trans ((congrArg (fun f => f ▷ _ ≫ _) (h M)).trans (e b M).symm)
  apply (tensorRightHomEquiv (𝟙_ C) F (Fᘁ : C) F).symm.injective
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [reassoc_of% e']

/-- **The twist of a strand and of all that follows it.**  On the morphisms from the unit it is the
twist of the coend. -/
theorem comp_tailTwist (hθ : IsRibbon θ) {hF : IsDualCoend (𝟭 C) F i} {T : F ⟶ F}
    (hT : IsCoendTwist θ hF T) {Y : C} {r : F ⊗ Y ⟶ F ⊗ Y}
    (hr : IsRightMonodromy (𝟭 C) F i Y r) (v : 𝟙_ C ⟶ F ⊗ Y) :
    v ≫ (T ⊗ₘ θ.hom.app Y) ≫ r = v ≫ T ▷ Y := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : ∀ Z : C, F ⊗ Z ⟶ F ⊗ Z,
      (∀ Z, IsRightMonodromy (𝟭 C) F i Z (R Z)) ∧ R Y = r := by
    choose R hR using exists_rightMonodromyIso hF
    exact ⟨fun Z => (R Z).hom, hR, (hF.whiskerRight Y).hom_ext fun L =>
      ((hR Y).2 L).trans (hr.2 L).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.inv.app X := ⟨_, rfl⟩
  have hn : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun X Y f => by
    subst ht; exact θ.hom.naturality f
  have h1 : ∀ X, t X ≫ t' X = 𝟙 X := fun X => by subst ht ht'; exact θ.hom_inv_id_app X
  have hT' : ∀ L : C, i L ≫ T = t L ▷ (ᘁL : C) ≫ i L := fun L => by subst ht; exact hT L
  have hR' : ∀ L Y : C, i L ▷ Y ≫ R Y = ((α_ L (ᘁL : C) Y).hom ≫
      L ◁ ((β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom) ≫ (α_ L (ᘁL : C) Y).inv) ≫ i L ▷ Y :=
    fun L Y => ((hR Y).2 L).trans (by simp [onTensor])
  have hnat : ∀ {Y Z : C} (g : Y ⟶ Z), F ◁ g ≫ R Z = R Y ≫ F ◁ g := fun {Y Z} g =>
    (hF.whiskerRight Y).hom_ext fun L => by
      change i L ▷ Y ≫ F ◁ g ≫ R Z = i L ▷ Y ≫ R Y ≫ F ◁ g
      rw [← whisker_exchange_assoc, hR', reassoc_of% hR' L Y, ← whisker_exchange]
      simp only [Category.assoc]
      rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        doubleBraiding_naturality_snd, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc]
  have key : ∀ {Y Z : C} (w : 𝟙_ C ⟶ F ⊗ Y) (g : Y ⟶ Z),
      (w ≫ F ◁ g) ≫ (T ⊗ₘ t Z) ≫ R Z = (w ≫ (T ⊗ₘ t Y) ≫ R Y) ≫ F ◁ g := fun {Y Z} w g => by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hn,
      MonoidalCategory.whiskerLeft_comp_assoc, hnat]
  suffices h : η_ F (Fᘁ : C) ≫ (T ⊗ₘ t _) ≫ R _ = η_ F (Fᘁ : C) ≫ T ▷ _ by
    obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Fᘁ : C)) v
    subst ht
    rw [key, h]
    simp only [Category.assoc, whisker_exchange]
  refine hom_ext_whiskerLeft_mate hF fun M => ?_
  have h2 : ∀ X Y : C, t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y) := fun X Y => by
    subst ht; exact hθ.1 X Y
  have hr : ∀ X : C, rightAdjointMate (t X) = t (Xᘁ : C) := fun X => by subst ht; exact hθ.2 X
  have hl : ∀ X : C, leftAdjointMate (t X) = t (ᘁX : C) := fun X => by
    subst ht; exact hθ.leftAdjointMate_app X
  have h3 : ∀ {W : C} (f : 𝟙_ C ⟶ (M ⊗ (ᘁM : C)) ⊗ W),
      f ≫ i M ▷ W ≫ (T ⊗ₘ t W) ≫ R W = f ≫ i M ▷ W ≫ T ▷ W := fun {W} f => by
    have h4 := comp_leg_twist hn h1 hr hl h2 (fun _ _ f => hF.1 f) (f ≫ (α_ M (ᘁM : C) W).hom)
    have h5 : i M ▷ W ≫ T ▷ W = (α_ M (ᘁM : C) W).hom ≫ t M ▷ _ ≫ (α_ M (ᘁM : C) W).inv ≫
        i M ▷ W := by
      rw [← comp_whiskerRight, hT']
      monoidal
    simp only [Category.assoc] at h4
    rw [h5, ← h4, MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% h5,
      ← whisker_exchange_assoc, hR']
    simp only [Category.assoc, associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp]
  have h6 := coevaluation_comp_rightAdjointMate (i M)
  rw [← key, h6, Category.assoc, h3, Category.assoc, ← whisker_exchange, reassoc_of% h6]

end StatementNotions
