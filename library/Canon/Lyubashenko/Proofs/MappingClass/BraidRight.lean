/-
The braid relation of the twist of a second strand with the loop along the leg.
-/
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.Lyubashenko.Proofs.MappingClass.BraidLeft
import Canon.Lyubashenko.Proofs.MappingClass.LoopSlideRight

/-!
# The braid relation on the right

The mirror image of the braid relation, for the twist of the second strand of a leg with an object
on its right.

## Main results

* `Lyubashenko.MappingClass.exists_monodromy_right`: the monodromy of a second strand with an
  object.
* `Lyubashenko.MappingClass.kink_right`: the loop of framing `-1` round an object on the right.
* `Lyubashenko.MappingClass.braid_right`: the braid relation.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} (H : HasStrandTwists θ i)

/-- The suffix twist on a leg, as a morphism. -/
theorem leg_suffixTwist (W X : C) :
    i X ▷ W ≫ (suffixTwist H W).1.asHom =
      𝟙 _ ⊗≫ X ◁ (twistUnit θ ((ᘁX : C) ⊗ W)).1.asHom ⊗≫ i X ▷ W := by
  have h : ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) ≫ (suffixTwist H W).1.asHom =
      X ◁ (twistUnit θ ((ᘁX : C) ⊗ W)).1.asHom ≫ (α_ X (ᘁX : C) W).inv ≫ i X ▷ W :=
    intertwines_suffixTwist H W X
  rw [← cancel_epi (α_ X (ᘁX : C) W).inv, ← Category.assoc, h]
  simp [monoidalComp]

/-- The inverse suffix twist on a leg, as a morphism. -/
theorem leg_suffixTwist_inv (W X : C) :
    i X ▷ W ≫ ((suffixTwist H W)⁻¹).1.asHom =
      𝟙 _ ⊗≫ X ◁ ((twistUnit θ ((ᘁX : C) ⊗ W))⁻¹).1.asHom ⊗≫ i X ▷ W := by
  have h : ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) ≫ ((suffixTwist H W)⁻¹).1.asHom =
      X ◁ ((twistUnit θ ((ᘁX : C) ⊗ W))⁻¹).1.asHom ≫ (α_ X (ᘁX : C) W).inv ≫ i X ▷ W :=
    (intertwines_suffixTwist H W X).inv
  rw [← cancel_epi (α_ X (ᘁX : C) W).inv, ← Category.assoc, h]
  simp [monoidalComp]

variable [BraidedCategory C] (hθ : IsRibbon θ)

include hθ in
/-- The evaluation takes the twist of an object to that of its dual. -/
theorem twistUnit_evaluation (X : C) :
    (twistUnit θ X).1.asHom ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X =
      X ◁ (twistUnit θ (ᘁX : C)).1.asHom ≫ ε_ (ᘁX : C) X :=
  hθ.app_whiskerRight_comp_evaluation (ᘁX : C) X

include hθ in
/-- The evaluation takes the inverse twist of an object to that of its dual. -/
theorem twistUnit_inv_evaluation (X : C) :
    ((twistUnit θ X)⁻¹).1.asHom ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X =
      X ◁ ((twistUnit θ (ᘁX : C))⁻¹).1.asHom ≫ ε_ (ᘁX : C) X := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ≅ X, t = fun X => isoOfUnit (twistUnit θ X) := ⟨_, rfl⟩
  have h : (t X).hom ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = X ◁ (t (ᘁX : C)).hom ≫ ε_ (ᘁX : C) X := by
    subst ht; exact twistUnit_evaluation hθ X
  have : (t X).inv ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = X ◁ (t (ᘁX : C)).inv ≫ ε_ (ᘁX : C) X := by
    rw [← cancel_epi ((t X).hom ▷ (ᘁX : C)), hom_inv_whiskerRight_assoc,
      ← whisker_exchange_assoc, h, whiskerLeft_inv_hom_assoc]
  subst ht; exact this

variable {N : F ≅ F} (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)

include hθ hN in
/-- The twist of `F` acts on the second strand of a leg as on the first. -/
theorem leg_twist_dual (hi : IsLegFamily i) (X : C) :
    i X ≫ N.hom = X ◁ (twistUnit θ (ᘁX : C)).1.asHom ≫ i X := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hmate : (ᘁ(t X)) = t (ᘁX : C) := by subst ht; exact hθ.leftAdjointMate_app X
  rw [show (twistUnit θ (ᘁX : C)).1.asHom = t (ᘁX : C) by rw [ht]; rfl, ← hmate,
    ← hi.dinatural, ht]
  exact hN X

include H hθ hN in
/-- The twist of the second strand with `W` is made of their monodromy and of their twists, which
commute with it. -/
theorem exists_monodromy_right (W : C) :
    ∃ R : F ⊗ W ≅ F ⊗ W,
      (∀ X : C, i X ▷ W ≫ R.hom =
        𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ⊗≫ i X ▷ W) ∧
      (suffixTwist H W).1.asHom = R.hom ≫ F ◁ (twistUnit θ W).1.asHom ≫ N.hom ▷ W ∧
      F ◁ (twistUnit θ W).1.asHom ≫ R.hom = R.hom ≫ F ◁ (twistUnit θ W).1.asHom ∧
      N.hom ▷ W ≫ R.hom = R.hom ≫ N.hom ▷ W := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ≅ X, t = fun X => isoOfUnit (twistUnit θ X) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : F ⊗ W ≅ F ⊗ W, D = isoOfUnit (suffixTwist H W) := ⟨_, rfl⟩
  have hN0 : ∀ X : C, i X ≫ N.hom = X ◁ (t (ᘁX : C)).hom ≫ i X := fun X => by
    rw [ht]; exact leg_twist_dual hθ hN H.toIsLegFamily X
  have hN0' : ∀ X : C, i X ≫ N.inv = X ◁ (t (ᘁX : C)).inv ≫ i X := fun X => by
    rw [← cancel_epi (X ◁ (t (ᘁX : C)).hom), ← reassoc_of% hN0 X, whiskerLeft_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have ht2 : ∀ X Y : C, (t (X ⊗ Y)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((t X).hom ⊗ₘ (t Y).hom) :=
    fun X Y => by subst ht; exact hθ.1 X Y
  have hDleg : ∀ X : C, i X ▷ W ≫ D.hom =
      𝟙 _ ⊗≫ X ◁ (t ((ᘁX : C) ⊗ W)).hom ⊗≫ i X ▷ W := fun X => by
    subst ht hD; exact leg_suffixTwist H W X
  rw [show (suffixTwist H W).1.asHom = D.hom by rw [hD]; rfl,
    show (twistUnit θ W).1.asHom = (t W).hom by rw [ht]; rfl]
  obtain ⟨R, hRD⟩ : ∃ R : F ⊗ W ≅ F ⊗ W, R.hom = D.hom ≫ F ◁ (t W).inv ≫ N.inv ▷ W :=
    ⟨D ≪≫ whiskerLeftIso F (t W).symm ≪≫ whiskerRightIso N.symm W, rfl⟩
  have hR : ∀ X : C, i X ▷ W ≫ R.hom =
      𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ⊗≫ i X ▷ W := fun X => by
    calc _ = 𝟙 _ ⊗≫ X ◁ (t ((ᘁX : C) ⊗ W)).hom ⊗≫ (i X ▷ W ≫ F ◁ (t W).inv) ≫ N.inv ▷ W := by
          rw [hRD, reassoc_of% hDleg X]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((t ((ᘁX : C) ⊗ W)).hom ≫ (ᘁX : C) ◁ (t W).inv) ⊗≫ (i X ≫ N.inv) ▷ W := by
          rw [← whisker_exchange]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((t ((ᘁX : C) ⊗ W)).hom ≫ (ᘁX : C) ◁ (t W).inv ≫
            (t (ᘁX : C)).inv ▷ W) ⊗≫ i X ▷ W := by
          rw [hN0']; simp only [monoidalComp]; monoidal
      _ = _ := by
          rw [ht2, MonoidalCategory.tensorHom_def]; simp
  have hnat : ∀ (f : ∀ X : C, X ⊗ W ⟶ X ⊗ W) (g : F ⊗ W ⟶ F ⊗ W),
      (∀ X : C, i X ▷ W ≫ g = 𝟙 _ ⊗≫ X ◁ f (ᘁX : C) ⊗≫ i X ▷ W) →
      (∀ X : C, f X ≫ (β_ X W).hom ≫ (β_ W X).hom = ((β_ X W).hom ≫ (β_ W X).hom) ≫ f X) →
      g ≫ R.hom = R.hom ≫ g := fun f g hg hf => H.right_hom_ext fun X => by
    calc _ = 𝟙 _ ⊗≫ X ◁ f (ᘁX : C) ⊗≫ (i X ▷ W ≫ R.hom) := by
          rw [reassoc_of% hg X]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (f (ᘁX : C) ≫ (β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ⊗≫ i X ▷ W := by
          rw [hR]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ⊗≫ (i X ▷ W ≫ g) := by
          rw [hf, hg]; simp only [monoidalComp]; monoidal
      _ = _ := by rw [reassoc_of% hR X]; simp only [monoidalComp]; monoidal
  refine ⟨R, hR, ?_, hnat (fun X => X ◁ (t W).hom) _ (fun X => ?_) fun X => ?_,
    hnat (fun X => (t X).hom ▷ W) _ (fun X => ?_) fun X => ?_⟩
  · rw [hRD, Category.assoc, Category.assoc, ← whisker_exchange_assoc]; simp
  · rw [← whisker_exchange]; simp only [monoidalComp]; monoidal
  · simp
  · rw [← comp_whiskerRight, hN0]; simp only [monoidalComp]; monoidal
  · simp

variable {m : F ⊗ F ⟶ F} (hm : IsLegMul i m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : (λ_ F).inv ≫ Λ ▷ F ≫ m = e ≫ Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))

include hθ hm hN' he hΛ hd in
/-- The loop of framing `-1` round an object on the right is the object. -/
theorem kink_right (W : C) :
    (λ_ W).inv ≫ Λ ▷ W ≫ ((suffixTwist H W)⁻¹).1.asHom ≫ e ▷ W ≫ (λ_ W).hom = 𝟙 W := by
  suffices hZY : ∀ Y : C, (λ_ (ᘁY : C)).inv ≫ Λ ▷ (ᘁY : C) ≫
      ((suffixTwist H (ᘁY : C))⁻¹).1.asHom ≫ e ▷ (ᘁY : C) ≫ (λ_ (ᘁY : C)).hom =
        𝟙 (ᘁY : C) by
    let : HasLeftDual (Wᘁ : C) := LeftRigidCategory.leftDual _
    let Z : C := @HasLeftDual.leftDual C _ _ (Wᘁ : C) (LeftRigidCategory.leftDual _)
    let f : W ≅ Z :=
      leftDualIso (X₁ := W) (X₂ := Z) (Y := (Wᘁ : C)) HasRightDual.exact
        (LeftRigidCategory.leftDual (Wᘁ : C)).exact
    have hZ : (λ_ Z).inv ≫ Λ ▷ Z ≫ ((suffixTwist H Z)⁻¹).1.asHom ≫ e ▷ Z ≫ (λ_ Z).hom = 𝟙 Z :=
      hZY (Wᘁ : C)
    have hf : F ◁ f.hom ≫ ((suffixTwist H Z)⁻¹).1.asHom =
        ((suffixTwist H W)⁻¹).1.asHom ≫ F ◁ f.hom :=
      (intertwines_suffixTwist_whiskerLeft H f.hom).inv
    calc _ = (λ_ W).inv ≫ Λ ▷ W ≫ (((suffixTwist H W)⁻¹).1.asHom ≫ F ◁ f.hom) ≫
          e ▷ Z ≫ (λ_ Z).hom ≫ f.inv := by
          rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
            Iso.hom_inv_id, Category.comp_id]
      _ = f.hom ≫ ((λ_ Z).inv ≫ Λ ▷ Z ≫ ((suffixTwist H Z)⁻¹).1.asHom ≫ e ▷ Z ≫
            (λ_ Z).hom) ≫ f.inv := by
          rw [← hf]
          simp only [Category.assoc]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      _ = _ := by rw [hZ, Category.id_comp, Iso.hom_inv_id]
  intro Y
  set Z : C := (ᘁY : C)
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.inv.app X := ⟨_, rfl⟩
  have htn : ∀ {X X' : C} (f : X ⟶ X'), f ≫ t X' = t X ≫ f := fun f => by
    subst ht; exact θ.inv.naturality f
  obtain ⟨R, hR⟩ : ∃ R : F ⊗ Z ⟶ F ⊗ Z, R = ((suffixTwist H Z)⁻¹).1.asHom := ⟨_, rfl⟩
  rw [← hR]
  have hRleg : ∀ A : C, i A ▷ Z ≫ R =
      𝟙 _ ⊗≫ A ◁ t ((ᘁA : C) ⊗ Z) ⊗≫ i A ▷ Z := fun A => by
    subst ht hR; exact leg_suffixTwist_inv H Z A
  have hN'' : ∀ A : C, i A ≫ N.inv = t A ▷ (ᘁA : C) ≫ i A := fun A => by
    rw [ht]; exact hN' A
  have hev : ∀ A : C, t A ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A = A ◁ t (ᘁA : C) ≫ ε_ (ᘁA : C) A := by
    subst ht; exact twistUnit_inv_evaluation hθ
  have key : F ◁ i Y ≫ m ≫ N.inv ≫ e =
      𝟙 _ ⊗≫ (β_ F Y).hom ▷ Z ⊗≫ Y ◁ (R ≫ e ▷ Z ≫ (λ_ Z).hom) ≫ ε_ Z Y := by
    refine H.right_hom_ext fun A => ?_
    set P := A ⊗ (ᘁA : C)
    calc i A ▷ (Y ⊗ Z) ≫ F ◁ i Y ≫ m ≫ N.inv ≫ e
        = (i A ⊗ₘ i Y) ≫ m ≫ N.inv ≫ e := by
          rw [MonoidalCategory.tensorHom_def]; simp only [Category.assoc, Z]
      _ = 𝟙 _ ⊗≫ (β_ P Y).hom ▷ Z ⊗≫ ((Y ⊗ A) ◁ (leftDualTensorIso Y A).inv) ≫
            ((Y ⊗ A) ◁ t (ᘁ(Y ⊗ A) : C) ≫ ε_ (ᘁ(Y ⊗ A) : C) (Y ⊗ A)) := by
          rw [reassoc_of% hm.right A Y, reassoc_of% hN'' (Y ⊗ A), he, hev, dualCoendBraidML]
          simp only [monoidalComp, Z, P]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ P Y).hom ▷ Z ⊗≫ (Y ⊗ A) ◁ t ((ᘁA : C) ⊗ Z) ≫
            ((Y ⊗ A) ◁ (leftDualTensorIso Y A).inv ≫ ε_ (ᘁ(Y ⊗ A) : C) (Y ⊗ A)) := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, htn,
            MonoidalCategory.whiskerLeft_comp_assoc]
      _ = 𝟙 _ ⊗≫ (β_ P Y).hom ▷ Z ⊗≫
            Y ◁ (𝟙 (P ⊗ Z) ⊗≫ A ◁ t ((ᘁA : C) ⊗ Z) ⊗≫ (i A ≫ e) ▷ Z ≫ (λ_ Z).hom) ≫
            ε_ Z Y := by
          rw [leftDualTensorIso_inv_comp_evaluation, he]
          simp only [monoidalComp, Z, P]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ P Y).hom ▷ Z ⊗≫ Y ◁ (i A ▷ Z ≫ R ≫ e ▷ Z ≫ (λ_ Z).hom) ≫ ε_ Z Y := by
          rw [reassoc_of% hRleg A]
          simp only [monoidalComp, comp_whiskerRight, Category.assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ ((β_ P Y).hom ≫ Y ◁ i A) ▷ Z ⊗≫ Y ◁ (R ≫ e ▷ Z ≫ (λ_ Z).hom) ≫ ε_ Z Y := by
          monoidal
      _ = _ := by
          rw [← braiding_naturality_left]
          simp only [monoidalComp, Z, P]
          monoidal
  apply hom_ext_whiskerLeft_comp_evaluation
  calc _ = (λ_ _).inv ≫ Λ ▷ (Y ⊗ Z) ≫
        (𝟙 _ ⊗≫ (β_ F Y).hom ▷ Z ⊗≫ Y ◁ (R ≫ e ▷ Z ≫ (λ_ Z).hom) ≫ ε_ Z Y) := by
        calc _ = 𝟙 _ ⊗≫ ((β_ (𝟙_ C) Y).hom ≫ Y ◁ Λ) ▷ Z ⊗≫
              Y ◁ (R ≫ e ▷ Z ≫ (λ_ Z).hom) ≫ ε_ Z Y := by
              rw [braiding_tensorUnit_left]
              simp only [monoidalComp, Z]
              monoidal
          _ = _ := by
              rw [← braiding_naturality_left]
              simp only [monoidalComp]
              monoidal
    _ = i Y ≫ ((λ_ F).inv ≫ Λ ▷ F ≫ m) ≫ N.inv ≫ e := by
        rw [← key, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = _ := by
        rw [hΛ, Category.assoc, hd, Category.comp_id, he, MonoidalCategory.whiskerLeft_id,
          Category.id_comp]

include hθ hm hN hN' he hΛ hd in
/-- **The braid relation on the right.** -/
theorem braid_right (W : C) :
    insert m (Λ ≫ N.inv) ▷ W ≫ (suffixTwist H W).1.asHom ≫ insert m (Λ ≫ N.inv) ▷ W =
      (suffixTwist H W).1.asHom ≫ insert m (Λ ≫ N.inv) ▷ W ≫ (suffixTwist H W).1.asHom := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have htn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  obtain ⟨D, hD⟩ : ∃ D : ∀ W : C, F ⊗ W ≅ F ⊗ W, D = fun W => isoOfUnit (suffixTwist H W) :=
    ⟨_, rfl⟩
  set b := insert m (Λ ≫ N.inv) with hb
  rw [show (suffixTwist H W).1.asHom = (D W).hom by rw [hD]; rfl]
  -- the slide on a single object
  have hW : ∀ W : C, ((λ_ W).inv ≫ (Λ ≫ N.inv) ▷ W ≫ (D W).hom) ≫ b ▷ W =
      t W ≫ (λ_ W).inv ≫ (Λ ≫ N.inv) ▷ W ≫ (D W).hom := fun W => by
    obtain ⟨R, hR, hDR, hRt, hRN⟩ := exists_monodromy_right H hθ hN W
    have hk := kink_right H hθ hN' hm he hΛ hd W
    rw [show ((suffixTwist H W)⁻¹).1.asHom = (D W).inv by rw [hD]; rfl] at hk
    rw [show (suffixTwist H W).1.asHom = (D W).hom by rw [hD]; rfl,
      show (twistUnit θ W).1.asHom = t W by rw [ht]; rfl] at hDR
    rw [show (twistUnit θ W).1.asHom = t W by rw [ht]; rfl] at hRt
    have hη : (λ_ W).inv ≫ (Λ ≫ N.inv) ▷ W ≫ (D W).hom =
        t W ≫ (λ_ W).inv ≫ Λ ▷ W ≫ R.hom := by
      rw [hDR, whisker_exchange, ← reassoc_of% hRN, comp_whiskerRight,
        Category.assoc, inv_hom_whiskerRight_assoc, ← hRt, ← whisker_exchange_assoc,
        leftUnitor_inv_naturality_assoc]
    have hkink : (λ_ W).inv ≫ (Λ ≫ N.inv) ▷ W ≫ R.inv ≫ e ▷ W ≫ (λ_ W).hom = t W := by
      have h : N.inv ▷ W ≫ R.inv = F ◁ t W ≫ (D W).inv := by
        rw [← cancel_mono (D W).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, hDR,
          Iso.inv_hom_id_assoc, whisker_exchange, inv_hom_whiskerRight_assoc, Category.comp_id]
      rw [comp_whiskerRight, Category.assoc, reassoc_of% h,
        ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, hk, Category.comp_id]
    rw [hη, Category.assoc, hb, loop_slide_right H.toIsLegFamily hm hR hΛ, hkink]
  -- the relation on the legs
  refine H.right_hom_ext fun X => ?_
  set V : C := (ᘁX : C)
  obtain ⟨κ, hκdef⟩ : ∃ κ : X ⊗ (F ⊗ (V ⊗ W)) ⟶ F ⊗ W,
      κ = 𝟙 _ ⊗≫ insertMap i m X ▷ W := ⟨_, rfl⟩
  have hleg : ∀ W A : C, i A ▷ W ≫ (D W).hom =
      𝟙 _ ⊗≫ A ◁ t ((ᘁA : C) ⊗ W) ⊗≫ i A ▷ W := fun W A => by
    subst ht hD; exact leg_suffixTwist H W A
  have hκ : κ ≫ (D W).hom = X ◁ (D (V ⊗ W)).hom ≫ κ := by
    apply (tensorLeftHomEquiv _ (ᘁX : C) X (F ⊗ W)).injective
    refine H.right_hom_ext fun A => ?_
    apply (tensorLeftHomEquiv _ (ᘁX : C) X (F ⊗ W)).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    calc _ = 𝟙 _ ⊗≫ ((X ◁ i A) ▷ V ≫ insertMap i m X) ▷ W ≫ (D W).hom := by
          simp only [hκdef, monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ (leftDualTensorIso X A).inv) ▷ W ≫
            (i (X ⊗ A) ▷ W ≫ (D W).hom) := by
          rw [leg_insertMap hm, nest]
          simp only [monoidalComp, comp_whiskerRight, Category.assoc, V]
          monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ((leftDualTensorIso X A).inv ▷ W ≫
            t ((ᘁ(X ⊗ A) : C) ⊗ W)) ⊗≫ i (X ⊗ A) ▷ W := by
          rw [hleg]; simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ((α_ (ᘁA : C) V W).hom ≫ t ((ᘁA : C) ⊗ (V ⊗ W))) ⊗≫
            ((X ⊗ A) ◁ (leftDualTensorIso X A).inv ≫ i (X ⊗ A)) ▷ W := by
          rw [htn, htn]; simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ t ((ᘁA : C) ⊗ (V ⊗ W)) ⊗≫
            ((X ◁ i A) ▷ V ≫ insertMap i m X) ▷ W := by
          rw [leg_insertMap hm, nest]
          simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (i A ▷ (V ⊗ W) ≫ (D (V ⊗ W)).hom) ≫ κ := by
          rw [hleg]; simp only [hκdef, monoidalComp, V]; monoidal
      _ = _ := by simp only [monoidalComp, V]; monoidal
  have hbe : i X ▷ W ≫ b ▷ W ≫ (D W).hom = 𝟙 _ ⊗≫ X ◁ ((λ_ (V ⊗ W)).inv ≫
      (Λ ≫ N.inv) ▷ (V ⊗ W) ≫ (D (V ⊗ W)).hom) ≫ κ := by
    calc _ = 𝟙 _ ⊗≫ X ◁ ((λ_ (V ⊗ W)).inv ≫ (Λ ≫ N.inv) ▷ (V ⊗ W)) ≫ (κ ≫ (D W).hom) := by
          rw [← comp_whiskerRight_assoc, hb, leg_insert H.toIsLegFamily hm]
          simp only [hκdef, monoidalComp, V]; monoidal
      _ = _ := by
          rw [hκ]; simp only [monoidalComp, V]; monoidal
  calc _ = 𝟙 _ ⊗≫ X ◁ ((λ_ (V ⊗ W)).inv ≫ (Λ ≫ N.inv) ▷ (V ⊗ W) ≫ (D (V ⊗ W)).hom) ≫
        (κ ≫ b ▷ W) := by
        rw [reassoc_of% hbe]; simp only [monoidalComp, V]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((λ_ (V ⊗ W)).inv ≫ (Λ ≫ N.inv) ▷ (V ⊗ W) ≫ (D (V ⊗ W)).hom) ≫
          b ▷ (V ⊗ W)) ≫ κ := by
        have : κ ≫ b ▷ W = X ◁ b ▷ (V ⊗ W) ≫ κ := by
          calc _ = 𝟙 _ ⊗≫ (insertMap i m X ≫ b) ▷ W := by
                simp only [hκdef, monoidalComp]; monoidal
            _ = _ := by
                rw [hb, insertMap_comp_insert H.toIsLegFamily hm]
                simp only [hκdef, monoidalComp, V]; monoidal
        rw [this]; simp only [monoidalComp, V]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ t (V ⊗ W) ⊗≫ (i X ▷ W ≫ b ▷ W ≫ (D W).hom) := by
        rw [hW, hbe]; simp only [monoidalComp, V]; monoidal
    _ = _ := by
        rw [reassoc_of% hleg W X]; simp only [monoidalComp, V]; monoidal

end Lyubashenko.MappingClass
