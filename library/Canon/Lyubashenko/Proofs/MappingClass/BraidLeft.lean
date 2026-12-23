/-
The braid relation of the twist of a first strand with the loop along the leg.
-/
import Canon.Lemmas.TensorCat.BraidingTranspose
import Canon.Lyubashenko.Proofs.MappingClass.LoopSlide
import Canon.Lyubashenko.Proofs.MappingClass.StrandTwists

/-!
# The braid relation

Let `e` be the twist of `U` with the first strand of a leg and `b` the insertion of the integral
twisted back, normalised so that its loop of framing `-1` is the identity. Then `ebe = beb`.

## Main results

* `Lyubashenko.MappingClass.exists_monodromy`: the monodromy of an object with a first strand.
* `Lyubashenko.MappingClass.kink`: the loop of framing `-1` round an object.
* `Lyubashenko.MappingClass.braid_left`: the braid relation.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F}

/-- A morphism into `Y` is determined by its pairing with the dual of `Y`. -/
theorem hom_ext_evaluation {X Y : C} {a b : X ⟶ Y}
    (h : a ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y = b ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y) : a = b := by
  have h1 : ∀ g : X ⟶ Y, g = (ρ_ X).inv ≫ X ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫
      (g ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y) ▷ Y ≫ (λ_ Y).hom := fun g => by
    rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
    simp
  rw [h1 a, h1 b, h]

variable {θ : 𝟭 C ≅ 𝟭 C} (H : HasStrandTwists θ i)

/-- The prefix twist on a leg, as a morphism. -/
theorem leg_prefixTwist (U X : C) :
    U ◁ i X ≫ (prefixTwist H U).1.asHom =
      𝟙 _ ⊗≫ (twistUnit θ (U ⊗ X)).1.asHom ▷ (ᘁX : C) ⊗≫ U ◁ i X := by
  have h : ((α_ U X (ᘁX : C)).hom ≫ U ◁ i X) ≫ (prefixTwist H U).1.asHom =
      (twistUnit θ (U ⊗ X)).1.asHom ▷ (ᘁX : C) ≫ (α_ U X (ᘁX : C)).hom ≫ U ◁ i X :=
    intertwines_prefixTwist H U X
  rw [← cancel_epi (α_ U X (ᘁX : C)).hom, ← Category.assoc, h]
  simp [monoidalComp]

/-- The inverse prefix twist on a leg, as a morphism. -/
theorem leg_prefixTwist_inv (U X : C) :
    U ◁ i X ≫ ((prefixTwist H U)⁻¹).1.asHom =
      𝟙 _ ⊗≫ ((twistUnit θ (U ⊗ X))⁻¹).1.asHom ▷ (ᘁX : C) ⊗≫ U ◁ i X := by
  have h : ((α_ U X (ᘁX : C)).hom ≫ U ◁ i X) ≫ ((prefixTwist H U)⁻¹).1.asHom =
      ((twistUnit θ (U ⊗ X))⁻¹).1.asHom ▷ (ᘁX : C) ≫ (α_ U X (ᘁX : C)).hom ≫ U ◁ i X :=
    (intertwines_prefixTwist H U).inv X
  rw [← cancel_epi (α_ U X (ᘁX : C)).hom, ← Category.assoc, h]
  simp [monoidalComp]

variable [BraidedCategory C] (hθ : IsRibbon θ) {N : F ≅ F}
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)

include H hθ hN hN' in
/-- The twist of `U` with the first strand is made of their monodromy and of their twists, which
commute with it. -/
theorem exists_monodromy (U : C) :
    ∃ L : U ⊗ F ≅ U ⊗ F,
      (∀ X : C, U ◁ i X ≫ L.hom =
        𝟙 _ ⊗≫ ((β_ U X).hom ≫ (β_ X U).hom) ▷ (ᘁX : C) ⊗≫ U ◁ i X) ∧
      (prefixTwist H U).1.asHom = L.hom ≫ (twistUnit θ U).1.asHom ▷ F ≫ U ◁ N.hom ∧
      (twistUnit θ U).1.asHom ▷ F ≫ L.hom = L.hom ≫ (twistUnit θ U).1.asHom ▷ F ∧
      U ◁ N.hom ≫ L.hom = L.hom ≫ U ◁ N.hom := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ≅ X, t = fun X => θ.app X := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : U ⊗ F ≅ U ⊗ F, D = isoOfUnit (prefixTwist H U) := ⟨_, rfl⟩
  have hN0 : ∀ X : C, i X ≫ N.hom = (t X).hom ▷ (ᘁX : C) ≫ i X := fun X => by rw [ht]; exact hN X
  have hN0' : ∀ X : C, i X ≫ N.inv = (t X).inv ▷ (ᘁX : C) ≫ i X := fun X => by
    rw [ht]; exact hN' X
  have ht2 : ∀ X Y : C, (t (X ⊗ Y)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((t X).hom ⊗ₘ (t Y).hom) :=
    fun X Y => by subst ht; exact hθ.1 X Y
  have hDleg : ∀ X : C, U ◁ i X ≫ D.hom =
      𝟙 _ ⊗≫ (t (U ⊗ X)).hom ▷ (ᘁX : C) ⊗≫ U ◁ i X := fun X => by
    subst ht hD; exact leg_prefixTwist H U X
  rw [show (prefixTwist H U).1.asHom = D.hom by rw [hD]; rfl,
    show (twistUnit θ U).1.asHom = (t U).hom by rw [ht]; rfl]
  obtain ⟨L, hLD⟩ : ∃ L : U ⊗ F ≅ U ⊗ F, L.hom = D.hom ≫ (t U).inv ▷ F ≫ U ◁ N.inv :=
    ⟨D ≪≫ whiskerRightIso (t U).symm F ≪≫ whiskerLeftIso U N.symm, rfl⟩
  have hL : ∀ X : C, U ◁ i X ≫ L.hom =
      𝟙 _ ⊗≫ ((β_ U X).hom ≫ (β_ X U).hom) ▷ (ᘁX : C) ⊗≫ U ◁ i X := fun X => by
    calc _ = 𝟙 _ ⊗≫ (t (U ⊗ X)).hom ▷ (ᘁX : C) ⊗≫ (U ◁ i X ≫ (t U).inv ▷ F) ≫ U ◁ N.inv := by
          rw [hLD, reassoc_of% hDleg X]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ ((t (U ⊗ X)).hom ≫ (t U).inv ▷ X) ▷ (ᘁX : C) ⊗≫ U ◁ (i X ≫ N.inv) := by
          rw [whisker_exchange]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ ((t (U ⊗ X)).hom ≫ (t U).inv ▷ X ≫ U ◁ (t X).inv) ▷ (ᘁX : C) ⊗≫ U ◁ i X := by
          rw [hN0']; simp only [monoidalComp]; monoidal
      _ = _ := by
          rw [ht2, MonoidalCategory.tensorHom_def']; simp
  have hnat : ∀ (f : ∀ X : C, U ⊗ X ⟶ U ⊗ X) (g : U ⊗ F ⟶ U ⊗ F),
      (∀ X : C, U ◁ i X ≫ g = 𝟙 _ ⊗≫ f X ▷ (ᘁX : C) ⊗≫ U ◁ i X) →
      (∀ X : C, f X ≫ (β_ U X).hom ≫ (β_ X U).hom = ((β_ U X).hom ≫ (β_ X U).hom) ≫ f X) →
      g ≫ L.hom = L.hom ≫ g := fun f g hg hf => H.left_hom_ext fun X => by
    calc _ = 𝟙 _ ⊗≫ f X ▷ (ᘁX : C) ⊗≫ (U ◁ i X ≫ L.hom) := by
          rw [reassoc_of% hg X]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ (f X ≫ (β_ U X).hom ≫ (β_ X U).hom) ▷ (ᘁX : C) ⊗≫ U ◁ i X := by
          rw [hL]; simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ U X).hom ≫ (β_ X U).hom) ▷ (ᘁX : C) ⊗≫ (U ◁ i X ≫ g) := by
          rw [hf, hg]; simp only [monoidalComp]; monoidal
      _ = _ := by rw [reassoc_of% hL X]; simp only [monoidalComp]; monoidal
  refine ⟨L, hL, ?_, hnat (fun X => (t U).hom ▷ X) _ (fun X => ?_) fun X => ?_,
    hnat (fun X => U ◁ (t X).hom) _ (fun X => ?_) fun X => ?_⟩
  · rw [hLD, Category.assoc, Category.assoc, whisker_exchange_assoc]; simp
  · rw [whisker_exchange]; simp only [monoidalComp]; monoidal
  · simp
  · rw [← MonoidalCategory.whiskerLeft_comp, hN0]; simp only [monoidalComp]; monoidal
  · simp

variable (hm : IsLegMul i m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))

include hm hN' he hΛ hd in
/-- The loop of framing `-1` round an object is the object. -/
theorem kink (W : C) :
    (ρ_ W).inv ≫ W ◁ Λ ≫ ((prefixTwist H W)⁻¹).1.asHom ≫ W ◁ e ≫ (ρ_ W).hom = 𝟙 W := by
  obtain ⟨L, hL⟩ : ∃ L : W ⊗ F ⟶ W ⊗ F, L = ((prefixTwist H W)⁻¹).1.asHom := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.inv.app X := ⟨_, rfl⟩
  rw [← hL]
  have hLleg : ∀ A : C, W ◁ i A ≫ L =
      𝟙 _ ⊗≫ t (W ⊗ A) ▷ (ᘁA : C) ⊗≫ W ◁ i A := fun A => by
    subst ht hL; exact leg_prefixTwist_inv H W A
  have hN'' : ∀ A : C, i A ≫ N.inv = t A ▷ (ᘁA : C) ≫ i A := fun A => by
    rw [ht]; exact hN' A
  set V : C := (ᘁW : C)
  have key : i W ▷ F ≫ m ≫ N.inv ≫ e =
      𝟙 _ ⊗≫ W ◁ (β_ V F).hom ⊗≫ (L ≫ W ◁ e ≫ (ρ_ W).hom) ▷ V ≫ ε_ V W := by
    refine H.left_hom_ext fun A => ?_
    set P := A ⊗ (ᘁA : C)
    calc (W ⊗ V) ◁ i A ≫ i W ▷ F ≫ m ≫ N.inv ≫ e
        = (i W ⊗ₘ i A) ≫ m ≫ N.inv ≫ e := by
          rw [MonoidalCategory.tensorHom_def']; simp only [Category.assoc, V]
      _ = 𝟙 _ ⊗≫ W ◁ (β_ V P).hom ⊗≫ ((W ⊗ A) ◁ (leftDualTensorIso W A).inv ≫
            t (W ⊗ A) ▷ (ᘁ(W ⊗ A) : C)) ≫ ε_ (ᘁ(W ⊗ A) : C) (W ⊗ A) := by
          rw [reassoc_of% hm.left W A, reassoc_of% hN'' (W ⊗ A), he, dualCoendBraidLM]
          simp only [monoidalComp, V, P]
          monoidal
      _ = 𝟙 _ ⊗≫ W ◁ (β_ V P).hom ⊗≫ t (W ⊗ A) ▷ ((ᘁA : C) ⊗ V) ≫
            ((W ⊗ A) ◁ (leftDualTensorIso W A).inv ≫ ε_ (ᘁ(W ⊗ A) : C) (W ⊗ A)) := by
          rw [whisker_exchange, Category.assoc]
      _ = 𝟙 _ ⊗≫ W ◁ (β_ V P).hom ⊗≫
            (𝟙 ((W ⊗ P)) ⊗≫ t (W ⊗ A) ▷ (ᘁA : C) ⊗≫ W ◁ (i A ≫ e) ≫ (ρ_ W).hom) ▷ V ≫
            ε_ V W := by
          rw [leftDualTensorIso_inv_comp_evaluation, he]
          simp only [monoidalComp, V, P]
          monoidal
      _ = 𝟙 _ ⊗≫ W ◁ (β_ V P).hom ⊗≫ (W ◁ i A ≫ L ≫ W ◁ e ≫ (ρ_ W).hom) ▷ V ≫ ε_ V W := by
          rw [reassoc_of% hLleg A]
          simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ W ◁ ((β_ V P).hom ≫ i A ▷ V) ⊗≫ (L ≫ W ◁ e ≫ (ρ_ W).hom) ▷ V ≫ ε_ V W := by
          monoidal
      _ = _ := by
          rw [← braiding_naturality_right]
          simp only [monoidalComp, V, P]
          monoidal
  apply hom_ext_evaluation
  calc _ = (ρ_ _).inv ≫ (W ⊗ V) ◁ Λ ≫
        (𝟙 _ ⊗≫ W ◁ (β_ V F).hom ⊗≫ (L ≫ W ◁ e ≫ (ρ_ W).hom) ▷ V ≫ ε_ V W) := by
        calc _ = 𝟙 _ ⊗≫ W ◁ ((β_ V (𝟙_ C)).hom ≫ Λ ▷ V) ⊗≫
              (L ≫ W ◁ e ≫ (ρ_ W).hom) ▷ V ≫ ε_ V W := by
              rw [braiding_tensorUnit_right]
              simp only [monoidalComp, V]
              monoidal
          _ = _ := by
              rw [← braiding_naturality_right]
              simp only [monoidalComp]
              monoidal
    _ = i W ≫ ((ρ_ F).inv ≫ F ◁ Λ ≫ m) ≫ N.inv ≫ e := by
        rw [← key, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = _ := by
        rw [hΛ, Category.assoc, hd, Category.comp_id, he, id_whiskerRight, Category.id_comp]

include hθ hm hN hN' he hΛ hd in
/-- **The braid relation** of the twist of `U` with the first strand and the loop along the leg. -/
theorem braid_left (U : C) :
    U ◁ insert m (Λ ≫ N.inv) ≫ (prefixTwist H U).1.asHom ≫ U ◁ insert m (Λ ≫ N.inv) =
      (prefixTwist H U).1.asHom ≫ U ◁ insert m (Λ ≫ N.inv) ≫ (prefixTwist H U).1.asHom := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have htn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  obtain ⟨D, hD⟩ : ∃ D : ∀ W : C, W ⊗ F ≅ W ⊗ F, D = fun W => isoOfUnit (prefixTwist H W) :=
    ⟨_, rfl⟩
  set b := insert m (Λ ≫ N.inv) with hb
  rw [show (prefixTwist H U).1.asHom = (D U).hom by rw [hD]; rfl]
  -- the slide on a single object
  have hW : ∀ W : C, ((ρ_ W).inv ≫ W ◁ (Λ ≫ N.inv) ≫ (D W).hom) ≫ W ◁ b =
      t W ≫ (ρ_ W).inv ≫ W ◁ (Λ ≫ N.inv) ≫ (D W).hom := fun W => by
    obtain ⟨L, hL, hDL, hLt, hLN⟩ := exists_monodromy H hθ hN hN' W
    have hk := kink H hN' hm he hΛ hd W
    rw [show ((prefixTwist H W)⁻¹).1.asHom = (D W).inv by rw [hD]; rfl] at hk
    rw [show (prefixTwist H W).1.asHom = (D W).hom by rw [hD]; rfl,
      show (twistUnit θ W).1.asHom = t W by rw [ht]; rfl] at hDL
    rw [show (twistUnit θ W).1.asHom = t W by rw [ht]; rfl] at hLt
    have hη : (ρ_ W).inv ≫ W ◁ (Λ ≫ N.inv) ≫ (D W).hom =
        t W ≫ (ρ_ W).inv ≫ W ◁ Λ ≫ L.hom := by
      rw [hDL, ← whisker_exchange, ← reassoc_of% hLN, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, whiskerLeft_inv_hom_assoc, ← hLt, whisker_exchange_assoc,
        rightUnitor_inv_naturality_assoc]
    have hkink : (ρ_ W).inv ≫ W ◁ (Λ ≫ N.inv) ≫ L.inv ≫ W ◁ e ≫ (ρ_ W).hom = t W := by
      have h : W ◁ N.inv ≫ L.inv = t W ▷ F ≫ (D W).inv := by
        rw [← cancel_mono (D W).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, hDL,
          Iso.inv_hom_id_assoc, ← whisker_exchange, whiskerLeft_inv_hom_assoc, Category.comp_id]
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h,
        whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hk, Category.comp_id]
    rw [hη, Category.assoc, hb, loop_slide H.toIsLegFamily hm hL hΛ, hkink]
  -- the relation on the legs
  refine H.left_hom_ext fun X => ?_
  set V : C := (ᘁX : C)
  have hleg : ∀ W A : C, W ◁ i A ≫ (D W).hom =
      𝟙 _ ⊗≫ t (W ⊗ A) ▷ (ᘁA : C) ⊗≫ W ◁ i A := fun W A => by
    subst ht hD; exact leg_prefixTwist H W A
  have hκ : ((α_ U X F).hom ▷ V ≫ (α_ U (X ⊗ F) V).hom ≫ U ◁ insertMap i m X) ≫ (D U).hom =
      (D (U ⊗ X)).hom ▷ V ≫ (α_ U X F).hom ▷ V ≫ (α_ U (X ⊗ F) V).hom ≫
        U ◁ insertMap i m X := by
    refine H.middle_hom_ext fun A => ?_
    calc _ = 𝟙 _ ⊗≫ U ◁ ((X ◁ i A) ▷ V ≫ insertMap i m X) ≫ (D U).hom := by
          simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ U ◁ (X ⊗ A) ◁ (leftDualTensorIso X A).inv ≫
            (U ◁ i (X ⊗ A) ≫ (D U).hom) := by
          rw [leg_insertMap hm, nest]
          simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc, V]
          monoidal
      _ = 𝟙 _ ⊗≫ ((U ⊗ (X ⊗ A)) ◁ (leftDualTensorIso X A).inv ≫
            t (U ⊗ (X ⊗ A)) ▷ (ᘁ(X ⊗ A) : C)) ⊗≫ U ◁ i (X ⊗ A) := by
          rw [hleg]; simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ ((α_ U X A).hom ≫ t (U ⊗ (X ⊗ A))) ▷ ((ᘁA : C) ⊗ V) ⊗≫
            U ◁ ((X ⊗ A) ◁ (leftDualTensorIso X A).inv ≫ i (X ⊗ A)) := by
          rw [whisker_exchange]; simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ (t ((U ⊗ X) ⊗ A) ≫ (α_ U X A).hom) ▷ ((ᘁA : C) ⊗ V) ⊗≫
            U ◁ ((X ◁ i A) ▷ V ≫ insertMap i m X) := by
          rw [htn, leg_insertMap hm, nest]
          simp only [monoidalComp, V]; monoidal
      _ = 𝟙 _ ⊗≫ ((U ⊗ X) ◁ i A ≫ (D (U ⊗ X)).hom) ▷ V ⊗≫ U ◁ insertMap i m X := by
          rw [hleg]; simp only [monoidalComp, V]; monoidal
      _ = _ := by simp only [monoidalComp, V]; monoidal
  have hbe : U ◁ i X ≫ U ◁ b ≫ (D U).hom = 𝟙 _ ⊗≫ ((ρ_ (U ⊗ X)).inv ≫
      (U ⊗ X) ◁ (Λ ≫ N.inv) ≫ (D (U ⊗ X)).hom) ▷ V ⊗≫ U ◁ insertMap i m X := by
    calc _ = 𝟙 _ ⊗≫ ((ρ_ (U ⊗ X)).inv ≫ (U ⊗ X) ◁ (Λ ≫ N.inv)) ▷ V ≫
          (((α_ U X F).hom ▷ V ≫ (α_ U (X ⊗ F) V).hom ≫ U ◁ insertMap i m X) ≫ (D U).hom) := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hb, leg_insert H.toIsLegFamily hm]
          simp only [monoidalComp, V]; monoidal
      _ = _ := by
          rw [hκ]; simp only [monoidalComp, V]; monoidal
  calc _ = 𝟙 _ ⊗≫ ((ρ_ (U ⊗ X)).inv ≫ (U ⊗ X) ◁ (Λ ≫ N.inv) ≫ (D (U ⊗ X)).hom) ▷ V ⊗≫
        U ◁ (insertMap i m X ≫ b) := by
        rw [reassoc_of% hbe]; simp only [monoidalComp, V]; monoidal
    _ = 𝟙 _ ⊗≫ (((ρ_ (U ⊗ X)).inv ≫ (U ⊗ X) ◁ (Λ ≫ N.inv) ≫ (D (U ⊗ X)).hom) ≫
          (U ⊗ X) ◁ b) ▷ V ⊗≫ U ◁ insertMap i m X := by
        rw [hb, insertMap_comp_insert H.toIsLegFamily hm]; simp only [monoidalComp, V]; monoidal
    _ = 𝟙 _ ⊗≫ t (U ⊗ X) ▷ V ⊗≫ (U ◁ i X ≫ U ◁ b ≫ (D U).hom) := by
        rw [hW, hbe]; simp only [monoidalComp, V]; monoidal
    _ = _ := by
        rw [reassoc_of% hleg U X]; simp only [monoidalComp, V]; monoidal

end Lyubashenko.MappingClass
