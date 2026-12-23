/-
The twists of the strands of a quotient of the coend, from the pairing and the coproduct.
-/
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.Lyubashenko.Proofs.MappingClass.StrandTwists

/-!
# The twists of strands from the pairing

The double braiding of a strand of a leg with an object is the coproduct of the leg, with one factor
paired with the object. So the twists of the strands of a quotient of the coend descend to
endomorphisms; these are epimorphisms, as they act on the legs by automorphisms, and so they are
automorphisms when the spaces of morphisms have finite dimension.

## Main definitions

* `Lyubashenko.MappingClass.encircle`, `Lyubashenko.MappingClass.encircleLeft`: the quotient acts on
  the objects by the pairing.
* `Lyubashenko.MappingClass.suffixBraiding`, `Lyubashenko.MappingClass.prefixBraiding`,
  `Lyubashenko.MappingClass.innerBraiding`: the double braidings of the strands.

## Main results

* `Lyubashenko.MappingClass.hasStrandTwists`: the twists of the strands descend.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ 𝟙_ C) (Δ : F ⟶ F ⊗ F)

/-- The object `F` acts on an object after it: a leg encircles the object. -/
def encircle (W : C) : F ⊗ W ⟶ W :=
  F ◁ ((ρ_ W).inv ≫ W ◁ η_ (ᘁW : C) W ≫ (α_ W (ᘁW : C) W).inv ≫ i W ▷ W) ≫
    (α_ F F W).inv ≫ w ▷ W ≫ (λ_ W).hom

/-- The object `F` acts on a dual before it: a leg encircles the dual. -/
def encircleLeft (V : C) : (ᘁV : C) ⊗ F ⟶ (ᘁV : C) :=
  ((λ_ (ᘁV : C)).inv ≫ η_ (ᘁV : C) V ▷ (ᘁV : C) ≫ (α_ (ᘁV : C) V (ᘁV : C)).hom ≫
    (ᘁV : C) ◁ i V) ▷ F ≫ (α_ (ᘁV : C) F F).hom ≫ (ᘁV : C) ◁ w ≫ (ρ_ (ᘁV : C)).hom

/-- The double braiding of the second strand with an object after it. -/
def suffixBraiding (W : C) : F ⊗ W ⟶ F ⊗ W :=
  Δ ▷ W ≫ (α_ F F W).hom ≫ F ◁ encircle i w W

/-- The double braiding of the first strand with a dual before it. -/
def prefixBraiding (V : C) : (ᘁV : C) ⊗ F ⟶ (ᘁV : C) ⊗ F :=
  (ᘁV : C) ◁ Δ ≫ (α_ (ᘁV : C) F F).inv ≫ encircleLeft i w V ▷ F

/-- The double braiding of the inner strands of two legs. -/
def innerBraiding : F ⊗ F ⟶ F ⊗ F :=
  Δ ▷ F ≫ (α_ F F F).hom ≫ F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom)

section Braiding

variable [BraidedCategory C] (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
include hw

/-- On a leg the action is the double braiding with the second strand, which is then closed. -/
theorem leg_encircle (X W : C) : i X ▷ W ≫ encircle i w W =
    (α_ X (ᘁX : C) W).hom ≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ≫
      (α_ X (ᘁX : C) W).inv ≫ ε_ (ᘁX : C) X ▷ W ≫ (λ_ W).hom := by
  have h1 : i X ▷ W ≫ encircle i w W =
      (X ⊗ (ᘁX : C)) ◁ ((ρ_ W).inv ≫ W ◁ η_ (ᘁW : C) W ≫ (α_ W (ᘁW : C) W).inv) ≫
        (α_ _ _ W).inv ≫ ((i X ⊗ₘ i W) ≫ w) ▷ W ≫ (λ_ W).hom := by
    rw [encircle, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
    simp
  rw [h1, hw, coendPairingTangle]
  generalize (β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom = d
  let f : X ⊗ ((ᘁX : C) ⊗ W) ⟶ W :=
    X ◁ d ≫ (α_ X (ᘁX : C) W).inv ≫ ε_ (ᘁX : C) X ▷ W ≫ (λ_ W).hom
  calc
    _ = 𝟙 _ ⊗≫ ((X ⊗ ((ᘁX : C) ⊗ W)) ◁ η_ (ᘁW : C) W ≫ f ▷ ((ᘁW : C) ⊗ W)) ⊗≫
          ε_ (ᘁW : C) W ▷ W ⊗≫ 𝟙 W := by
      dsimp only [f]
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ (W ◁ η_ (ᘁW : C) W ≫ (α_ W (ᘁW : C) W).inv ≫ ε_ (ᘁW : C) W ▷ W) ⊗≫
          𝟙 W := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation]
      dsimp only [f]
      monoidal

/-- On a leg the action is the double braiding with the first strand, which is then closed. -/
theorem leg_encircleLeft (V Y : C) : (ᘁV : C) ◁ i Y ≫ encircleLeft i w V =
    (α_ (ᘁV : C) Y (ᘁY : C)).inv ≫ ((β_ (ᘁV : C) Y).hom ≫ (β_ Y (ᘁV : C)).hom) ▷ (ᘁY : C) ≫
      (α_ (ᘁV : C) Y (ᘁY : C)).hom ≫ (ᘁV : C) ◁ ε_ (ᘁY : C) Y ≫ (ρ_ (ᘁV : C)).hom := by
  have h1 : (ᘁV : C) ◁ i Y ≫ encircleLeft i w V =
      ((λ_ (ᘁV : C)).inv ≫ η_ (ᘁV : C) V ▷ (ᘁV : C) ≫ (α_ (ᘁV : C) V (ᘁV : C)).hom) ▷
        (Y ⊗ (ᘁY : C)) ≫ (α_ _ _ _).hom ≫ (ᘁV : C) ◁ ((i V ⊗ₘ i Y) ≫ w) ≫
          (ρ_ (ᘁV : C)).hom := by
    rw [encircleLeft, whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
    simp
  rw [h1, hw, coendPairingTangle]
  generalize (β_ (ᘁV : C) Y).hom ≫ (β_ Y (ᘁV : C)).hom = d
  let f : ((ᘁV : C) ⊗ Y) ⊗ (ᘁY : C) ⟶ (ᘁV : C) :=
    d ▷ (ᘁY : C) ≫ (α_ (ᘁV : C) Y (ᘁY : C)).hom ≫ (ᘁV : C) ◁ ε_ (ᘁY : C) Y ≫ (ρ_ (ᘁV : C)).hom
  calc
    _ = 𝟙 _ ⊗≫ (η_ (ᘁV : C) V ▷ (((ᘁV : C) ⊗ Y) ⊗ (ᘁY : C)) ≫ ((ᘁV : C) ⊗ V) ◁ f) ⊗≫
          (ᘁV : C) ◁ ε_ (ᘁV : C) V ⊗≫ 𝟙 (ᘁV : C) := by
      dsimp only [f]
      rw [MonoidalCategory.tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ (η_ (ᘁV : C) V ▷ (ᘁV : C) ≫ (α_ (ᘁV : C) V (ᘁV : C)).hom ≫
          (ᘁV : C) ◁ ε_ (ᘁV : C) V) ⊗≫ 𝟙 (ᘁV : C) := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]
      dsimp only [f]
      monoidal

variable (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
include hΔ

/-- The double braiding with an object after the leg. -/
theorem leg_suffixBraiding (X W : C) : i X ▷ W ≫ suffixBraiding i w Δ W =
    (α_ X (ᘁX : C) W).hom ≫ X ◁ ((β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom) ≫
      (α_ X (ᘁX : C) W).inv ≫ i X ▷ W := by
  have h1 : i X ▷ W ≫ suffixBraiding i w Δ W = coendComulLeg X ▷ W ≫ (α_ _ _ W).hom ≫
      (X ⊗ (ᘁX : C)) ◁ (i X ▷ W ≫ encircle i w W) ≫ i X ▷ W := by
    rw [suffixBraiding, ← comp_whiskerRight_assoc, hΔ, MonoidalCategory.tensorHom_def']
    calc
      _ = coendComulLeg X ▷ W ⊗≫ (X ⊗ (ᘁX : C)) ◁ i X ▷ W ⊗≫
          (i X ▷ (F ⊗ W) ≫ F ◁ encircle i w W) := by monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  rw [h1, leg_encircle i w hw, coendComulLeg]
  generalize (β_ (ᘁX : C) W).hom ≫ (β_ W (ᘁX : C)).hom = d
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ ((ᘁX : C) ⊗ W) ≫ ((ᘁX : C) ⊗ X) ◁ d) ⊗≫
          X ◁ (ᘁX : C) ◁ ε_ (ᘁX : C) X ▷ W ⊗≫ i X ▷ W := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ d ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ (ᘁX : C) X (ᘁX : C)).hom ≫
          (ᘁX : C) ◁ ε_ (ᘁX : C) X) ▷ W ⊗≫ i X ▷ W := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

/-- The double braiding with a dual before the leg. -/
theorem leg_prefixBraiding (V Y : C) : (ᘁV : C) ◁ i Y ≫ prefixBraiding i w Δ V =
    (α_ (ᘁV : C) Y (ᘁY : C)).inv ≫ ((β_ (ᘁV : C) Y).hom ≫ (β_ Y (ᘁV : C)).hom) ▷ (ᘁY : C) ≫
      (α_ (ᘁV : C) Y (ᘁY : C)).hom ≫ (ᘁV : C) ◁ i Y := by
  have h1 : (ᘁV : C) ◁ i Y ≫ prefixBraiding i w Δ V =
      (ᘁV : C) ◁ coendComulLeg Y ≫ (α_ (ᘁV : C) _ _).inv ≫
        ((ᘁV : C) ◁ i Y ≫ encircleLeft i w V) ▷ (Y ⊗ (ᘁY : C)) ≫ (ᘁV : C) ◁ i Y := by
    rw [prefixBraiding, ← MonoidalCategory.whiskerLeft_comp_assoc, hΔ,
      MonoidalCategory.tensorHom_def]
    calc
      _ = (ᘁV : C) ◁ coendComulLeg Y ⊗≫ (ᘁV : C) ◁ i Y ▷ (Y ⊗ (ᘁY : C)) ⊗≫
          (((ᘁV : C) ⊗ F) ◁ i Y ≫ encircleLeft i w V ▷ F) := by monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  rw [h1, leg_encircleLeft i w hw, coendComulLeg]
  generalize (β_ (ᘁV : C) Y).hom ≫ (β_ Y (ᘁV : C)).hom = d
  calc
    _ = 𝟙 _ ⊗≫ (((ᘁV : C) ⊗ Y) ◁ η_ (ᘁY : C) Y ≫ d ▷ ((ᘁY : C) ⊗ Y)) ▷ (ᘁY : C) ⊗≫
          (ᘁV : C) ◁ ε_ (ᘁY : C) Y ▷ Y ▷ (ᘁY : C) ⊗≫ (ᘁV : C) ◁ i Y := by
      monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (ᘁY : C) ⊗≫ (ᘁV : C) ◁ (Y ◁ η_ (ᘁY : C) Y ≫ (α_ Y (ᘁY : C) Y).inv ≫
          ε_ (ᘁY : C) Y ▷ Y) ▷ (ᘁY : C) ⊗≫ (ᘁV : C) ◁ i Y := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation]
      monoidal

/-- The double braiding of the inner strands. -/
theorem legs_innerBraiding (X Y : C) : (i X ⊗ₘ i Y) ≫ innerBraiding w Δ = 𝟙 _ ⊗≫
    X ◁ ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C) ⊗≫ (i X ⊗ₘ i Y) := by
  have h1 : F ◁ i Y ≫ F ◁ Δ ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom =
      (α_ F Y (ᘁY : C)).inv ≫ encircle i w Y ▷ (ᘁY : C) ≫ i Y := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hΔ, MonoidalCategory.tensorHom_def, encircle,
      coendComulLeg]
    calc
      _ = 𝟙 _ ⊗≫ F ◁ (Y ◁ η_ (ᘁY : C) Y) ▷ (ᘁY : C) ⊗≫ F ◁ i Y ▷ (Y ⊗ (ᘁY : C)) ⊗≫
          ((F ⊗ F) ◁ i Y ≫ w ▷ F) ⊗≫ 𝟙 F := by monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  have h2 : F ◁ i Y ≫ innerBraiding w Δ = (α_ F Y (ᘁY : C)).inv ≫
      suffixBraiding i w Δ Y ▷ (ᘁY : C) ≫ (α_ F Y (ᘁY : C)).hom ≫ F ◁ i Y := by
    calc
      _ = (F ◁ i Y ≫ Δ ▷ F) ⊗≫ F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom) := by
        rw [innerBraiding]
        monoidal
      _ = Δ ▷ (Y ⊗ (ᘁY : C)) ⊗≫
          F ◁ (F ◁ i Y ≫ F ◁ Δ ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom) := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [h1, suffixBraiding]
        monoidal
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h2, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, leg_suffixBraiding i w Δ hw hΔ]
  monoidal

end Braiding

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

omit [MonoidalCategory C] [RigidCategory C] in
/-- An endomorphism that acts on a jointly epimorphic family by automorphisms is an automorphism,
when the space of endomorphisms has finite dimension. -/
theorem exists_intertwines {A : C} [Module.Finite k (A ⟶ A)] {ι : Type*} {A' : ι → C}
    (e : ∀ j, A' j ⟶ A) (hext : ∀ {a b : A ⟶ A}, (∀ j, e j ≫ a = e j ≫ b) → a = b)
    (u : ∀ j, (End (A' j))ˣ) {D : A ⟶ A} (h : ∀ j, e j ≫ D = (u j).1.asHom ≫ e j) :
    ∃ D' : (End A)ˣ, ∀ j, Intertwines (e j) (u j) D' := by
  have hinj : Function.Injective (Linear.leftComp k A D) := fun a b hab => hext fun j => by
    have h1 : e j ≫ D ≫ a = e j ≫ D ≫ b := congrArg (e j ≫ ·) hab
    rw [reassoc_of% h j, reassoc_of% h j] at h1
    simpa [← Category.assoc, inv_asHom_comp] using congrArg ((u j)⁻¹.1.asHom ≫ ·) h1
  obtain ⟨E, hE⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 A)
  have hE : D ≫ E = 𝟙 A := hE
  exact ⟨unitOfIso ⟨D, E, hE, hinj (show D ≫ E ≫ D = D ≫ 𝟙 A by
    rw [reassoc_of% hE, Category.comp_id])⟩, h⟩

variable [BraidedCategory C] {i w Δ} {θ : 𝟭 C ≅ 𝟭 C} {N : F ≅ F}

/-- **The twists of strands.** A quotient of the coend on which the pairing, the coproduct and the
twist are given by those of the legs has the twists of its strands. -/
theorem hasStrandTwists (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hθ : IsRibbon θ)
    (hi : IsLegFamily i) (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hN : ∀ X : C, i X ≫ N.hom = θ.hom.app X ▷ (ᘁX : C) ≫ i X) : HasStrandTwists θ i := by
  have := hfin
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have htu : ∀ X, (twistUnit θ X).1.asHom = t X := fun X => by subst ht; rfl
  have htw : ∀ X Y : C, t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y) := fun X Y => by
    subst ht; exact hθ.1 X Y
  have hN1 : ∀ X : C, i X ≫ N.hom = t X ▷ (ᘁX : C) ≫ i X := fun X => by subst ht; exact hN X
  have hN2 : ∀ X : C, i X ≫ N.hom = X ◁ t (ᘁX : C) ≫ i X := fun X => by
    rw [hN1, hi.dinatural, show (ᘁ(t X)) = t (ᘁX : C) by subst ht; exact hθ.leftAdjointMate_app X]
  have hdual (V : C) : ∃ D : (End ((ᘁV : C) ⊗ F))ˣ,
      ActsBy i (fun Y => twistUnit θ ((ᘁV : C) ⊗ Y)) D := by
    refine exists_intertwines k (fun Y => legMap i (ᘁV : C) Y) (legMap_ext hi) _
      (D := prefixBraiding i w Δ V ≫ (t (ᘁV : C) ⊗ₘ N.hom)) fun Y => ?_
    rw [onLeft_val, htu, htw, legMap, Category.assoc, reassoc_of% leg_prefixBraiding i w Δ hw hΔ,
      Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_def, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hN1]
    simp [MonoidalCategory.tensorHom_def]
  refine { hi with exists_prefix := fun U => ?_, exists_suffix := fun W => ?_, exists_inner := ?_ }
  · have hex (V : C) : ExactPairing (ᘁV : C) V := HasLeftDual.exact
    obtain ⟨V, ⟨e⟩⟩ : ∃ V : C, Nonempty (U ≅ (ᘁV : C)) :=
      ⟨(Uᘁ : C), ⟨leftDualIso HasRightDual.exact (hex _)⟩⟩
    obtain ⟨D, hD⟩ := hdual V
    refine ⟨carry (whiskerRightIso e F).symm D, fun Y => ?_⟩
    have := (hD Y).carry_symm (f := legMap i U Y) (whiskerRightIso (whiskerRightIso e Y) (ᘁY : C))
      (whiskerRightIso e F) (by
        rw [legMap, legMap, Category.assoc, whiskerRightIso_hom, whiskerRightIso_hom,
          whiskerRightIso_hom, whisker_exchange, associator_naturality_left_assoc])
    rwa [← onLeft_carry_symm, carry_twistUnit] at this
  · refine exists_intertwines k (fun X => (α_ X (ᘁX : C) W).inv ≫ i X ▷ W) (suffix_ext hi) _
      (D := suffixBraiding i w Δ W ≫ (N.hom ⊗ₘ t W)) fun X => ?_
    rw [onRight_val, htu, htw, Category.assoc, reassoc_of% leg_suffixBraiding i w Δ hw hΔ,
      Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, hN2,
      comp_whiskerRight_assoc, ← whisker_exchange, MonoidalCategory.tensorHom_def]
    monoidal
  · obtain ⟨D, hD⟩ := exists_intertwines k (ι := C × C)
      (fun p => p.1 ◁ (α_ (ᘁp.1 : C) p.2 (ᘁp.2 : C)).hom ≫
        (α_ p.1 (ᘁp.1 : C) (p.2 ⊗ (ᘁp.2 : C))).inv ≫ (i p.1 ⊗ₘ i p.2))
      (fun h => hi.pair_hom_ext fun X Y => by
        have h1 := h (X, Y)
        simpa only [Category.assoc, cancel_epi] using h1)
      (fun p => onRight p.1 _ (onLeft _ (ᘁp.2 : C) (twistUnit θ ((ᘁp.1 : C) ⊗ p.2))))
      (D := innerBraiding w Δ ≫ (N.hom ⊗ₘ N.hom)) fun ⟨X, Y⟩ => by
        have h2 : (i X ⊗ₘ i Y) ≫ (N.hom ⊗ₘ N.hom) =
            (X ◁ t (ᘁX : C) ⊗ₘ t Y ▷ (ᘁY : C)) ≫ (i X ⊗ₘ i Y) := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            hN2, hN1]
        rw [onRight_val, onLeft_val, htu, htw, Category.assoc, Category.assoc,
          reassoc_of% legs_innerBraiding i w Δ hw hΔ, ← Category.assoc (β_ (ᘁX : C) Y).hom]
        generalize (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom = d
        calc
          _ = 𝟙 _ ⊗≫ X ◁ d ▷ (ᘁY : C) ⊗≫ ((i X ⊗ₘ i Y) ≫ (N.hom ⊗ₘ N.hom)) := by monoidal
          _ = _ := by
            rw [h2]
            monoidal
    exact ⟨D, fun X Y => hD (X, Y)⟩

end Lyubashenko.MappingClass
