/-
The twists of strands of legs with other objects, as automorphisms.
-/
import Canon.Lemmas.TensorCat.LegFamily
import Canon.Lyubashenko.Proofs.MappingClass.Intertwine

/-!
# Twists of strands

A leg `X ⊗ X∨ ⟶ F` of a quotient `F` of the coend has two strands. The twist of the first strand
with an object before it, of the second with an object after it, and of the inner strands of two
legs side by side may descend to automorphisms. A relation between such automorphisms is checked on
the strands.

## Main definitions

* `Lyubashenko.MappingClass.legMap`: a leg beside an object.
* `Lyubashenko.MappingClass.ActsBy`: an automorphism acts on the first strand of the legs.
* `Lyubashenko.MappingClass.HasStrandTwists`: the twists of strands descend to automorphisms.
* `Lyubashenko.MappingClass.prefixTwist`, `Lyubashenko.MappingClass.suffixTwist`,
  `Lyubashenko.MappingClass.innerTwist`: these automorphisms.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- A leg beside `U`, with `U` and the first strand together. -/
def legMap (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (U X : C) : (U ⊗ X) ⊗ (ᘁX : C) ⟶ U ⊗ F :=
  (α_ U X (ᘁX : C)).hom ≫ U ◁ i X

section Ext

variable (hi : IsLegFamily i)
include hi

theorem legMap_ext {U Z : C} {a b : U ⊗ F ⟶ Z}
    (h : ∀ X : C, legMap i U X ≫ a = legMap i U X ≫ b) : a = b :=
  hi.left_hom_ext fun X => by
    have := h X
    rwa [legMap, Category.assoc, Category.assoc, cancel_epi] at this

theorem legMap_whiskerRight_ext {U W Z : C} {a b : (U ⊗ F) ⊗ W ⟶ Z}
    (h : ∀ X : C, legMap i U X ▷ W ≫ a = legMap i U X ▷ W ≫ b) : a = b :=
  hi.middle_hom_ext fun X => by
    have := h X
    rwa [legMap, comp_whiskerRight, Category.assoc, Category.assoc, cancel_epi] at this

/-- Morphisms out of `((U ⊗ F) ⊗ W) ⊗ Y` are determined by the legs. -/
theorem legMap_whiskerRight₂_ext {U W Y Z : C} {a b : ((U ⊗ F) ⊗ W) ⊗ Y ⟶ Z}
    (h : ∀ X : C, legMap i U X ▷ W ▷ Y ≫ a = legMap i U X ▷ W ▷ Y ≫ b) : a = b := by
  rw [← cancel_epi (α_ (U ⊗ F) W Y).inv]
  refine legMap_whiskerRight_ext hi fun X => ?_
  have := h X
  rw [← cancel_epi (α_ ((U ⊗ X) ⊗ (ᘁX : C)) W Y).inv] at this
  simp only [associator_inv_naturality_left_assoc]
  simpa only [Category.assoc] using this

/-- Morphisms out of `F ⊗ W` are determined by the legs, with the second strand and `W` together. -/
theorem suffix_ext {W Z : C} {a b : F ⊗ W ⟶ Z}
    (h : ∀ X : C, ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) ≫ a = ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) ≫ b) :
    a = b :=
  hi.right_hom_ext fun X => by
    have := h X
    rwa [Category.assoc, Category.assoc, cancel_epi] at this

end Ext

/-- The automorphism `D` of `U ⊗ F` acts on the first strand of the legs by the automorphisms
`f Y` of `U ⊗ Y`. -/
def ActsBy (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) {U : C} (f : ∀ Y : C, (End (U ⊗ Y))ˣ)
    (D : (End (U ⊗ F))ˣ) : Prop :=
  ∀ Y : C, Intertwines (legMap i U Y) (onLeft (U ⊗ Y) (ᘁY : C) (f Y)) D

namespace ActsBy

variable {U : C} {f f' : ∀ Y : C, (End (U ⊗ Y))ˣ} {D D' : (End (U ⊗ F))ˣ}

theorem mul (h : ActsBy i f D) (h' : ActsBy i f' D') :
    ActsBy i (fun Y => f Y * f' Y) (D * D') := fun Y => by
  rw [map_mul]
  exact (h Y).mul (h' Y)

theorem one : ActsBy i (fun _ => 1) (1 : (End (U ⊗ F))ˣ) := fun Y => by
  rw [map_one]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem inv (h : ActsBy i f D) : ActsBy i (fun Y => (f Y)⁻¹) D⁻¹ := fun Y => by
  rw [map_inv]
  exact (h Y).inv

/-- An automorphism of `U` does not see the strand. -/
theorem onLeft (x : (End U)ˣ) :
    ActsBy i (fun Y => MappingClass.onLeft U Y x) (MappingClass.onLeft U F x) := fun Y => by
  rw [← carry_associator_onLeft]
  exact (intertwines_carry_symm (α_ U Y (ᘁY : C)) _).comp (intertwines_exchange' (i Y) x)

variable (hi : IsLegFamily i)
include hi

/-- An automorphism is determined by its action on the strand. -/
theorem unique (h : ActsBy i f D) (h' : ActsBy i f D') : D = D' :=
  Intertwines.unique (fun Y : C => legMap i U Y) (legMap_ext hi) _ h h'

/-- Automorphisms commute when they do on the strand. -/
theorem commute (h : ActsBy i f D) (h' : ActsBy i f' D') (hc : ∀ Y, Commute (f Y) (f' Y)) :
    Commute D D' :=
  Intertwines.commute (fun Y : C => legMap i U Y) (legMap_ext hi) h h' fun Y => (hc Y).map _

/-- Automorphisms braid when they do on the strand. -/
theorem braids (h : ActsBy i f D) (h' : ActsBy i f' D') (hb : ∀ Y, Braids (f Y) (f' Y)) :
    Braids D D' :=
  Intertwines.braids (fun Y : C => legMap i U Y) (legMap_ext hi) h h' fun Y => (hb Y).map _

end ActsBy

/-- The twists of the strands of the legs descend to automorphisms: that of `U` with the first
strand of a leg after it, that of the second strand with `W` after it, and that of the inner strands
of two legs. -/
structure HasStrandTwists (θ : 𝟭 C ≅ 𝟭 C) (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) : Prop
    extends IsLegFamily i where
  /-- The twist with an object before the leg. -/
  exists_prefix (U : C) : ∃ D : (End (U ⊗ F))ˣ, ActsBy i (fun Y => twistUnit θ (U ⊗ Y)) D
  /-- The twist with an object after the leg. -/
  exists_suffix (W : C) : ∃ D : (End (F ⊗ W))ˣ, ∀ X : C,
    Intertwines ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) (onRight X _ (twistUnit θ ((ᘁX : C) ⊗ W))) D
  /-- The twist of the inner strands of two legs. -/
  exists_inner : ∃ D : (End (F ⊗ F))ˣ, ∀ X Y : C,
    Intertwines (X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
        (i X ⊗ₘ i Y)) (onRight X _ (onLeft _ (ᘁY : C) (twistUnit θ ((ᘁX : C) ⊗ Y)))) D

variable {θ : 𝟭 C ≅ 𝟭 C} (H : HasStrandTwists θ i)

/-- The twist of `U` with the first strand of the coend after it. -/
noncomputable def prefixTwist (U : C) : (End (U ⊗ F))ˣ :=
  (H.exists_prefix U).choose

/-- The twist of the second strand with the object after it. -/
noncomputable def suffixTwist (W : C) : (End (F ⊗ W))ˣ :=
  (H.exists_suffix W).choose

/-- The twist of the inner strands of two factors. -/
noncomputable def innerTwist : (End (F ⊗ F))ˣ :=
  H.exists_inner.choose

/-- The prefix twist on a leg. -/
theorem intertwines_prefixTwist (U : C) :
    ActsBy i (fun Y => twistUnit θ (U ⊗ Y)) (prefixTwist H U) :=
  (H.exists_prefix U).choose_spec

/-- The suffix twist on a leg. -/
theorem intertwines_suffixTwist (W X : C) :
    Intertwines ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) (onRight X _ (twistUnit θ ((ᘁX : C) ⊗ W)))
      (suffixTwist H W) :=
  (H.exists_suffix W).choose_spec X

/-- The inner twist on two legs. -/
theorem intertwines_innerTwist (X Y : C) :
    Intertwines (X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
        (i X ⊗ₘ i Y)) (onRight X _ (onLeft _ (ᘁY : C) (twistUnit θ ((ᘁX : C) ⊗ Y))))
      (innerTwist H) :=
  H.exists_inner.choose_spec X Y

/-- The prefix twist is natural. -/
theorem intertwines_prefixTwist_whiskerRight {U U' : C} (f : U ⟶ U') :
    Intertwines (f ▷ F) (prefixTwist H U) (prefixTwist H U') :=
  Intertwines.of_family (fun X : C => legMap i U X) (legMap_ext H.toIsLegFamily) _
    (intertwines_prefixTwist H U) fun X =>
    (((intertwines_twistUnit θ (f ▷ X)).onLeft (ᘁX : C)).comp
      (intertwines_prefixTwist H U' X)).congr_hom <| by
      rw [legMap, legMap, Category.assoc, whisker_exchange, associator_naturality_left_assoc]

/-- The suffix twist is natural. -/
theorem intertwines_suffixTwist_whiskerLeft {W W' : C} (f : W ⟶ W') :
    Intertwines (F ◁ f) (suffixTwist H W) (suffixTwist H W') :=
  Intertwines.of_family _ (suffix_ext H.toIsLegFamily) _ (intertwines_suffixTwist H W) fun X =>
    (((intertwines_twistUnit θ ((ᘁX : C) ◁ f)).onRight X).comp
      (intertwines_suffixTwist H W' X)).congr_hom <| by
      rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]

end Lyubashenko.MappingClass
