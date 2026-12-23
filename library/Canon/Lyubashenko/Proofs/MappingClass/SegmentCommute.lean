/-
Twists of segments that do not cross commute.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Segments

/-!
# Twists of disjoint segments

What acts on the strand of a leg commutes with the prefix twist that ends there and, if its action
is natural, with the meridian; the join and the segment commute with what their segments miss.

## Main results

* `Lyubashenko.MappingClass.ActsBy.commute_prefixTwist`,
  `Lyubashenko.MappingClass.ActsBy.commute_meridian`,
  `Lyubashenko.MappingClass.ActsBy.commute_join`,
  `Lyubashenko.MappingClass.commute_segment_join`: the commutations.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} (H : HasStrandTwists θ i)

namespace ActsBy

variable {U : C} {f : ∀ Y : C, (End (U ⊗ Y))ˣ} {D : (End (U ⊗ F))ˣ}

/-- What acts on the strand commutes with the prefix twist. -/
theorem commute_prefixTwist (h : ActsBy i f D) : Commute D (prefixTwist H U) :=
  commute H.toIsLegFamily h (intertwines_prefixTwist H U) fun _ => commute_twistUnit θ _

/-- What acts on the strand naturally commutes with the twist of `F`. -/
theorem commute_meridian (h : ActsBy i f D) (hi : IsLegFamily i)
    (hf : ∀ Y (g : Y ⟶ Y), Intertwines (U ◁ g) (f Y) (f Y)) {N : F ≅ F}
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) : Commute D (meridian N U) :=
  commute hi h (actsBy_meridian hN U) fun Y =>
    commute_of_asHom (hf Y (twistUnit θ Y).1.asHom).symm

/-- What acts on the first strand commutes with the join of the second at each object. -/
theorem commute_joinAt (h : ActsBy i f D) (Y : C) :
    Commute (MappingClass.onLeft (U ⊗ F) Y D) (joinAt H U Y) :=
  Intertwines.commute (fun X : C => legMap i U X ▷ Y) (legMap_whiskerRight_ext H.toIsLegFamily)
    (fun X => (h X).onLeft Y) (fun X => intertwines_joinAt H U X Y) fun X => by
    rw [← carry_associator_onLeft]
    exact (commute_onLeft_onRight _ _).map _

/-- What acts on the first strand commutes with the join of the second. -/
theorem commute_join (h : ActsBy i f D) :
    Commute (MappingClass.onLeft (U ⊗ F) F D) (join H U) :=
  commute H.toIsLegFamily (ActsBy.onLeft _) (actsBy_join H U) (h.commute_joinAt H)

end ActsBy

/-- An automorphism before it commutes with the prefix twist. -/
theorem commute_onLeft_prefixTwist (U : C) (x : (End U)ˣ) :
    Commute (onLeft U F x) (prefixTwist H U) :=
  (ActsBy.onLeft x).commute_prefixTwist H

/-- An automorphism of `W` commutes with the twist of a second strand with `W`. -/
theorem commute_suffixTwist_onRight {W : C} (x : (End W)ˣ) :
    Commute (suffixTwist H W) (onRight F W x) :=
  commute_of_asHom (intertwines_suffixTwist_whiskerLeft H x.1.asHom).symm

/-- An automorphism commutes with the join when it is carried over from the right of the factor. -/
theorem commute_segmentAt_onRight (U Y : C) (x : (End (F ⊗ Y))ˣ) :
    Commute (carry (α_ (U ⊗ F) F Y).symm (onRight (U ⊗ F) _ x)) (segmentAt H U Y) := by
  refine Commute.map ?_ (carry (α_ (U ⊗ F) F Y).symm)
  have h := ((commute_suffixTwist_onRight H x).symm.map (onRight U (F ⊗ (F ⊗ Y)))).map
    (carry (α_ U F (F ⊗ Y)).symm)
  rwa [carry_associator_onRight] at h

section Segment

variable [BraidedCategory C] {N : F ≅ F}
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) (hθ : IsRibbon θ)
include hN hθ

/-- The segment commutes with the automorphisms of the factor in it. -/
theorem commute_segment_middle (U : C) (x : (End F)ˣ) :
    Commute (onLeft ((U ⊗ F) ⊗ F) F (onRight (U ⊗ F) F x)) (segment H N U) :=
  ActsBy.commute H.toIsLegFamily (ActsBy.onLeft _) (actsBy_segment H hN hθ U) fun Y => by
    rw [← carry_associator_middle]
    exact commute_segmentAt_onRight H U Y _

/-- The segment commutes with the join in it. -/
theorem commute_segment_join (U : C) : Commute (join H (U ⊗ F)) (segment H N U) :=
  ActsBy.commute H.toIsLegFamily (actsBy_join H (U ⊗ F)) (actsBy_segment H hN hθ U) fun Y =>
    commute_segmentAt_onRight H U Y _

/-- The segment commutes with what acts on the strand before it. -/
theorem ActsBy.commute_segment {U : C} {f : ∀ Y : C, (End (U ⊗ Y))ˣ} {D : (End (U ⊗ F))ˣ}
    (h : ActsBy i f D) :
    Commute (MappingClass.onLeft ((U ⊗ F) ⊗ F) F (MappingClass.onLeft (U ⊗ F) F D))
      (segment H N U) :=
  ActsBy.commute H.toIsLegFamily (ActsBy.onLeft _) (actsBy_segment H hN hθ U) fun Y => by
    rw [← carry_associator_onLeft]
    exact (h.commute_joinAt H (F ⊗ Y)).map (carry (α_ (U ⊗ F) F Y).symm)

end Segment

/-- The join on a leg of the factor before it is the prefix twist of the second strand. -/
theorem intertwines_join (U X : C) :
    Intertwines (legMap i U X ▷ F)
      (carry (α_ (U ⊗ X) (ᘁX : C) F).symm (onRight (U ⊗ X) _ (prefixTwist H (ᘁX : C))))
      (join H U) :=
  Intertwines.of_family (fun Y : C => legMap i ((U ⊗ X) ⊗ (ᘁX : C)) Y)
    (legMap_ext H.toIsLegFamily) _
    ((intertwines_prefixTwist H (ᘁX : C)).after (U ⊗ X)) fun Y =>
    (((intertwines_joinAt H U X Y).onLeft (ᘁY : C)).comp (actsBy_join H U Y)).congr_hom <| by
      simp only [legMap, Category.assoc]
      rw [whisker_exchange, associator_naturality_left_assoc]

variable [BraidedCategory C] {N : F ≅ F}
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) (hθ : IsRibbon θ)

include hN hθ in
/-- The segment commutes with the join before it. -/
theorem commute_segment_join_left (U : C) :
    Commute (onLeft ((U ⊗ F) ⊗ F) F (join H U)) (segment H N U) :=
  ActsBy.commute H.toIsLegFamily (ActsBy.onLeft _) (actsBy_segment H hN hθ U) fun Y => by
    refine Intertwines.commute (fun X : C => legMap i U X ▷ F ▷ Y)
      (legMap_whiskerRight₂_ext H.toIsLegFamily) (fun X => (intertwines_join H U X).onLeft Y)
      (fun X => intertwines_segmentAt H U X Y) fun X => ?_
    have h := ((commute_twistUnit θ (X := (ᘁX : C) ⊗ (F ⊗ Y))
      (carry (α_ (ᘁX : C) F Y) (onLeft _ Y (prefixTwist H (ᘁX : C))))).map
        (onRight (U ⊗ X) ((ᘁX : C) ⊗ (F ⊗ Y)))).map
      (carry (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F Y ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ Y)).symm)
    refine (congrArg₂ Commute (units_ext ?_) rfl).mp h
    obtain ⟨p, hp⟩ : ∃ p : (ᘁX : C) ⊗ F ⟶ (ᘁX : C) ⊗ F,
      p = (prefixTwist H (ᘁX : C)).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv]
    monoidal

/-- An automorphism of the skipped factor commutes with the skip. -/
theorem commute_skip (U : C) (x : (End F)ˣ) :
    Commute (onLeft (U ⊗ F) F (onRight U F x)) (skip H U) := by
  rw [← carry_swapLast_onRight, skip]
  exact ((commute_onLeft_onRight _ _).symm).map _

end Lyubashenko.MappingClass
