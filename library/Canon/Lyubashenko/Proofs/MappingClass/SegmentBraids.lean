/-
Twists of segments that cross the loop along a leg once braid with it.
-/
import Canon.Lyubashenko.Proofs.MappingClass.SegmentCommute
import Canon.TensorCat.ThreeModular

/-!
# Twists and loops that cross once

The braid relations of the loop along a leg with the twists of the segments ending at it.

## Main results

* `Lyubashenko.MappingClass.prefixTwist_braids`, `Lyubashenko.MappingClass.join_braids`,
  `Lyubashenko.MappingClass.join_braids'`, `Lyubashenko.MappingClass.segment_braids`,
  `Lyubashenko.MappingClass.segment_braids'`, `Lyubashenko.MappingClass.skip_braids`: the
  relations.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F} {θ : 𝟭 C ≅ 𝟭 C}
  (H : HasStrandTwists θ i) (hθ : IsRibbon θ) {N : F ≅ F}
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) (hm : IsLegMul i m)
  {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
  (hΛ : IsTwoSidedIntegral m e Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))
  {M : F ≅ F} (hM : M.hom = insert m (Λ ≫ N.inv))

include hθ hm hN hN' he hΛ hd hM

/-- The prefix twist braids with the loop after it. -/
theorem prefixTwist_braids (U : C) :
    Braids (prefixTwist H U) (onRight U F (unitOfIso M)) := by
  refine braids_of_asHom ?_
  have h := braid_left H hθ hN hN' hm he hΛ.2 hd U
  rw [← hM] at h
  exact h.symm

omit hM in
include H in
/-- The braid relation of the twist of `F` and the loop. -/
theorem twist_braid_insert :
    N.hom ≫ insert m (Λ ≫ N.inv) ≫ N.hom =
      insert m (Λ ≫ N.inv) ≫ N.hom ≫ insert m (Λ ≫ N.inv) := by
  have h := braid_left H hθ hN hN' hm he hΛ.2 hd (𝟙_ C)
  rw [prefixTwist_tensorUnit H hN,
    show (meridian N (𝟙_ C)).1.asHom = 𝟙_ C ◁ N.hom from rfl] at h
  simp only [← MonoidalCategory.whiskerLeft_comp] at h
  exact (MonoidalCategory.whiskerLeft_iff _ _).1 h.symm

/-- The twist of a second strand braids with the loop before it. -/
theorem suffixTwist_braids (W : C) :
    Braids (suffixTwist H W) (onLeft F W (unitOfIso M)) := by
  refine braids_of_asHom ?_
  have h := braid_right H hθ hN hN' hm he hΛ.1 hd W
  rw [← hM] at h
  exact h.symm

/-- The join braids with the loop before it, at each object. -/
theorem joinAt_braids (U Y : C) :
    Braids (joinAt H U Y) (onLeft (U ⊗ F) Y (onRight U F (unitOfIso M))) := by
  rw [← carry_associator_middle]
  exact (suffixTwist_braids H hθ hN hN' hm he hΛ hd hM Y).map
    ((carry (α_ U F Y).symm).comp (onRight U (F ⊗ Y)))

/-- The join braids with the loop before it. -/
theorem join_braids (U : C) :
    Braids (join H U) (onLeft (U ⊗ F) F (onRight U F (unitOfIso M))) :=
  ActsBy.braids H.toIsLegFamily (actsBy_join H U) (ActsBy.onLeft _) fun Y =>
    joinAt_braids H hθ hN hN' hm he hΛ hd hM U Y

/-- The join braids with the loop after it. -/
theorem join_braids' (U : C) :
    Braids (join H U) (onRight (U ⊗ F) F (unitOfIso M)) :=
  Intertwines.braids (fun X : C => legMap i U X ▷ F) (legMap_whiskerRight_ext H.toIsLegFamily)
    (intertwines_join H U) (fun X => intertwines_exchange (legMap i U X) _) fun X => by
    rw [← carry_associator_onRight (U ⊗ X) (ᘁX : C) F]
    exact (prefixTwist_braids H hθ hN hN' hm he hΛ hd hM (ᘁX : C)).map
      ((carry (α_ (U ⊗ X) (ᘁX : C) F).symm).comp (onRight (U ⊗ X) _))

/-- The segment braids with the loop before it. -/
theorem segment_braids (U : C) :
    Braids (segment H N U)
      (onLeft ((U ⊗ F) ⊗ F) F (onLeft (U ⊗ F) F (onRight U F (unitOfIso M)))) :=
  ActsBy.braids H.toIsLegFamily (actsBy_segment H hN hθ U) (ActsBy.onLeft _) fun Y => by
    rw [← carry_associator_onLeft]
    exact (joinAt_braids H hθ hN hN' hm he hΛ hd hM U (F ⊗ Y)).map (carry (α_ (U ⊗ F) F Y).symm)

omit hN' hm he hΛ hd hM in
/-- The twist of an object, the factor and its first strand, read as a prefix twist. -/
theorem intertwines_segment (U X : C) :
    Intertwines (legMap i U X ▷ F ▷ F)
      (carry (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F F ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ F) ≪≫
          whiskerLeftIso (U ⊗ X) (α_ (ᘁX : C) F F).symm).symm
        (onRight (U ⊗ X) _ (prefixTwist H ((ᘁX : C) ⊗ F))))
      (segment H N U) := by
  refine Intertwines.of_family (fun Y : C => legMap i (((U ⊗ X) ⊗ (ᘁX : C)) ⊗ F) Y)
    (legMap_ext H.toIsLegFamily)
    (fun Y => onLeft _ (ᘁY : C) (carry
      (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F Y ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ Y)).symm
        (onRight (U ⊗ X) _ (twistUnit θ ((ᘁX : C) ⊗ (F ⊗ Y))))))
    (fun Y => ?_) fun Y => ?_
  · have h := (((intertwines_twistUnit θ (α_ (ᘁX : C) F Y).inv).onLeft (ᘁY : C)).comp
      (intertwines_prefixTwist H ((ᘁX : C) ⊗ F) Y)).onRight (U ⊗ X)
    have h' := h.carry_symm
      (whiskerRightIso (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F Y ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ Y)) (ᘁY : C) ≪≫
        α_ (U ⊗ X) _ _)
      (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F F ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ F) ≪≫
        whiskerLeftIso (U ⊗ X) (α_ (ᘁX : C) F F).symm)
      (f := legMap i (((U ⊗ X) ⊗ (ᘁX : C)) ⊗ F) Y) (by
        simp only [legMap, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
        monoidal)
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp h'
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ ((ᘁX : C) ⊗ (F ⊗ Y))).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    monoidal
  · refine (((intertwines_segmentAt H U X Y).onLeft (ᘁY : C)).comp
      (actsBy_segment H hN hθ U Y)).congr_hom ?_
    simp only [legMap, Category.assoc]
    rw [whisker_exchange, associator_naturality_left_assoc]

/-- The segment braids with the loop after it. -/
theorem segment_braids' (U : C) :
    Braids (segment H N U) (onRight ((U ⊗ F) ⊗ F) F (unitOfIso M)) :=
  Intertwines.braids (fun X : C => legMap i U X ▷ F ▷ F) (legMap_whiskerRight₂_ext H.toIsLegFamily)
    (intertwines_segment H hθ hN U) (fun X => intertwines_exchange (legMap i U X ▷ F) _) fun X => by
    have h := ((prefixTwist_braids H hθ hN hN' hm he hΛ hd hM ((ᘁX : C) ⊗ F)).map
      (onRight (U ⊗ X) _)).map
      (carry (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F F ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ F) ≪≫
          whiskerLeftIso (U ⊗ X) (α_ (ᘁX : C) F F).symm).symm)
    refine (congrArg (Braids _) (units_ext ?_)).mp h
    simp [carry_val, onRight_val]

/-- The skip braids with the loop after it. -/
theorem skip_braids (U : C) : Braids (skip H U) (onRight (U ⊗ F) F (unitOfIso M)) := by
  rw [skip, ← carry_swapLast_onLeft]
  exact (prefixTwist_braids H hθ hN hN' hm he hΛ hd hM U).map
    ((carry (swapLast U F F).symm).comp (onLeft (U ⊗ F) F))

end Lyubashenko.MappingClass
