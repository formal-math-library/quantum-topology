/-
The twists of segments between the handles.
-/
import Canon.Lyubashenko.Proofs.MappingClass.BraidRight

/-!
# Twists of segments

For an object `U` standing for the first handles, the twists of the segments that end at the next
one or two factors `F` act on their last strand. Their restrictions to legs are collected here.

## Main definitions

* `Lyubashenko.MappingClass.meridian`, `Lyubashenko.MappingClass.join`,
  `Lyubashenko.MappingClass.segment`, `Lyubashenko.MappingClass.skip`: the twists.

## Main results

* `Lyubashenko.MappingClass.actsBy_meridian`, `Lyubashenko.MappingClass.actsBy_join`,
  `Lyubashenko.MappingClass.actsBy_segment`, `Lyubashenko.MappingClass.actsBy_skip`: their action on
  the last strand.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} (H : HasStrandTwists θ i)

/-- The twist of the second strand of `F` with the object after it. -/
noncomputable def joinAt (U Y : C) : (End ((U ⊗ F) ⊗ Y))ˣ :=
  carry (α_ U F Y).symm (onRight U _ (suffixTwist H Y))

/-- The join is natural in the object after it. -/
theorem intertwines_joinAt_whiskerLeft (U : C) {Y Y' : C} (g : Y ⟶ Y') :
    Intertwines ((U ⊗ F) ◁ g) (joinAt H U Y) (joinAt H U Y') :=
  ((intertwines_suffixTwist_whiskerLeft H g).onRight U).carry_symm _ _
    (associator_naturality_right U F g)

/-- The join is natural in the object before it. -/
theorem intertwines_joinAt_whiskerRight {U U' : C} (f : U ⟶ U') (Y : C) :
    Intertwines ((f ▷ F) ▷ Y) (joinAt H U Y) (joinAt H U' Y) :=
  (intertwines_exchange f _).carry_symm _ _ (associator_naturality_left f F Y)

/-- The join on a leg. -/
theorem intertwines_joinAt (U X Y : C) :
    Intertwines (legMap i U X ▷ Y)
      (carry (α_ (U ⊗ X) (ᘁX : C) Y).symm (onRight (U ⊗ X) _ (twistUnit θ ((ᘁX : C) ⊗ Y))))
      (joinAt H U Y) := by
  have h := ((intertwines_suffixTwist H Y X).onRight U).carry_symm
    (α_ (U ⊗ X) (ᘁX : C) Y ≪≫ α_ U X _) (α_ U F Y) (f := legMap i U X ▷ Y) (by
      simp only [legMap, Iso.trans_hom]
      monoidal)
  refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp h
  simp [carry_val, onRight_val]

/-- The twist of the second strand of a factor and the first strand of the next. -/
noncomputable def join (U : C) : (End ((U ⊗ F) ⊗ F))ˣ :=
  carry (α_ U F F).symm (onRight U _ (innerTwist H))

/-- The join acts on the last strand. -/
theorem actsBy_join (U : C) : ActsBy i (joinAt H U) (join H U) := fun Y =>
  Intertwines.of_family (fun X : C => legMap i U X ▷ Y ▷ (ᘁY : C))
    (legMap_whiskerRight₂_ext H.toIsLegFamily) _
    (fun X => (intertwines_joinAt H U X Y).onLeft (ᘁY : C)) fun X => by
    have h := ((intertwines_innerTwist H X Y).onRight U).carry_symm
      (α_ ((U ⊗ X) ⊗ (ᘁX : C)) Y (ᘁY : C) ≪≫ α_ (U ⊗ X) (ᘁX : C) (Y ⊗ (ᘁY : C)) ≪≫
        α_ U X ((ᘁX : C) ⊗ (Y ⊗ (ᘁY : C))) ≪≫
          whiskerLeftIso U (whiskerLeftIso X (α_ (ᘁX : C) Y (ᘁY : C)).symm))
      (α_ U F F) (f := legMap i U X ▷ Y ▷ (ᘁY : C) ≫ legMap i (U ⊗ F) Y) (by
        simp only [legMap, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
          MonoidalCategory.tensorHom_def]
        monoidal)
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp h
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ ((ᘁX : C) ⊗ Y)).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal

/-- The twist of the second strand of `F` with the two objects after it. -/
noncomputable def segmentAt (U Y : C) : (End (((U ⊗ F) ⊗ F) ⊗ Y))ˣ :=
  carry (α_ (U ⊗ F) F Y).symm (joinAt H U (F ⊗ Y))

/-- The segment is natural in the last object. -/
theorem intertwines_segmentAt_whiskerLeft (U : C) {Y Y' : C} (g : Y ⟶ Y') :
    Intertwines (((U ⊗ F) ⊗ F) ◁ g) (segmentAt H U Y) (segmentAt H U Y') :=
  (intertwines_joinAt_whiskerLeft H U (F ◁ g)).carry_symm _ _
    (associator_naturality_right (U ⊗ F) F g)

/-- The segment on a leg. -/
theorem intertwines_segmentAt (U X Y : C) :
    Intertwines (legMap i U X ▷ F ▷ Y)
      (carry (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F Y ≪≫ α_ (U ⊗ X) (ᘁX : C) (F ⊗ Y)).symm
        (onRight (U ⊗ X) _ (twistUnit θ ((ᘁX : C) ⊗ (F ⊗ Y)))))
      (segmentAt H U Y) := by
  refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
    ((intertwines_joinAt H U X (F ⊗ Y)).carry_symm (α_ ((U ⊗ X) ⊗ (ᘁX : C)) F Y) (α_ (U ⊗ F) F Y)
      (associator_naturality_left (legMap i U X) F Y))
  simp [carry_val]

/-- The twist of `F`, beside `U`. -/
def meridian (N : F ≅ F) (U : C) : (End (U ⊗ F))ˣ :=
  onRight U F (unitOfIso N)

section Meridian

variable {N : F ≅ F} (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
include hN

/-- The twist of `F` acts on the last strand. -/
theorem actsBy_meridian (U : C) :
    ActsBy i (fun Y => onRight U Y (twistUnit θ Y)) (meridian N U) := fun X => by
  have h : Intertwines (i X) (onLeft X (ᘁX : C) (twistUnit θ X)) (unitOfIso N) := hN X
  refine (congrArg (Intertwines _ · _) ?_).mp
    ((intertwines_carry_symm (α_ U X (ᘁX : C)) _).comp (h.onRight U))
  exact carry_associator_middle _ _ _ _

/-- The prefix twist with nothing before it is the twist of `F`. -/
theorem prefixTwist_tensorUnit : prefixTwist H (𝟙_ C) = meridian N (𝟙_ C) := by
  refine ActsBy.unique H.toIsLegFamily (intertwines_prefixTwist H (𝟙_ C))
    ((congrArg (ActsBy i · _) (funext fun Y => units_ext ?_)).mp (actsBy_meridian hN (𝟙_ C)))
  rw [onRight_val, ← cancel_mono (λ_ Y).hom, leftUnitor_naturality]
  exact intertwines_twistUnit θ (λ_ Y).hom

variable [BraidedCategory C] (hθ : IsRibbon θ) (hi : IsLegFamily i)
include hθ hi

/-- The twist of `F` on the other strand of a leg. -/
theorem intertwines_meridian' (U X : C) :
    Intertwines (legMap i U X) (onRight (U ⊗ X) (ᘁX : C) (twistUnit θ (ᘁX : C)))
      (meridian N U) := by
  have h : Intertwines (i X) (onRight X (ᘁX : C) (twistUnit θ (ᘁX : C))) (unitOfIso N) :=
    leg_twist_dual hθ hN hi X
  refine (congrArg (Intertwines _ · _) ?_).mp
    ((intertwines_carry_symm (α_ U X (ᘁX : C)) _).comp (h.onRight U))
  exact carry_associator_onRight _ _ _ _

end Meridian

variable [BraidedCategory C]

/-- The twist of `U` and the last object, carried past the object between them. -/
def skipAt (θ : 𝟭 C ≅ 𝟭 C) (U F Y : C) : (End ((U ⊗ F) ⊗ Y))ˣ :=
  carry (swapLast U F Y).symm (onLeft (U ⊗ Y) F (twistUnit θ (U ⊗ Y)))

omit [RigidCategory C] in
/-- The crossing is natural in the last object. -/
theorem swapLast_naturality_right (U A : C) {Y Y' : C} (g : Y ⟶ Y') :
    (U ⊗ A) ◁ g ≫ (swapLast U A Y').hom = (swapLast U A Y).hom ≫ (U ◁ g) ▷ A := by
  simp only [swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    associator_naturality_right_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, braiding_naturality_right,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

omit [RigidCategory C] in
/-- The skip is natural in the last object. -/
theorem intertwines_skipAt_whiskerLeft (U F : C) {Y Y' : C} (g : Y ⟶ Y') :
    Intertwines ((U ⊗ F) ◁ g) (skipAt θ U F Y) (skipAt θ U F Y') :=
  ((intertwines_twistUnit θ (U ◁ g)).onLeft F).carry_symm _ _ (swapLast_naturality_right U F g)

/-- A leg of the last factor, past the one before it. -/
theorem legMap_swapLast (U A Y : C) :
    legMap i (U ⊗ A) Y ≫ (swapLast U A F).hom =
      (swapLast U A Y).hom ▷ (ᘁY : C) ≫ (swapLast (U ⊗ Y) A (ᘁY : C)).hom ≫ legMap i U Y ▷ A := by
  simp only [legMap, swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc, associator_naturality_right_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, braiding_naturality_right,
    braiding_tensor_right_hom]
  monoidal

/-- What acts on the last strand does so past the factor before it. -/
theorem ActsBy.past {U : C} {f : ∀ Y : C, (End (U ⊗ Y))ˣ} {D : (End (U ⊗ F))ˣ}
    (h : ActsBy i f D) (A : C) :
    ActsBy i (fun Y => carry (swapLast U A Y).symm (MappingClass.onLeft (U ⊗ Y) A (f Y)))
      (carry (swapLast U A F).symm (MappingClass.onLeft (U ⊗ F) A D)) := fun Y => by
  have h := ((intertwines_swapLast A (ᘁY : C) (f Y)).comp ((h Y).onLeft A)).carry_symm
    (whiskerRightIso (swapLast U A Y) (ᘁY : C)) (swapLast U A F)
    (f := legMap i (U ⊗ A) Y) ((legMap_swapLast U A Y).trans (by simp))
  rwa [← onLeft_carry_symm] at h

omit [BraidedCategory C] in
/-- What acts on the last strand does so after further factors. -/
theorem ActsBy.after {U : C} {f : ∀ Y : C, (End (U ⊗ Y))ˣ} {D : (End (U ⊗ F))ˣ}
    (h : ActsBy i f D) (A : C) :
    ActsBy i (fun Y => carry (α_ A U Y).symm (MappingClass.onRight A _ (f Y)))
      (carry (α_ A U F).symm (MappingClass.onRight A _ D)) := fun Y => by
  have h := ((h Y).onRight A).carry_symm (whiskerRightIso (α_ A U Y) (ᘁY : C) ≪≫ α_ A _ _)
    (α_ A U F) (f := legMap i (A ⊗ U) Y) (by
      simp only [legMap, Iso.trans_hom, whiskerRightIso_hom]
      monoidal)
  refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp h
  simp [carry_val, onLeft_val, onRight_val]

/-- The twist of `U` and the first strand of the factor after the next. -/
noncomputable def skip (U : C) : (End ((U ⊗ F) ⊗ F))ˣ :=
  carry (swapLast U F F).symm (onLeft (U ⊗ F) F (prefixTwist H U))

/-- The skip acts on the last strand. -/
theorem actsBy_skip (U : C) : ActsBy i (skipAt θ U F) (skip H U) :=
  (intertwines_prefixTwist H U).past F

/-- The twist of the second strand of a factor, the next factor and the first strand of the one
after it: by the lantern, that of its pairs of neighbours and of the outer two, with the twists of
the three taken away. -/
noncomputable def segment (N : F ≅ F) (U : C) : (End (((U ⊗ F) ⊗ F) ⊗ F))ˣ :=
  onLeft _ F (joinAt H U F) *
    carry (α_ (U ⊗ F) F F).symm (onRight (U ⊗ F) _ (prefixTwist H F)) *
    carry (swapLast (U ⊗ F) F F).symm (onLeft _ F (join H U)) *
    (onLeft _ F (onLeft _ F (meridian N U)) * onLeft _ F (onRight (U ⊗ F) F (twistUnit θ F)) *
      meridian N ((U ⊗ F) ⊗ F))⁻¹

variable {N : F ≅ F} (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hθ : IsRibbon θ)
include hN hθ

/-- The segment acts on the last strand. -/
theorem actsBy_segment (U : C) : ActsBy i (segmentAt H U) (segment H N U) := by
  refine (congrArg (ActsBy i · _) (funext fun Y => ?_)).mp
    (((((ActsBy.onLeft (joinAt H U F)).mul ((intertwines_prefixTwist H F).after (U ⊗ F))).mul
      ((actsBy_join H U).past F)).mul
      (((ActsBy.onLeft (MappingClass.onLeft _ F (meridian N U))).mul
        (ActsBy.onLeft (MappingClass.onRight (U ⊗ F) F (twistUnit θ F)))).mul
        (actsBy_meridian hN ((U ⊗ F) ⊗ F))).inv))
  refine Intertwines.unique (fun X : C => legMap i U X ▷ F ▷ Y)
    (legMap_whiskerRight₂_ext H.toIsLegFamily) _ (fun X => ?_)
    (fun X => intertwines_segmentAt H U X Y)
  set V : C := (ᘁX : C)
  set f := legMap i U X ▷ F ▷ Y with hf
  set b := α_ ((U ⊗ X) ⊗ V) F Y ≪≫ α_ (U ⊗ X) V (F ⊗ Y) ≪≫
    whiskerLeftIso (U ⊗ X) (α_ V F Y).symm with hb
  have e1 : Intertwines f
      (carry b.symm (onRight (U ⊗ X) _ (onLeft _ Y (twistUnit θ (V ⊗ F)))))
      (onLeft _ Y (joinAt H U F)) := by
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp ((intertwines_joinAt H U X F).onLeft Y)
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ (V ⊗ F)).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, hb, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, V] at *
    monoidal
  have e2 : Intertwines f
      (carry b.symm (onRight (U ⊗ X) _ (carry (α_ V F Y).symm (onRight V _ (twistUnit θ (F ⊗ Y))))))
      (carry (α_ (U ⊗ F) F Y).symm (onRight (U ⊗ F) _ (twistUnit θ (F ⊗ Y)))) := by
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
      ((intertwines_exchange (legMap i U X) (twistUnit θ (F ⊗ Y))).carry_symm
        (α_ ((U ⊗ X) ⊗ V) F Y) (α_ (U ⊗ F) F Y) (associator_naturality_left (legMap i U X) F Y))
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ (F ⊗ Y)).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onRight_val, ← hp, End.asHom, hb, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  have e3 : Intertwines f
      (carry b.symm (onRight (U ⊗ X) _ (carry (swapLast V F Y).symm
        (onLeft _ F (twistUnit θ (V ⊗ Y))))))
      (carry (swapLast (U ⊗ F) F Y).symm (onLeft _ F (joinAt H U Y))) := by
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
      (((intertwines_joinAt H U X Y).onLeft F).carry_symm
        (swapLast ((U ⊗ X) ⊗ V) F Y) (swapLast (U ⊗ F) F Y) ?_)
    · obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ (V ⊗ Y)).1.asHom := ⟨_, rfl⟩
      simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, hb, Iso.symm_inv,
        Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        swapLast, V] at *
      monoidal
    · simp only [hf, swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
  have e4 : Intertwines f
      (carry b.symm (onRight (U ⊗ X) _ (onLeft _ Y (onLeft V F (twistUnit θ V)))))
      (onLeft _ Y (onLeft _ F (meridian N U))) := by
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
      (((intertwines_meridian' hN hθ H.toIsLegFamily U X).onLeft F).onLeft Y)
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ V).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, hb, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, V] at *
    monoidal
  have e5 : Intertwines f
      (carry b.symm (onRight (U ⊗ X) _ (onLeft _ Y (onRight V F (twistUnit θ F)))))
      (onLeft _ Y (onRight (U ⊗ F) F (twistUnit θ F))) := by
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
      ((intertwines_exchange (legMap i U X) (twistUnit θ F)).onLeft Y)
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ F).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, hb, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  have e6 : Intertwines f
      (carry b.symm (onRight (U ⊗ X) _ (onRight (V ⊗ F) Y (twistUnit θ Y))))
      (onRight _ Y (twistUnit θ Y)) := by
    refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
      (intertwines_exchange (legMap i U X ▷ F) (twistUnit θ Y))
    obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ Y).1.asHom := ⟨_, rfl⟩
    simp only [carry_val, onRight_val, ← hp, End.asHom, hb, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  refine (congrArg (Intertwines _ · _) ?_).mp
    (((e1.mul e2).mul e3).mul ((e4.mul e5).mul e6).inv)
  have h := congrArg (fun x => carry b.symm (onRight (U ⊗ X) _ x)) (lantern_units' θ hθ V F Y)
  simp only [map_mul] at h
  have hT : carry b.symm (onRight (U ⊗ X) _ (twistUnit θ ((V ⊗ F) ⊗ Y))) =
      carry (α_ ((U ⊗ X) ⊗ V) F Y ≪≫ α_ (U ⊗ X) V (F ⊗ Y)).symm
        (onRight (U ⊗ X) _ (twistUnit θ (V ⊗ (F ⊗ Y)))) := by
    rw [← carry_twistUnit θ (α_ V F Y).symm]
    exact units_ext (by simp [carry_val, onRight_val, hb])
  refine (mul_inv_eq_iff_eq_mul.2 (h.symm.trans ?_)).trans hT
  simp only [mul_assoc]

end Lyubashenko.MappingClass
