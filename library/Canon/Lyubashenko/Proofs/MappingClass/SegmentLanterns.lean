/-
The curves of the lanterns at a handle braid with its loop.
-/
import Canon.Lyubashenko.Proofs.MappingClass.SegmentBraids
import Mathlib.Tactic.Group

/-!
# Lanterns at a handle

Three products of segment twists are, by the lantern of twists, twists of segments carried past a
handle; so each braids with the loop along the handle.

## Main definitions

* `Lyubashenko.MappingClass.skipSideTwist`, `Lyubashenko.MappingClass.flipPrefixTwist`,
  `Lyubashenko.MappingClass.flipSkipTwist`, `Lyubashenko.MappingClass.outerPairTwist`: the products.

## Main results

* `Lyubashenko.MappingClass.skipSideTwist_braids`,
  `Lyubashenko.MappingClass.flipPrefixTwist_braids`,
  `Lyubashenko.MappingClass.flipSkipTwist_braids`,
  `Lyubashenko.MappingClass.outerPairTwist_braids`: the braid relations.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

/-- The group algebra of the first form of the lantern. -/
theorem first_form {G : Type*} [Group G] {A B K S w : G} (hw : w = A * S * B)
    (hB : Commute w B) (hK : K = A⁻¹ * B⁻¹ * w) : K = S := by
  rw [hK, mul_assoc, ← (hB.inv_right).eq, hw]
  group

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} (H : HasStrandTwists θ i)
  (hθ : IsRibbon θ) {N : F ≅ F} (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)

/-- The lantern round the first handles and the next side. -/
noncomputable def skipSideTwist (N : F ≅ F) (U : C) : (End ((U ⊗ F) ⊗ F))ˣ :=
  (join H U)⁻¹ * (onLeft (U ⊗ F) F (twistUnit θ (U ⊗ F)))⁻¹ *
    (onLeft (U ⊗ F) F (prefixTwist H U) * onLeft (U ⊗ F) F (meridian N U) *
      (meridian N (U ⊗ F) * prefixTwist H (U ⊗ F)))

include hθ hN in
/-- The lantern acts on the last strand as a prefix twist carried past the factor before it. -/
theorem actsBy_skipSideTwist (U : C) :
    ActsBy i (fun Y => carry (swapLast U F Y).symm (prefixTwist H (U ⊗ Y)))
      (skipSideTwist H N U) := by
  refine (congrArg (ActsBy i · _) (funext fun Y => ?_)).mp
    ((((actsBy_join H U).inv.mul (ActsBy.onLeft (twistUnit θ (U ⊗ F))).inv)).mul
      (((ActsBy.onLeft (prefixTwist H U)).mul (ActsBy.onLeft (meridian N U))).mul
        ((actsBy_meridian hN (U ⊗ F)).mul (intertwines_prefixTwist H (U ⊗ F)))))
  refine Intertwines.unique (fun X : C => legMap i U X ▷ Y)
    (legMap_whiskerRight_ext H.toIsLegFamily)
    (fun X => carry (swapLast (U ⊗ X) (ᘁX : C) Y).symm
      (onLeft _ (ᘁX : C) (twistUnit θ ((U ⊗ X) ⊗ Y))))
    (fun X => ?_) fun X => ?_
  · have h := (((intertwines_joinAt H U X Y).inv.mul
      (((intertwines_twistUnit θ (legMap i U X)).onLeft Y).inv))).mul
      ((((intertwines_prefixTwist H U X).onLeft Y).mul
        ((intertwines_meridian' hN hθ H.toIsLegFamily U X).onLeft Y)).mul
        ((intertwines_exchange (legMap i U X) (twistUnit θ Y)).mul
          (intertwines_twistUnit θ (legMap i U X ▷ Y))))
    refine (congrArg (Intertwines _ · _) ?_).mp h
    set P := onLeft _ Y (onLeft (U ⊗ X) (ᘁX : C) (twistUnit θ (U ⊗ X)))
    set Q := onLeft _ Y (onRight (U ⊗ X) (ᘁX : C) (twistUnit θ (ᘁX : C)))
    set S := onRight ((U ⊗ X) ⊗ (ᘁX : C)) Y (twistUnit θ Y)
    set A := twistUnit θ (((U ⊗ X) ⊗ (ᘁX : C)) ⊗ Y)
    have hT : P * Q * (S * A) = A * P * Q * S := by
      rw [← mul_assoc, (commute_twistUnit θ (P * Q * S)).eq, ← mul_assoc, ← mul_assoc]
    rw [hT, lantern_units' θ hθ]
    group
  · refine (((intertwines_twistUnit θ (swapLast U X Y).hom).onLeft (ᘁX : C)).comp
      (intertwines_prefixTwist H (U ⊗ Y) X)).carry_symm _ _ ?_
    simp only [legMap, swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    calc _ = 𝟙 _ ⊗≫ U ◁ (i X ▷ Y ≫ (β_ F Y).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ U ◁ ((β_ (X ⊗ (ᘁX : C)) Y).hom ≫ Y ◁ i X) ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_left]
      _ = _ := by rw [braiding_tensor_left_hom]; monoidal

variable (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) {m : F ⊗ F ⟶ F}
  (hm : IsLegMul i m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
  (hΛ : IsTwoSidedIntegral m e Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))
  {M : F ≅ F} (hM : M.hom = insert m (Λ ≫ N.inv))

include hθ hm hN hN' he hΛ hd hM in
/-- The lantern round the first handles and the next side braids with the loop. -/
theorem skipSideTwist_braids (U : C) :
    Braids (skipSideTwist H N U) (onLeft (U ⊗ F) F (onRight U F (unitOfIso M))) :=
  ActsBy.braids H.toIsLegFamily (actsBy_skipSideTwist H hθ hN U) (ActsBy.onLeft _) fun Y => by
    rw [← carry_swapLast_onRight]
    exact (prefixTwist_braids H hθ hN hN' hm he hΛ hd hM (U ⊗ Y)).map _

/-- The lantern of a prefix and its handle. -/
noncomputable def flipPrefixTwist (N : F ≅ F) (U : C) : (End (U ⊗ F))ˣ :=
  (prefixTwist H U)⁻¹ * (onRight U F (twistUnit θ F))⁻¹ * (meridian N U * meridian N U) *
    (onLeft U F (twistUnit θ U) * twistUnit θ (U ⊗ F))

include hθ hN in
/-- The lantern of a prefix and its handle is a suffix twist carried past the first handles. -/
theorem flipPrefixTwist_eq (U : C) :
    flipPrefixTwist H N U = carry (β_ U F).symm (suffixTwist H U) := by
  refine Intertwines.unique (fun X : C => legMap i U X) (legMap_ext H.toIsLegFamily)
    (fun X => carry (swapFirst U X (ᘁX : C)).symm (onRight X _ (twistUnit θ (U ⊗ (ᘁX : C)))))
    (fun X => ?_) fun X => ?_
  · set V : C := (ᘁX : C)
    have hq : Intertwines (legMap i U X) (carry (α_ U X V).symm (onRight U _ (twistUnit θ (X ⊗ V))))
        (onRight U F (twistUnit θ F)) :=
      (intertwines_carry_symm (α_ U X V) _).comp ((intertwines_twistUnit θ (i X)).onRight U)
    have h := (((intertwines_prefixTwist H U X).inv.mul hq.inv).mul
      ((actsBy_meridian hN U X).mul (intertwines_meridian' hN hθ H.toIsLegFamily U X))).mul
      ((ActsBy.onLeft (twistUnit θ U) X).mul (intertwines_twistUnit θ (legMap i U X)))
    refine (congrArg (Intertwines _ · _) ?_).mp h
    set A := twistUnit θ ((U ⊗ X) ⊗ V)
    set P := onLeft (U ⊗ X) V (onLeft U X (twistUnit θ U))
    set Q := onLeft (U ⊗ X) V (onRight U X (twistUnit θ X))
    set S := onRight (U ⊗ X) V (twistUnit θ V)
    have hPQ : Commute P Q := (commute_onLeft_onRight _ _).map _
    have hPS : Commute P S := commute_onLeft_onRight _ _
    have hw : Q * S * (P * A) = A * P * Q * S := by
      rw [← mul_assoc, (commute_twistUnit θ (Q * S * P)).eq, (hPQ.mul_right hPS).symm.eq]
      simp only [mul_assoc]
      rfl
    refine first_form (lantern_units θ hθ U X V) ?_ (by rw [mul_assoc, hw])
    refine ((Commute.mul_left ?_ ?_).mul_left ?_).mul_left ?_
    · exact (commute_twistUnit θ _).symm
    · simp only [← carry_associator_onLeft]
      exact (commute_onLeft_onRight _ _).map _
    · simp only [← carry_associator_middle]
      exact ((commute_twistUnit θ _).map _).map _
    · simp only [← carry_associator_onRight]
      exact ((commute_twistUnit θ _).map _).map _
  · refine (((intertwines_twistUnit θ (β_ U (ᘁX : C)).hom).onRight X).comp
      (intertwines_suffixTwist H U X)).carry_symm _ _ ?_
    simp only [legMap, swapFirst, Iso.trans_hom, whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ (U ◁ i X ≫ (β_ U F).hom) := by monoidal
      _ = 𝟙 _ ⊗≫ ((β_ U (X ⊗ (ᘁX : C))).hom ≫ i X ▷ U) := by rw [braiding_naturality_right]
      _ = _ := by rw [braiding_tensor_right_hom]; monoidal

include hθ hm hN hN' he hΛ hd hM in
/-- The lantern of a prefix and its handle braids with the loop. -/
theorem flipPrefixTwist_braids (U : C) :
    Braids (flipPrefixTwist H N U) (onRight U F (unitOfIso M)) := by
  rw [flipPrefixTwist_eq H hθ hN]
  refine (congrArg (Braids _) (units_ext ?_)).mp
    ((suffixTwist_braids H hθ hN hN' hm he hΛ hd hM U).map (carry (β_ U F).symm))
  simp [carry_val, onLeft_val, onRight_val]

/-- The lantern of the block round a handle. -/
noncomputable def flipSkipTwist (N : F ≅ F) (U : C) : (End ((U ⊗ F) ⊗ F))ˣ :=
  (skipSideTwist H N U)⁻¹ * (onLeft (U ⊗ F) F (onRight U F (twistUnit θ F)))⁻¹ *
    (onLeft (U ⊗ F) F (meridian N U) * onLeft (U ⊗ F) F (meridian N U)) *
    (skip H U * prefixTwist H (U ⊗ F))

include hθ hm hN hN' he hΛ hd hM in
/-- The lantern of the block round a handle braids with the loop. -/
theorem flipSkipTwist_braids (U : C) :
    Braids (flipSkipTwist H N U) (onLeft (U ⊗ F) F (onRight U F (unitOfIso M))) := by
  refine ActsBy.braids H.toIsLegFamily
    (((((actsBy_skipSideTwist H hθ hN U).inv.mul
      (ActsBy.onLeft (onRight U F (twistUnit θ F))).inv).mul
        ((ActsBy.onLeft (meridian N U)).mul (ActsBy.onLeft (meridian N U)))).mul
          ((actsBy_skip H U).mul (intertwines_prefixTwist H (U ⊗ F)))))
    (ActsBy.onLeft _) fun Y => ?_
  simp only [meridian, skipAt, ← carry_swapLast_onRight]
  rw [← carry_twistUnit θ (swapLast U F Y).symm]
  simp only [← map_mul (carry (swapLast U F Y).symm), ← map_inv (carry (swapLast U F Y).symm)]
  exact (flipPrefixTwist_braids H hθ hN hN' hm he hΛ hd hM (U ⊗ Y)).map
    (carry (swapLast U F Y).symm)

/-- The lantern round the first and last of the three small holes at a handle. -/
noncomputable def outerPairTwist (N : F ≅ F) (U : C) : (End (((U ⊗ F) ⊗ F) ⊗ F))ˣ :=
  (onLeft _ F (prefixTwist H (U ⊗ F)))⁻¹ *
    (prefixTwist H ((U ⊗ F) ⊗ F) * onLeft _ F (onLeft _ F (prefixTwist H U)) *
      onLeft _ F (join H U) * join H (U ⊗ F)) * (segment H N U)⁻¹

/-- The same on a leg of the factor before the handle. -/
noncomputable def outerPairAt (P Q Y : C) : (End (((P ⊗ Q) ⊗ F) ⊗ Y))ˣ :=
  (onLeft _ Y (prefixTwist H (P ⊗ Q)))⁻¹ *
    (twistUnit θ (((P ⊗ Q) ⊗ F) ⊗ Y) *
      onLeft _ Y (onLeft _ F (onLeft P Q (twistUnit θ P))) *
      onLeft _ Y (carry (α_ P Q F).symm (onRight P _ (prefixTwist H Q))) *
      joinAt H (P ⊗ Q) Y) *
    (carry (α_ (P ⊗ Q) F Y ≪≫ α_ P Q (F ⊗ Y)).symm
      (onRight P _ (twistUnit θ (Q ⊗ (F ⊗ Y)))))⁻¹

/-- The first object carried past the middle two. -/
def swapOuter (P Q F Y : C) : ((P ⊗ Q) ⊗ F) ⊗ Y ≅ Q ⊗ (F ⊗ (P ⊗ Y)) :=
  whiskerRightIso (α_ P Q F ≪≫ β_ P (Q ⊗ F)) Y ≪≫ α_ (Q ⊗ F) P Y ≪≫ α_ Q F (P ⊗ Y)

include hθ in
/-- On a leg the lantern is a suffix twist carried past the middle two. -/
theorem outerPairAt_eq (P Q Y : C) :
    outerPairAt H P Q Y =
      carry (swapOuter P Q F Y).symm (onRight Q _ (suffixTwist H (P ⊗ Y))) := by
  refine Intertwines.unique (fun X : C => legMap i (P ⊗ Q) X ▷ Y)
    (legMap_whiskerRight_ext H.toIsLegFamily)
    (fun X => carry (α_ ((P ⊗ Q) ⊗ X) (ᘁX : C) Y ≪≫
        whiskerRightIso (α_ P Q X) ((ᘁX : C) ⊗ Y)).symm
      (carry (swapFirst P (Q ⊗ X) ((ᘁX : C) ⊗ Y)).symm
        (onRight (Q ⊗ X) _ (twistUnit θ (P ⊗ ((ᘁX : C) ⊗ Y))))))
    (fun X => ?_) fun X => ?_
  · set V : C := (ᘁX : C)
    set a := α_ ((P ⊗ Q) ⊗ X) V Y ≪≫ whiskerRightIso (α_ P Q X) (V ⊗ Y) with ha
    set f := legMap i (P ⊗ Q) X ▷ Y with hf
    have e1 : Intertwines f
        (carry a.symm (onLeft _ (V ⊗ Y) (twistUnit θ (P ⊗ (Q ⊗ X)))))
        (onLeft _ Y (prefixTwist H (P ⊗ Q))) := by
      refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
        ((intertwines_prefixTwist H (P ⊗ Q) X).onLeft Y)
      beta_reduce
      rw [← carry_twistUnit θ (α_ P Q X).symm]
      obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ (P ⊗ (Q ⊗ X))).1.asHom := ⟨_, rfl⟩
      simp only [carry_val, onLeft_val, ← hp, End.asHom, ha, Iso.symm_inv, Iso.symm_hom,
        Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      monoidal
    have e2 : Intertwines f (carry a.symm (twistUnit θ _))
        (twistUnit θ (((P ⊗ Q) ⊗ F) ⊗ Y)) := by
      rw [carry_twistUnit]
      exact intertwines_twistUnit θ f
    have e3 : Intertwines f
        (carry a.symm (onLeft _ (V ⊗ Y) (onLeft P (Q ⊗ X) (twistUnit θ P))))
        (onLeft _ Y (onLeft _ F (onLeft P Q (twistUnit θ P)))) := by
      refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
        ((ActsBy.onLeft (onLeft P Q (twistUnit θ P)) X).onLeft Y)
      obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ P).1.asHom := ⟨_, rfl⟩
      simp only [carry_val, onLeft_val, ← hp, End.asHom, ha, Iso.symm_inv, Iso.symm_hom,
        Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      monoidal
    have e4 : Intertwines f
        (carry a.symm (onLeft _ (V ⊗ Y) (onRight P (Q ⊗ X) (twistUnit θ (Q ⊗ X)))))
        (onLeft _ Y (carry (α_ P Q F).symm (onRight P _ (prefixTwist H Q)))) := by
      refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
        (((intertwines_prefixTwist H Q).after P X).onLeft Y)
      obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ (Q ⊗ X)).1.asHom := ⟨_, rfl⟩
      simp only [carry_val, onLeft_val, onRight_val, ← hp, End.asHom, ha, Iso.symm_inv,
        Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      monoidal
    have e5 : Intertwines f (carry a.symm (onRight _ (V ⊗ Y) (twistUnit θ (V ⊗ Y))))
        (joinAt H (P ⊗ Q) Y) := by
      refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp
        (intertwines_joinAt H (P ⊗ Q) X Y)
      obtain ⟨p, hp⟩ : ∃ p, p = (twistUnit θ (V ⊗ Y)).1.asHom := ⟨_, rfl⟩
      simp only [carry_val, onRight_val, ← hp, End.asHom, ha, Iso.symm_inv, Iso.symm_hom,
        Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, V] at *
      monoidal
    have e6 : Intertwines f
        (carry a.symm (carry (α_ P (Q ⊗ X) (V ⊗ Y)).symm
          (onRight P _ (twistUnit θ ((Q ⊗ X) ⊗ (V ⊗ Y))))))
        (carry (α_ (P ⊗ Q) F Y ≪≫ α_ P Q (F ⊗ Y)).symm
          (onRight P _ (twistUnit θ (Q ⊗ (F ⊗ Y))))) := by
      have h := ((intertwines_twistUnit θ ((α_ Q X (V ⊗ Y)).hom ≫
        Q ◁ ((α_ X V Y).inv ≫ i X ▷ Y))).onRight P).carry_symm (a ≪≫ α_ P (Q ⊗ X) (V ⊗ Y))
        (α_ (P ⊗ Q) F Y ≪≫ α_ P Q (F ⊗ Y)) (f := f) (by
          simp only [hf, ha, legMap, Iso.trans_hom, whiskerRightIso_hom]
          monoidal)
      refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp h
      simp [carry_val]
    refine (congrArg (Intertwines _ · _) ?_).mp
      ((e1.inv.mul (((e2.mul e3).mul e4).mul e5)).mul e6.inv)
    simp only [← map_mul, ← map_inv]
    refine congrArg _ ?_
    rw [lantern_units θ hθ P (Q ⊗ X) (V ⊗ Y)]
    simp only [map_inv, V]
    group
  · set V : C := (ᘁX : C)
    have hg := ((intertwines_twistUnit θ
        ((α_ P V Y).inv ≫ (β_ P V).hom ▷ Y ≫ (α_ V P Y).hom)).onRight (Q ⊗ X)).comp
      ((intertwines_carry_symm (α_ Q X (V ⊗ (P ⊗ Y))) _).comp
        ((intertwines_suffixTwist H (P ⊗ Y) X).onRight Q) |> fun h => by
        rwa [carry_associator_onRight] at h)
    have h := hg.carry_symm
      ((α_ ((P ⊗ Q) ⊗ X) V Y ≪≫ whiskerRightIso (α_ P Q X) (V ⊗ Y)) ≪≫
        swapFirst P (Q ⊗ X) (V ⊗ Y))
      (swapOuter P Q F Y) (f := legMap i (P ⊗ Q) X ▷ Y) ?_
    · refine (congrArg (Intertwines _ · _) (units_ext ?_)).mp h
      simp [carry_val, onRight_val, V]
    simp only [legMap, swapFirst, swapOuter, Iso.trans_hom, whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ (P ◁ Q ◁ i X ≫ (β_ P (Q ⊗ F)).hom) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((β_ P (Q ⊗ (X ⊗ V))).hom ≫ (Q ◁ i X) ▷ P) ▷ Y ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_right]
      _ = _ := by
          rw [braiding_tensor_right_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
          monoidal

include hθ hm hN hN' he hΛ hd hM in
/-- The lantern round the outer small holes braids with the loop at the handle. -/
theorem outerPairTwist_braids (U : C) :
    Braids (outerPairTwist H N U)
      (onLeft ((U ⊗ F) ⊗ F) F (onRight (U ⊗ F) F (unitOfIso M))) := by
  refine ActsBy.braids H.toIsLegFamily
    (((ActsBy.onLeft (prefixTwist H (U ⊗ F))).inv.mul
      ((((intertwines_prefixTwist H ((U ⊗ F) ⊗ F)).mul
        (ActsBy.onLeft (onLeft _ F (prefixTwist H U)))).mul (ActsBy.onLeft (join H U))).mul
          (actsBy_join H (U ⊗ F)))).mul (actsBy_segment H hN hθ U).inv)
    (ActsBy.onLeft _) fun Y => ?_
  refine Intertwines.braids (fun X : C => legMap i U X ▷ F ▷ Y)
    (legMap_whiskerRight₂_ext H.toIsLegFamily)
    (u := fun X => outerPairAt H (U ⊗ X) (ᘁX : C) Y)
    (fun X => ((((intertwines_prefixTwist_whiskerRight H (legMap i U X)).onLeft Y).inv).mul
      ((((intertwines_twistUnit θ _).mul
        (((intertwines_prefixTwist H U X).onLeft F).onLeft Y)).mul
        ((intertwines_join H U X).onLeft Y)).mul
        (intertwines_joinAt_whiskerRight H (legMap i U X) Y))).mul
        (intertwines_segmentAt H U X Y).inv)
    (fun X => (intertwines_exchange (legMap i U X) (unitOfIso M)).onLeft Y) fun X => ?_
  rw [outerPairAt_eq H hθ]
  refine (congrArg (Braids _) (units_ext ?_)).mp
    ((suffixTwist_braids H hθ hN hN' hm he hΛ hd hM ((U ⊗ X) ⊗ Y)).map
      ((carry (swapOuter (U ⊗ X) (ᘁX : C) F Y).symm).comp (onRight (ᘁX : C) _)))
  obtain ⟨q, hq⟩ : ∃ q : F ⟶ F, q = M.hom := ⟨_, rfl⟩
  set P : C := U ⊗ X
  set Q : C := (ᘁX : C)
  show (swapOuter P Q F Y).hom ≫ Q ◁ M.hom ▷ (P ⊗ Y) ≫ (swapOuter P Q F Y).inv =
    ((P ⊗ Q) ◁ M.hom) ▷ Y
  rw [← hq, ← cancel_mono (swapOuter P Q F Y).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [swapOuter, Iso.trans_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((β_ P (Q ⊗ F)).hom ≫ (Q ◁ q) ▷ P) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ Q ◁ q ≫ (β_ P (Q ⊗ F)).hom) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_right]
    _ = _ := by monoidal

end Lyubashenko.MappingClass
