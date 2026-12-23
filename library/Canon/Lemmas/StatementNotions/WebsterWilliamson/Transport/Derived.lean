import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Isogenies
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Equivalences of derived categories

An equivalence of abelian categories induces an equivalence of the bounded below derived categories.

## Main results

* `WebsterWilliamson.ObjectProperty.inverseImage_triangEnvelope`: generators of triangulated
  subcategories in equivalent categories.
* `WebsterWilliamson.nonempty_rightDerivedFunctorPlus_comp_iso`: right derived functors on
  equivalent categories.
-/

open CategoryTheory Functor Limits Pretriangulated DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

/-- Iterated functors that correspond to each other. -/
theorem nonempty_foldr_obj_iso {C D ι : Type*} [Category* C] [Category* D] (Φ : C ⥤ D)
    {G : ι → C ⥤ C} {G' : ι → D ⥤ D} (e : ∀ a, Nonempty (G a ⋙ Φ ≅ Φ ⋙ G' a)) (L : List ι) (X : C) :
    Nonempty (Φ.obj (L.foldr (fun a ↦ (G a).obj) X) ≅ L.foldr (fun a ↦ (G' a).obj) (Φ.obj X)) := by
  induction L with
  | nil => exact ⟨Iso.refl _⟩
  | cons a L h => exact ⟨(e a).some.app _ ≪≫ (G' a).mapIso h.some⟩

section Envelope

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C]
  [Pretriangulated D] [IsTriangulated C] [IsTriangulated D] (Φ : C ⥤ D) [Φ.CommShift ℤ]
  [Φ.IsTriangulated] [Φ.IsEquivalence]

/-- The triangulated subcategories that corresponding objects of equivalent categories generate
correspond to each other. -/
theorem ObjectProperty.inverseImage_triangEnvelope (P : ObjectProperty D) [P.Nonempty]
    [P.IsClosedUnderIsomorphisms] :
    P.triangEnvelope.inverseImage Φ = (P.inverseImage Φ).triangEnvelope := by
  have : (P.inverseImage Φ).Nonempty := by
    obtain ⟨Y, hY⟩ := ‹P.Nonempty›
    exact ⟨Φ.objPreimage Y, P.prop_of_iso (Φ.objObjPreimageIso Y).symm hY⟩
  apply le_antisymm
  · have : ((P.inverseImage Φ).triangEnvelope.map Φ).IsStableUnderRetracts := ⟨by
      rintro X Y r ⟨Z, hZ, ⟨e⟩⟩
      let r' : Retract (Φ.objPreimage X) Z :=
        ⟨Φ.preimage ((Φ.objObjPreimageIso X).hom ≫ r.i ≫ e.inv),
          Φ.preimage (e.hom ≫ r.r ≫ (Φ.objObjPreimageIso X).inv), Φ.map_injective (by simp)⟩
      exact ⟨_, ObjectProperty.prop_of_retract _ r' hZ, ⟨Φ.objObjPreimageIso X⟩⟩⟩
    have h : P.triangEnvelope ≤ (P.inverseImage Φ).triangEnvelope.map Φ :=
      (ObjectProperty.triangEnvelope_le_iff _).2 fun Y hY ↦ ⟨Φ.objPreimage Y,
        (P.inverseImage Φ).le_triangEnvelope _ (P.prop_of_iso (Φ.objObjPreimageIso Y).symm hY),
          ⟨Φ.objObjPreimageIso Y⟩⟩
    intro X hX
    obtain ⟨Y, hY, ⟨e⟩⟩ := h _ hX
    exact ObjectProperty.prop_of_iso _ (Φ.preimageIso e) hY
  · have : (P.triangEnvelope.inverseImage Φ).IsStableUnderRetracts :=
      ⟨fun r h ↦ P.triangEnvelope.prop_of_retract (r.map Φ) h⟩
    exact (ObjectProperty.triangEnvelope_le_iff _).2 fun X hX ↦ P.le_triangEnvelope _ hX

end Envelope

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (T : A ⥤ B) [T.Additive] [T.IsEquivalence]

/-- An equivalence of abelian categories induces an equivalence of the bounded below derived
categories. -/
instance : T.mapDerivedPlus.IsEquivalence := by
  have : T.inv.Additive := have : T.asEquivalence.functor.Additive := ‹_›
    T.asEquivalence.inverse_additive
  have h₁ : PreservesFiniteLimits (T ⋙ T.inv) := inferInstance
  have h₂ : PreservesFiniteColimits (T ⋙ T.inv) := inferInstance
  have h₃ : PreservesFiniteLimits (T.inv ⋙ T) := inferInstance
  have h₄ : PreservesFiniteColimits (T.inv ⋙ T) := inferInstance
  let e₁ : 𝟭 A ≅ T ⋙ T.inv := T.asEquivalence.unitIso
  let e₂ : T.inv ⋙ T ≅ 𝟭 B := T.asEquivalence.counitIso
  exact (CategoryTheory.Equivalence.mk T.mapDerivedPlus T.inv.mapDerivedPlus
    ((Functor.mapDerivedPlusId A).symm ≪≫ NatIso.mapDerivedPlus e₁ ≪≫ T.mapDerivedPlusComp T.inv)
    ((T.inv.mapDerivedPlusComp T).symm ≪≫ NatIso.mapDerivedPlus e₂ ≪≫
      Functor.mapDerivedPlusId B)).isEquivalence_functor

/-- Corresponding objects of equivalent abelian categories generate corresponding triangulated
subcategories of the derived categories. -/
theorem inverseImage_triangEnvelope_singleFunctor (P : ObjectProperty B) [P.Nonempty]
    [P.IsClosedUnderIsomorphisms] :
    (P.map (Plus.singleFunctor B 0)).triangEnvelope.inverseImage T.mapDerivedPlus =
      ((P.inverseImage T).map (Plus.singleFunctor A 0)).triangEnvelope := by
  rw [ObjectProperty.inverseImage_triangEnvelope,
    ObjectProperty.map_inverseImage_of_iso (singlePlusIso T)]

variable [EnoughInjectives A] [EnoughInjectives B] {G : A ⥤ A} {G' : B ⥤ B} [G.Additive]
  [G'.Additive] [PreservesFiniteLimits G]

/-- Corresponding endofunctors of equivalent abelian categories have corresponding right derived
functors. -/
theorem nonempty_rightDerivedFunctorPlus_comp_iso (e : G ⋙ T ≅ T ⋙ G') :
    Nonempty (G.rightDerivedFunctorPlus ⋙ T.mapDerivedPlus ≅
      T.mapDerivedPlus ⋙ G'.rightDerivedFunctorPlus) :=
  have : PreservesFiniteLimits G' := preservesFiniteLimits_of_natIso
    (isoWhiskerLeft T.inv e ≪≫ isoWhiskerRight T.asEquivalence.counitIso G')
  nonempty_rightDerived_mapDerivedPlus_iso e fun X _ ↦ (T.asEquivalence.map_injective_iff X).2 ‹_›

end WebsterWilliamson
