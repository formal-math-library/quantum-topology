/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.BoundedImage
import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.LoopCoproduct.SliceFunctor

/-!
# Exact functors that are a direct image on holonomic modules

Let `i : X ⟶ T` be a closed immersion of smooth varieties and `Φ` an exact functor from the modules
on `X` to those on `T` that agrees with `i_*` on each holonomic module and is bijective on the
classes between these. Then the derived functor of `Φ` is on holonomic complexes the direct image
along `i`, up to an equivalence that respects supports.

## Main definitions

* `SatakeTheory.LoopCoproduct.moduleSlice`: the functor on holonomic complexes.

## Main results

* `SatakeTheory.LoopCoproduct.isSliceFunctor_moduleSlice`
* `SatakeTheory.LoopCoproduct.full_faithful_moduleSlice`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace Abelian
  DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X T : SmoothVariety k} (i : X ⟶ T)
  [IsClosedImmersion (toSchemeHom i)]
  (Φ : SheafOfModules.{u} (differentialOperatorSheaf X.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T.obj)) [Φ.Additive] [PreservesFiniteLimits Φ]
  [PreservesFiniteColimits Φ]
  (hΦ : ∀ M, IsHolonomicDModule M → Nonempty (Φ.obj M ≅ (pushforwardDModule i.hom).obj M))

/-- **The derived functor on holonomic complexes.** -/
abbrev moduleSlice : Hol.{w} X ⥤ Hol.{w} T :=
  (holonomicComplexes T.obj).lift ((holonomicComplexes X.obj).ι ⋙ Φ.mapDerivedCategory) fun N =>
    boundedHomologyIn_mapDerivedCategory Φ (fun M hM => IsHolonomicDModule.prop_of_iso
      (hΦ M hM).some.symm (isHolonomicDModule_pushforward i hM)) N.property

instance : (moduleSlice i Φ hΦ).CommShift ℤ :=
  ObjectProperty.instCommShiftFullSubcategoryLift _ _ _

instance : (moduleSlice i Φ hΦ).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- On all complexes it is the derived functor of `Φ`. -/
abbrev moduleSliceIso : moduleSlice i Φ hΦ ⋙ (holonomicComplexes T.obj).ι ≅
    (holonomicComplexes X.obj).ι ⋙ Φ.mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

instance : NatTrans.CommShift (moduleSliceIso i Φ hΦ).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The single holonomic modules. -/
def singleHolonomic (X : SmoothVariety k) : ObjectProperty (Hol.{w} X) := fun N =>
  ∃ M, IsHolonomicDModule M ∧ Nonempty (N.obj ≅ (singleFunctor _ 0).obj M)

include I in
/-- **Dévissage.** The holonomic modules vanishing on an open give the holonomic complexes that
vanish on it. -/
theorem prop_of_singleHolonomic (V : X.obj.left.Opens) (Q : ObjectProperty (Hol.{w} X))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (h : ∀ M, singleHolonomic X M → I.operations.vanishesOn X V M → Q M) (N : Hol.{w} X)
    (hN : I.operations.vanishesOn X V N) : Q N := by
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :=
    fun C => IsHolonomicDModule C ∧ IsZeroOn C V
  have : S.IsClosedUnderIsomorphisms := ⟨fun e h =>
    ⟨IsHolonomicDModule.prop_of_iso e h.1, isZeroOn_of_isZero_restrictModules
      ((isZero_restrictModules_of_isZeroOn h.2).of_iso
        ((restrictModules V _).mapIso e.symm))⟩⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hhol⟩ := N.property
  let G := Q.ι ⋙ (holonomicComplexes X.obj).ι
  have key : G.essImage N.obj := by
    refine prop_of_homology_mem _ S (fun n M hM => ?_) N.obj a b
      fun n _ _ => ⟨hhol n, isZeroOn_homology_of_vanishesOn I hN n⟩
    refine ObjectProperty.prop_of_iso _ (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
      (G.essImage.le_shift (-n) _ ?_)
    let M' : Hol.{w} X := ⟨(singleFunctor _ 0).obj M, holonomicComplexes_single _ hM.1⟩
    exact ⟨⟨M', h M' ⟨M, hM.1, ⟨Iso.refl _⟩⟩
      ((vanishesOn_single_iff I V M' hM.1.isQuasicoherent (Iso.refl _)).2 hM.2)⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨A, ⟨e⟩⟩ := key
  exact Q.prop_of_iso ((holonomicComplexes X.obj).ι.preimageIso e) A.property

/-- **The functor is the direct image on holonomic modules**, and these generate all complexes. -/
theorem isSliceFunctor_moduleSlice :
    IsSliceFunctor I.operations i (moduleSlice i Φ hΦ) (singleHolonomic X) := by
  refine ⟨fun N hN => ?_, fun V Q _ _ h N hN => prop_of_singleHolonomic I V Q h N hN⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := hN
  have := X.property.1
  have := T.property.1
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  obtain ⟨a⟩ := hΦ M hM
  obtain ⟨b⟩ := nonempty_directImage_singleObj_iso i.hom M
  exact ⟨(holonomicComplexes T.obj).ι.preimageIso (Φ.mapDerivedCategory.mapIso e ≪≫
    (Φ.mapDerivedCategorySingleFunctor 0).app M ≪≫ (singleFunctor _ 0).mapIso a ≪≫ b.symm ≪≫
      (directImage i.hom).mapIso e.symm)⟩

attribute [local instance] SheafOfModules.hasExt

variable (hext : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj),
  IsHolonomicDModule M → IsHolonomicDModule N → ∀ n : ℕ,
    Function.Bijective fun x : Ext.{u} M N n => x.mapExactFunctor Φ)

include I hext in
/-- **The functor is fully faithful** when `Φ` is bijective on the classes between holonomic
modules. -/
theorem full_faithful_moduleSlice :
    (moduleSlice.{w} i Φ hΦ).Full ∧ (moduleSlice.{w} i Φ hΦ).Faithful := by
  refine (moduleSlice i Φ hΦ).full_and_faithful_of_triangulatedGenerates
    (P := singleHolonomic X) (fun Q _ _ h N => prop_of_singleHolonomic I ⊥ Q
      (fun M hM _ => h M hM) N (I.operations.vanishesOn_bot N)) fun A B hA hB n => ?_
  obtain ⟨M, hM, ⟨a⟩⟩ := hA
  obtain ⟨N, hN, ⟨b⟩⟩ := hB
  have h := Φ.mapDerivedCategory.map_bijective_of_iso a.symm
    ((shiftFunctor _ n).mapIso b.symm ≪≫ ((holonomicComplexes X.obj).ι.commShiftIso n).symm.app B)
    (FurtherTheory.bijective_map_single Φ (hext M N hM hN) n)
  exact (((holonomicComplexes T.obj).fullyFaithfulι.homEquiv).bijective.of_comp_iff' _).1
    (h.comp ((holonomicComplexes X.obj).fullyFaithfulι.homEquiv).bijective)

end SatakeTheory.LoopCoproduct

end
