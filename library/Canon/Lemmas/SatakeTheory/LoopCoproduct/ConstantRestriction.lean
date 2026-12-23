/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ModuleSlice
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ShiftedTransport
import Canon.Lemmas.SatakeTheory.LoopCoproduct.StructureSlice

/-!
# Restriction to a fibre of the classes on a closed subset

Let `i : X ⟶ T` be a closed immersion with a smooth retraction of relative dimension one and `Φ` an
exact functor that is `i_*` on holonomic modules. A class `γ` from the functions of `T` to those of
`X` that has the endomorphisms of the latter as multiples restricts the classes on a closed subset
of `T` to those on its fibre. This is bijective where it is for the constant complexes.

## Main definitions

* `SatakeTheory.LoopCoproduct.IsStructurePart`: the constant complex on the complement of an open.

## Main results

* `SatakeTheory.LoopCoproduct.restrictsBijectively_of_isStructurePart`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace Abelian
  DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section General

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X T : SmoothVariety k}

/-- `t` is the restriction of the functions to the complement of `U`. -/
def IsStructurePart (U : T.obj.left.Opens) [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
    (t : (singleFunctor _ 0).obj (structureModule T.obj) ⟶ K) : Prop :=
  (holonomicComplexes T.obj K ∧ supportOutside U (differentialOperatorSheaf T.obj) K) ∧
    ∀ N, holonomicComplexes T.obj N ∧ supportOutside U (differentialOperatorSheaf T.obj) N →
      ∀ f : (singleFunctor _ 0).obj (structureModule T.obj) ⟶ N, ∃! g : K ⟶ N, t ≫ g = f

/-- A holonomic complex vanishes on an open as an object of the operations does. -/
theorem vanishesOn_iff_supportOutside (U : T.obj.left.Opens) [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))]
    (N : Hol.{w} T) : I.operations.vanishesOn T U N ↔
      supportOutside U (differentialOperatorSheaf T.obj) N.obj :=
  ⟨fun h => (isZero_shriekPullback_openInclusion_iff T U N.property).1
    ((holonomicComplexes _).ι.map_isZero h), fun h =>
      IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        ((isZero_shriekPullback_openInclusion_iff T U N.property).2 h)⟩

/-- The restriction of the functions to the complement of `U` is their part off `U`. -/
theorem IsStructurePart.isClosedPart {U : T.obj.left.Opens} [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
    {t : (singleFunctor _ 0).obj (structureModule T.obj) ⟶ K} (ht : IsStructurePart U t) :
    IsClosedPart I.operations U
      (ObjectProperty.homMk t : holStructureModule.{w} T ⟶ (⟨K, ht.1.1⟩ : Hol.{w} T)) := by
  refine ⟨(vanishesOn_iff_supportOutside I U _).2 ht.1.2, fun N hN => ?_⟩
  have h := (Function.bijective_iff_existsUnique _).2
    (ht.2 N.obj ⟨N.property, (vanishesOn_iff_supportOutside I U N).1 hN⟩)
  exact ((holonomicComplexes T.obj).fullyFaithfulι.homEquiv.bijective.of_comp_iff' _).1
    (h.comp (holonomicComplexes T.obj).fullyFaithfulι.homEquiv.bijective)

section Restriction

attribute [local instance] SheafOfModules.hasExt

variable (i : X ⟶ T) [IsClosedImmersion (toSchemeHom i)] (p : T ⟶ X)
  [SmoothOfRelativeDimension 1 p.hom.left] (hip : i ≫ p = 𝟙 X)
  (Φ : SheafOfModules.{u} (differentialOperatorSheaf X.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T.obj)) [Φ.Additive] [PreservesFiniteLimits Φ]
  [PreservesFiniteColimits Φ]
  (hΦ : ∀ M, IsHolonomicDModule M → Nonempty (Φ.obj M ≅ (pushforwardDModule i.hom).obj M))
  (hext : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj),
    IsHolonomicDModule M → IsHolonomicDModule N → ∀ n : ℕ,
      Function.Bijective fun x : Ext.{u} M N n => x.mapExactFunctor Φ)
  {U : T.obj.left.Opens} {V : X.obj.left.Opens}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj)))]
  (hV : ∀ y : point ⟶ X, pointImage y ∈ V ↔ pointImage (y ≫ i) ∈ U)

include I hΦ hV in
/-- **Complexes on the fibre go to complexes on the closed subset.** -/
theorem supportOutside_mapDerivedCategory
    {K₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hK₀ : holonomicComplexes X.obj K₀ ∧ supportOutside V (differentialOperatorSheaf X.obj) K₀) :
    holonomicComplexes T.obj (Φ.mapDerivedCategory.obj K₀) ∧
      supportOutside U (differentialOperatorSheaf T.obj) (Φ.mapDerivedCategory.obj K₀) :=
  let N : Hol.{w} X := ⟨K₀, hK₀.1⟩
  ⟨((moduleSlice i Φ hΦ).obj N).property, (vanishesOn_iff_supportOutside I U _).1
    ((isSliceFunctor_moduleSlice I i Φ hΦ).vanishesOn_obj hV
      ((vanishesOn_iff_supportOutside I V N).2 hK₀.2))⟩

omit [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj)))] in
include I p hip hext hV in
/-- The restriction for the holonomic complexes. -/
theorem restrictsBijectively_holStructureModule
    {g : ShiftedHom (holStructureModule.{w} T) ((moduleSlice i Φ hΦ).obj (holStructureModule X))
      (1 : ℤ)}
    (hg : Function.Bijective fun y : holStructureModule.{w} X ⟶ holStructureModule X =>
      g ≫ ((moduleSlice i Φ hΦ).map y)⟦(1 : ℤ)⟧' )
    {K : Hol.{w} T} {t : holStructureModule T ⟶ K} (ht : IsClosedPart I.operations U t)
    {K₀ : Hol.{w} X} {t₀ : holStructureModule X ⟶ K₀} (ht₀ : IsClosedPart I.operations V t₀)
    (h : ∀ a : ℤ, Function.Bijective fun f : holStructureModule T ⟶ K⟦a⟧ =>
      (I.operations.star i).map f) :
    RestrictsBijectively (moduleSlice i Φ hΦ) g t t₀ := by
  let O := I.operations
  obtain ⟨_, _⟩ := full_faithful_moduleSlice I i Φ hΦ hext
  have hJ := isSliceFunctor_moduleSlice I i Φ hΦ
  obtain ⟨w₁⟩ := nonempty_star_holStructureModule_iso I i p hip
  obtain ⟨w₂⟩ := hJ.nonempty_star_iso (holStructureModule X)
    ⟨_, isHolonomicDModule_structureModule, ⟨Iso.refl _⟩⟩
  have := hJ.isIso_star_map_class (w₁ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso w₂.symm ≪≫
    (((O.star i).commShiftIso (1 : ℤ)).app _).symm) hg
  exact hJ.restrictsBijectively hV ht ht₀ h

include I p hip hΦ hext hV in
/-- **Restriction to a fibre of the classes on a closed subset.** -/
theorem restrictsBijectively_of_isStructurePart
    {γ : ShiftedHom ((singleFunctor _ 0).obj (structureModule T.obj))
      (Φ.mapDerivedCategory.obj ((singleFunctor _ 0).obj (structureModule X.obj))) (1 : ℤ)}
    (hγ : Function.Bijective fun y : (singleFunctor _ 0).obj (structureModule X.obj) ⟶
      (singleFunctor _ 0).obj (structureModule X.obj) =>
        γ ≫ (Φ.mapDerivedCategory.map y)⟦(1 : ℤ)⟧' )
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
    {t : (singleFunctor _ 0).obj (structureModule T.obj) ⟶ K} (ht : IsStructurePart U t)
    {K₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    {t₀ : (singleFunctor _ 0).obj (structureModule X.obj) ⟶ K₀} (ht₀ : IsStructurePart V t₀)
    (h : ∀ (B : Hol.{w} (point (k := k))) (K : Hol.{w} T)
      (t : (I.operations.star (toPoint T)).obj B ⟶ K), IsClosedPart I.operations U t →
        ∀ B' : Hol.{w} (point (k := k)), Function.Bijective fun f :
          (I.operations.star (toPoint T)).obj B' ⟶ K => (I.operations.star i).map f) :
    RestrictsBijectively Φ.mapDerivedCategory γ t t₀ := by
  obtain ⟨g, rfl⟩ := (bijective_mapSlice (moduleSliceIso.{w} i Φ hΦ) (holStructureModule T)
    (holStructureModule X) 1).2 γ
  have hg : Function.Bijective fun y : holStructureModule.{w} X ⟶ holStructureModule X =>
      g ≫ ((moduleSlice i Φ hΦ).map y)⟦(1 : ℤ)⟧' := by
    refine ((bijective_mapSlice (moduleSliceIso.{w} i Φ hΦ) (holStructureModule T)
      (holStructureModule X) 1).of_comp_iff' _).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun y =>
      (mapSlice_comp_map_shift (moduleSliceIso.{w} i Φ hΦ) g y).symm))
        (hγ.comp (holonomicComplexes X.obj).fullyFaithfulι.homEquiv.bijective)
  exact restrictsBijectively_mapSlice (moduleSliceIso.{w} i Φ hΦ)
    (restrictsBijectively_holStructureModule I i p hip Φ hΦ hext hV hg (ht.isClosedPart I)
      (ht₀.isClosedPart I) (bijective_star_map_holStructureModule I i h (ht.isClosedPart I)))

end Restriction

end General

attribute [local instance] HasDerivedCategory.standard

omit [IsAlgClosed k] [CharZero k] in
/-- The constant complex on a closed subset. -/
theorem isStructurePart_of_isConstantComplex {T : SmoothVariety k} {Z : Closeds T.obj.left}
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
    {t : (singleFunctor _ 0).obj (structureModule T.obj) ⟶ K} (ht : IsConstantComplex Z t) :
    IsStructurePart.{u + 1, u} Z.compl t :=
  ht

end SatakeTheory.LoopCoproduct

end
