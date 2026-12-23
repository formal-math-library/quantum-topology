/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Fourier.Spencer
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection
import Canon.Lemmas.MainEquivalence.Deformations.CompactSections
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.HolonomicModule

/-!
# Crystals with duals are holonomic D-modules

Let a complex of quasi-coherent D-modules on a smooth separated scheme of finite type be such that
its crystal has a dual.  The pull-back of the crystal to the stack of the scheme forgets the action
of the operators.  It has a dual too, so the complex of quasi-coherent modules is compact.  Hence
its homology is coherent, and the complex of D-modules is holonomic.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_forgetQuasicoherent`: the quasi-coherent modules.
* `SatakeTheory.MainEquivalence.holonomicComplexes_of_exactPairing`: the D-modules.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry MonoidalCategory Simplicial InfinityCat Opposite
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet hiding homologyFunctor
open ClassicalLanglands (IsHolonomicDModule forgetQuasicoherent holonomicComplexes)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open AlgebraicGeometry.Scheme.Modules (qcProp)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  (hE : ExtendsReductionPoints E) (X : (smoothSeparatedFiniteType k).FullSubcategory)

include hE in
/-- The complex of quasi-coherent modules under a crystal with a dual is compact. -/
theorem factorsFiniteSums_forgetQuasicoherent
    [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
    {K : DerivedCategory (DModule X.obj)} {P : ColoursQCoh hm (schemePrestack X.obj).deRham}
    [ExactPairing ((toColours hm _).obj ((E X).obj K)) P] :
    factorsFiniteSums.{u} _ ((forgetQuasicoherent X.obj).mapDerivedCategory.obj K) := by
  have : CompactSpace X.obj.left :=
    have := X.property.2.2
    QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj X.obj)
  obtain ⟨φ, -, hφ⟩ := exists_deRham_reductionPoints (θ.app X.obj) (hcl X.obj)
  obtain ⟨E₀, _, ⟨e⟩, -, -⟩ := hE.exists_forget X hθ hs hφ
  let q : F.obj X.obj ⟶ (schemePrestack X.obj).deRham := s ≫ φ
  let E₁ : DerivedCategory (qcProp X.obj.left).FullSubcategory ⥤
    StableHomotopy (isStableCategory_qcoh (F.obj X.obj)) := E₀
  have : E₁.IsEquivalence := ‹E₀.IsEquivalence›
  let T := E₁ ⋙ toColours hm (F.obj X.obj)
  have : T.Additive := Functor.additive_of_preserves_binary_products _
  let i : T.obj ((forgetQuasicoherent X.obj).mapDerivedCategory.obj K) ≅
      (pullbackColourMap hm q).obj ((toColours hm _).obj ((E X).obj K)) :=
    (toColours hm _).mapIso (e.app K) ≪≫ (toColoursPull hm q).app ((E X).obj K)
  let := Functor.Monoidal.mapExactPairing (pullbackColourMap hm q)
    ((toColours hm _).obj ((E X).obj K)) P
  have := hasCoproductsColours hm (F.obj X.obj)
  exact Triangulated.factorsFiniteSums_of_fullyFaithful (F := T)
    ((factorsFiniteSums.{u} _).prop_of_iso i.symm (factorsFiniteSums_of_exactPairing
      (isPerfectArtinStack_of_schemeOnClassicalPoints (hθ _) (hcl _)) _
        ((pullbackColourMap hm q).obj P)))

include hE in
/-- **Crystals with duals are holonomic D-modules.** -/
theorem holonomicComplexes_of_exactPairing
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
    {K : DerivedCategory (DModule X.obj)} {P : ColoursQCoh hm (schemePrestack X.obj).deRham}
    [ExactPairing ((toColours hm _).obj ((E X).obj K)) P] :
    holonomicComplexes X.obj ((isQuasicoherentDModule X.obj).ι.mapDerivedCategory.obj K) := by
  let := HasDerivedCategory.standard (qcProp X.obj.left).FullSubcategory
  have : X.obj.left.IsSeparated := Scheme.isSeparated_left X.obj
  have : CompactSpace X.obj.left :=
    have := X.property.2.2
    QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : IsNoetherian X.obj.left := {}
  let F := forgetQuasicoherent X.obj
  let e (i : ℤ) := (F.mapDerivedHomologyIso i).app K
  have hz {M : DModule X.obj} (h : Limits.IsZero (F.obj M)) : Limits.IsZero M := by
    have : IsIso (F.map (0 : M ⟶ M)) := ⟨0, h.eq_of_src _ _, h.eq_of_src _ _⟩
    have := isIso_of_reflects_iso (0 : M ⟶ M) F
    exact Limits.IsZero.of_mono_zero M M
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := Scheme.Modules.boundedHomologyIn_coherent_of_factorsFiniteSums
    (factorsFiniteSums_forgetQuasicoherent hm hE X (K := K) (P := P))
  refine DerivedCategory.boundedHomologyIn_mapDerivedCategory
    (S := ObjectProperty.inverseImage IsHolonomicDModule (isQuasicoherentDModule X.obj).ι) _
    (fun _ h => h) ⟨⟨⟨a, (DerivedCategory.isGE_iff _ _).2 fun i hi => hz
        ((DerivedCategory.isZero_of_isGE _ a i hi (hX := ha)).of_iso (e i).symm)⟩,
      b, (DerivedCategory.isLE_iff _ _).2 fun i hi => hz
        ((DerivedCategory.isZero_of_isLE _ b i hi (hX := hb)).of_iso (e i).symm)⟩, fun i => ?_⟩
  have h := Scheme.Modules.coherent.prop_of_iso ((qcProp _).ι.mapIso (e i)) (hH i)
  refine ClassicalLanglands.isHolonomicDModule_of_finite
    (ObjectProperty.FullSubcategory.property _) fun x => ?_
  obtain ⟨U, -, hx, m, ⟨c⟩⟩ := ClassicalLanglands.exists_affineOpens_coordinateSystem_le (k := k)
    (X := X.obj) (TopologicalSpace.Opens.mem_top x)
  exact ⟨U, m, c, hx, h.2 U.1 U.2⟩

end SatakeTheory.MainEquivalence

end
