import Canon.Lemmas.Supplements.WebsterWilliamson.PerfectComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.NullSystems
import Canon.Lemmas.WebsterWilliamson.Approximation.OrthogonalDescent
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Descent of constructible complexes

The derived direct image under a smooth map preserves the complexes whose cohomology is zero in the
sense of Artin and Rees. So a complex is constructible, if its cohomology sheaves are constructible
and its inverse image under a smooth surjective map is constructible.

## Main results

* `WebsterWilliamson.nullComplex_directImage`: derived direct images of null complexes.
* `WebsterWilliamson.constructibleComplex_of_inverseImage`: the descent of constructible complexes.
-/

open CategoryTheory DerivedCategory Limits Opposite FurtherNotions.WebsterWilliamson
open Supplements.WebsterWilliamson (constructibleModule triangEnvelope_of_leftOrthogonal)
open Supplements.ModuleSystem (exists_isLE_of_triangEnvelope leftOrthogonal_of_triangEnvelope)

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- If a surjection onto a system vanishes on the later members, then the system is zero in the
sense of Artin and Rees. -/
theorem nullSystem_of_epi {X H : WeilSystem T F R} (x : X ⟶ H) [Epi x] {r : ℕ}
    (hx : (transitionMap T F R r).app X ≫ x = 0) : nullSystem T F R H := by
  have h : (transitionMap T F R r).app H = 0 := (cancel_epi ((laterMembers T F R r).map x)).1
    (((transitionMap T F R r).naturality x).trans (hx.trans comp_zero.symm))
  exact ⟨r, fun m ↦ congr(($h).hom.f.app (op m))⟩

/-- The derived direct image of a complex of Weil systems whose cohomology is zero in the sense of
Artin and Rees is such a complex. -/
theorem cohomologyProperty_nullSystem_directImage {φ : QuotientStack.Map S T} (hφ : φ.IsSmooth)
    ⦃N : Plus (WeilSystem S F R)⦄ (hN : cohomologyProperty (nullSystem S F R) N) :
    cohomologyProperty (nullSystem T F R)
      ((Weil.inverseImage F hφ R).rightAdjoint.rightDerivedFunctorPlus.obj N) := by
  refine cohomologyProperty_rightDerivedFunctorPlus _ (fun N hN ↦ ?_) hN
  obtain ⟨X, x, f, _, h⟩ := exists_epi_homology_rightDerivedFunctorPlus
    (Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)) N
  obtain ⟨r, hr⟩ := exists_transitionMap_comp_eq_zero hN f
  exact nullSystem_of_epi x (h ((transitionMap T F R r).app X) hr)

end

variable [IsAlgClosure k F] {φ : QuotientStack.Map S T} (hφ : φ.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The cohomology of a complex of `ℓ`-adic systems may be taken in the Weil systems. -/
theorem nullComplex_iff {N : Plus (Adic.ModuleSystem S F E)} :
    cohomologyProperty (nullSystem S F _) ((adicι S F E).mapDerivedPlus.obj N) ↔
      nullComplex S F E N :=
  forall_congr' fun j ↦
    (nullSystem S F _).prop_iff_of_iso (((adicι S F E).mapDerivedPlusHomologyIso j).app N)

/-- The derived direct image of a complex whose cohomology is zero in the sense of Artin and Rees is
such a complex. -/
theorem nullComplex_directImage ⦃N : Plus (Adic.ModuleSystem S F E)⦄ (hN : nullComplex S F E N) :
    nullComplex T F E
      ((adicInverseImage F hφ E).rightAdjoint.rightDerivedFunctorPlus.obj N) := by
  obtain ⟨e⟩ := nonempty_derivedDirectImage_iso F hφ E
  exact nullComplex_iff.1 (ObjectProperty.prop_of_iso _ (e.symm.app N)
    (cohomologyProperty_nullSystem_directImage hφ (nullComplex_iff.2 hN)))

/-- The inverse image of a null system is a null system. -/
theorem nullSystem_inverseImage {V : Adic.ModuleSystem T F E} (hV : nullSystem T F _ V.obj) :
    nullSystem S F _ ((adicInverseImage F hφ E).obj V).obj := by
  obtain ⟨r, hr⟩ := hV
  exact ⟨r, fun m ↦ (congrArg (Weil.sheafInverseImage F hφ _).map (hr m)).trans
    (Functor.map_zero _ _ _)⟩

/-- A complex is constructible, if its cohomology sheaves are constructible and its inverse image
under a smooth surjective map is constructible. -/
theorem constructibleComplex_of_inverseImage [S.IsAlgebraic] [T.IsAlgebraic] [NeZero (ℓ : k)]
    [FiniteDimensional ℚ_[ℓ] E] [(adicInverseImage F hφ E).Faithful]
    {K : Plus (Adic.ModuleSystem T F E)} (hK : cohomologyProperty (constructibleModule T F E) K)
    (h : Adic.constructibleComplex S F E ((adicInverseImage F hφ E).mapDerivedPlus.obj K)) :
    Adic.constructibleComplex T F E K := by
  obtain ⟨b, hb⟩ := exists_isLE_of_triangEnvelope h
  replace hb := (isLE_mapDerivedPlus_iff _).1 hb
  exact triangEnvelope_of_leftOrthogonal (leftOrthogonal_of_mapDerivedPlus
    (Adjunction.ofIsLeftAdjoint (adicInverseImage F hφ E)) (fun V ↦ nullSystem_inverseImage hφ)
      (nullComplex_directImage hφ) hb (leftOrthogonal_of_triangEnvelope h)) hK hb

end WebsterWilliamson
