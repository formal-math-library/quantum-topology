/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Semisimple
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.BigFamilies
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.Counit
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.FreeProducts
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ScalarEndomorphisms

/-!
# Families of big Satake modules are sums of external products

Let `U` be affine and smooth, and let the Satake category be semisimple at the levels. A family `M`
over `U` of big Satake modules at a level is the sum of external products of quasi-coherent
D-modules on `U` with the finitely many intersection cohomology modules of the level, those with
universal maps to `M`. On the other factor the map from the sum is a map of big Satake modules,
bijective on the maps from the intersection cohomology modules.

## Main results

* `SatakeTheory.isIso_sigma_desc_of_universal`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake
  LanglandsStatement Limits MatrixRealisation TopologicalSpace

namespace SatakeTheory

/-- On a smooth scheme the differential operators are coherent. -/
theorem isCoherentDModule_operatorModule {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] : IsCoherentDModule (operatorModule X) := by
  refine ⟨isQuasicoherentDModule_unit, fun x => ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := x) trivial
  exact ⟨U, hxU, hU, Module.Finite.self (differentialOperatorsOn X U)⟩

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {U : Over (Spec (CommRingCat.of k))} [IsAffine U.left] [Smooth U.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf (U ⨯ ρ.latticeAmbient N k))}

include hG in
/-- **A family of big Satake modules is the sum of its universal external products** with the
intersection cohomology modules of the level. -/
theorem isIso_sigma_desc_of_universal (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
    (hM : IsBigSatakeFamily ρ P N U M) {J : Type*} [Finite J] {l : J → X →+ ℤ}
    (hl : Function.Injective l)
    (hl' : Set.range l = {ν | P.IsDominant ν ∧ ρ.IsBounded N (P.loopPoint ν)})
    {I : J → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hI : ∀ j, ρ.IsIntersectionCohomology P N (l j) (I j))
    {E : J → DModule U}
    {v : ∀ j, ((externalProduct U (ρ.latticeAmbient N k)).obj (E j).obj).obj (I j) ⟶ M}
    (hv : ∀ j, Function.Bijective fun f : operatorModule U ⟶ (E j).obj =>
      ((externalProduct U (ρ.latticeAmbient N k)).map f).app (I j) ≫ v j) :
    IsIso (Sigma.desc v) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hl₁ (j) : P.IsDominant (l j) ∧ ρ.IsBounded N (P.loopPoint (l j)) := hl'.le ⟨j, rfl⟩
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have hIS := fun j => IsIntersectionCohomology.isSatakeModule hG P ρ (hl₁ j).1 (hI j)
  have hS := (IsBigSatakeFamily ρ P N U).prop_coproduct fun j =>
    IsBigSatakeModule.isBigSatakeFamily_externalProduct (isSatakeModule_iff.1 (hIS j)).2
      (E j).property
  have := IsBigSatakeModule.isIso_of_bijective hG hdec hS.factorModule hM.factorModule
    ((factorModule (isPullback_prod_left U (ρ.latticeAmbient N k))).map (Sigma.desc v))
    fun ν L hν hL => ?_
  · exact isIso_of_isIso_factorModule_map (isPullback_prod_left U _) hS.1 hM.1 _
  obtain ⟨i, rfl⟩ : ∃ i, l i = ν := hl'.ge ⟨hν, hL.1⟩
  obtain ⟨a⟩ := IsIntersectionCohomology.nonempty_iso hG P ρ hν hL (hI i)
  refine bijective_comp_factorModule_map a _ ?_
  refine bijective_comp_sigma_desc (fun i => (hI i).2.1.1) (fun i j hij f => ?_)
    (fun i f => ?_) (fun i h => ?_) v i (isCoherentDModule_operatorModule U) (hv i)
  · by_contra hf
    have := IsIntersectionCohomology.isIso_of_ne_zero hG P ρ (hl₁ i).1 (hl₁ j).1 (hI i) (hI j) hf
    exact hij (hl (IsIntersectionCohomology.eq_of_iso hG P ρ (hl₁ i).1 (hl₁ j).1 (hI i) (hI j)
      (asIso f)))
  · exact exists_eq_smul_id_of_isIntermediateExtension (ρ.isLocallyClosed_schubertCell P _)
      (ρ.isIrreducible_schubertCell hG P (hl₁ i).1 (hl₁ i).2) (hI i).2 f
  · obtain ⟨hq, _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ (hl₁ i).1 (hI i)
    exact Simple.not_isZero (⟨I i, hq⟩ : DModule _)
      (IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule _).ι _ h)

end SatakeTheory
