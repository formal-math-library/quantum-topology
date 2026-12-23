import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeRealisations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SystemKernels
import Canon.Lemmas.SatakeTheory.Naive.Proofs.NaiveSatake

/-!
# The naive Satake functor exists

The geometric Satake equivalence at a point spreads along a curve with a square root of the
canonical bundle.  There is a map of families with these values over one moving point, and it is a
Satake functor.

## Main results

* `SatakeTheory.exists_isNaiveSatake`
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry LanglandsStatement
  LanglandsTheory SatakeTheory.OneLabel SatakeTheory.MainEquivalence

noncomputable section

namespace SatakeTheory

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory HasDerivedCategory.standard

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)} {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj}

/-- **A naive Satake functor exists** for every square root of the canonical bundle, and it is a
Satake functor. -/
theorem exists_isNaiveSatake (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A)
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η) (θ : CanonicalSquareRoot X.hom) :
    ∃ S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S ∧
        IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S := by
  have := hH.1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  obtain ⟨ρ, j, hρ, hj⟩ := exists_isSelfDual_place (k := k) (H := H)
  obtain ⟨hss, M, C, hC, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩, hI⟩ :=
    exists_satakeEquivalence_of_place hH hA hdual hj
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, hEr⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨K, hK⟩ := exists_latticeCrystals hH
    (isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss) hE hloc hpull
  obtain ⟨n, D, hD⟩ := HalfFormChart.exists_cover θ
  obtain ⟨F⟩ := nonempty_adjointForm hH
  obtain ⟨T, rfl, hTK, hTC⟩ := exists_constructedSatake hH (.ofCharts D hD) F
    (leftFibrations_chains hH).1 hA hE hloc hpull hEc hE₀ hext hdual hη hρ hss C
    hM.hasConvolutionMembers hψ he hn ha hpsi hI hK
  cases hTK
  cases hTC
  have hE' : AreMonoidalComparisons E :=
    { isCrystalComparison := hE
      isLocalization := hloc
      nonempty_pullback := hpull
      nonempty_unit := hE₀
      extendsReductionPoints := hEr
      keepsExternalProducts := hext
      map_smul := hEc }
  refine ⟨T.map, ⟨T.isSatakeMap.1, T.isSatakeMap.2.1, T.realisation, M, T.system, hC, hρ, ⟨j, hj⟩,
    ⟨hM, inferInstance, hI⟩, fun V v hv => ⟨_, ⟨E, T.crystals, hE', hK, ⟨Iso.refl _⟩⟩, _, D, hD, F,
      ?_⟩⟩, T.isSatakeMap⟩
  have := T.exists_iso hv
  rwa [T.toFunctor_eq] at this

end SatakeTheory

end
