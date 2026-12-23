import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeRealisations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SystemKernels

/-!
# Constructed Satake functors for a given realisation

Every self-dual matrix realisation by one representation has a Satake functor that is constructed
from its Satake category.

## Main result

* `SatakeTheory.MainEquivalence.exists_constructedSatake_of_place`
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
  SatakeTheory.OneLabel SSet

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj} (hH : HopfAlgebra.IsReductive k H)
  [Algebra.FinitePresentation k H] (𝒜 : HalfFormAtlas X) (F₀ : AdjointForm k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **A constructed Satake functor** for a given realisation by one representation. -/
theorem exists_constructedSatake_of_place (hA : HopfAlgebra.IsReductive k A)
    (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (Prestack.underlyingPullback
            ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
    (hEc : ∀ (Y : (smoothSeparatedFiniteType k).FullSubcategory)
      (K : DerivedCategory (DModule Y.obj)) (c : k),
        (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
      ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        hoObj (Prestack.structureSheaf (CrystalPoint.schemePrestack Y.obj).deRham)))
    (hext : KeepsExternalProducts E) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) {j : Fin ρ.count} (hj : ∀ i, i = j) :
    ∃ T : ConstructedSatake hH 𝒜 F₀ hL E P.toBorelTorus Pd.toBorelTorus η, T.realisation = ρ := by
  obtain ⟨hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩, hI⟩ :=
    exists_satakeEquivalence_of_place hH hA hdual hj
  obtain ⟨K, hK⟩ := exists_latticeCrystals hH
    (isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss) hE hloc hpull
  obtain ⟨T, hT, -⟩ := exists_constructedSatake hH 𝒜 F₀ hL hA hE hloc hpull hEc hE₀ hext hdual hη hρ
    hss C hM.hasConvolutionMembers hψ he hn ha hpsi hI hK
  exact ⟨T, hT⟩

end SatakeTheory.MainEquivalence

end
