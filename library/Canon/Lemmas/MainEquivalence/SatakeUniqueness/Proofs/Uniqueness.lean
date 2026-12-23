import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.TwistedMaps

/-!
# Satake functors for a pinned dual group

Let a connected reductive group be dual to the structure group, with pinnings.  Then any two Satake
functors differ by a twist by a local system of the centre.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.exists_twist_of_isSatakeMap`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory SSet

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}

/-- **Satake functors are unique up to a twist** by a local system of the centre. -/
theorem exists_twist_of_isSatakeMap (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (θ : CanonicalSquareRoot X.hom) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k A η)
    {S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (hS' : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S') :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
      (hi : IsCentreInclusion i) (BZ : Prestack k) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)
      (_ : IsClassifyingStack k Hz ηZ)
      (m : Over.mk (Limits.pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
      (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
      AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
        (representationFamily.twist X m τ ≫ S) := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k A := hA.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  obtain ⟨T⟩ := nonempty_constructedSatake hH 𝒜 F₀ (leftFibrations_chains (X := X) hH).1 hA hE hloc
    hpull hEc hE₀ hext hdual hη
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  exact T.exists_twist hA hη hA₀ (hasTuples_automorphicFamily hH hA₀) hE₀ hE hloc hpull
    hext.takesExternalFunctors hS hS'

end SatakeTheory.MainEquivalence

end
