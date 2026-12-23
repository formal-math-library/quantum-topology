import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel

/-!
# Satake functors exist

Let a connected reductive group be dual to the structure group, with pinnings.  Then there is a
Satake functor.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.2.

## Main results

* `SatakeTheory.MainEquivalence.exists_isSatakeMap`
-/

universe u

open AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : CategoryTheory.Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}

/-- **A Satake functor exists.** -/
theorem exists_isSatakeMap (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A)
    (θ : CanonicalSquareRoot X.hom) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η) :
    ∃ S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S := by
  have : Algebra.Smooth k H := hH.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  obtain ⟨T⟩ := nonempty_constructedSatake hH 𝒜 F₀ (leftFibrations_chains (X := X) hH).1 hA hE hloc
    hpull hEc hE₀ hext hdual hη
  exact ⟨T.map, T.isSatakeMap⟩

end SatakeTheory.MainEquivalence

end
