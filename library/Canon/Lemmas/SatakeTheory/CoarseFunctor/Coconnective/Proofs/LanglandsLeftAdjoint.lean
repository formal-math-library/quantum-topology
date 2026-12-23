import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.CoarseLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# The left adjoint of a Langlands functor

A Langlands functor with a compactly corepresented coefficient that preserves small colimits has a
left adjoint on homotopy categories.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.isRightAdjoint_map_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **A Langlands functor has a left adjoint.** -/
theorem isRightAdjoint_map_of_hasLanglandsLaws {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) (hc' : SSet.PreservesSmallColimits.{u} c) :
    (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG))
      c).IsRightAdjoint := by
  obtain ⟨A, Ψ, hA, hΨ, hΨc⟩ := hcoeff
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X BG))
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨YB, hff, hV⟩ := exists_structureSheafOrbit x₀ hη hLS hO hj
  obtain ⟨χ, hχ, i, hi, h⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc hje hj hO YB hV
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A)
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  exact isRightAdjoint_map_of_sections (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) hη hLS hS.1 hi hje
    hj YA.toColourEmbedding YB.toColourEmbedding (hff _) hV hc' (h YA)

end SatakeTheory.CoarseFunctor

end
