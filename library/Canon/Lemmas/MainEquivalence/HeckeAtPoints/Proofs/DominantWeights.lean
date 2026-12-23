import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualWeights
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.IrreducibleSums

/-!
# Representations of a given dominant weight

For a dominant coweight of a reductive group there is an irreducible representation of the dual
group with this highest weight.  By the theorem of Satake its values at all points are the
intersection cohomology of the closure of the orbit.

## Main result

* `SatakeTheory.MainEquivalence.exists_forall_isSimpleOfWeightAt`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry LanglandsStatement LanglandsTheory
  ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh sheafClass pullbackClass)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Representations of a given dominant weight**, at all points of the curve. -/
theorem exists_forall_isSimpleOfWeightAt {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) :
    ∃ O : RepresentationSheaf X η, ∀ y hM, IsSimpleOfWeightAt P.toBorelTorus
      ((S ≫ (automorphicFamily k H X).ι).app _
        ((fromSpreadSheaves X BG 0).app _ O.1).1) hM y μ := by
  have : Algebra.Smooth k Hd := hHd.1
  obtain ⟨V, hV, hVμ⟩ := (representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hHd
    Pd.toBorelTorus).2.2.2.1 μ.toIntLinearMap ((hdual.isDominantWeight_iff hH hHd).2 hμ)
  obtain ⟨d, hd, -⟩ := exists_isRepresentationClass hη
  obtain ⟨O, hO⟩ : ∃ O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
    sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) (d (degreeZero V)) :=
    Prestack.exists_sheafClass_eq _
  exact ⟨⟨O, V, _, hd _, hO⟩, fun y hM =>
    hS.2.2.2.1 V _ _ hV hVμ (isGivenByRepresentation_ofComodule (hd _) hO) hM y⟩

end SatakeTheory.MainEquivalence
