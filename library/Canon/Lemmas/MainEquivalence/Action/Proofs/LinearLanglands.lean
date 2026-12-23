import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearFunctors

/-!
# Langlands functors and their adjoints are linear

A Langlands functor has labels, so it is linear over the ground field, and so is its left adjoint.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.linear_of_hasLanglandsLaws`
* `SatakeTheory.MainEquivalence.linear_leftAdjoint_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  SSet ClassicalLanglands LanglandsTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
  (hc : HasLanglandsLaws η S coeff c)

include hG hGd hη hL hS hc

/-- **Langlands functors are linear** over the ground field. -/
theorem linear_of_hasLanglandsLaws : (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c).Linear k := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨c₁, hc₁⟩ := exists_labelledFunctor hG hS
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) hc (hχ := hχ)
    ((leftFibrations_chains (X := X) hG).2 L χ hχ) 0
  exact hc₁.linear hG (hS := hS) hη

/-- **Left adjoints of Langlands functors are linear** over the ground field. -/
theorem linear_leftAdjoint_of_hasLanglandsLaws
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c) :
    e.Linear k :=
  have := linear_of_hasLanglandsLaws hG hGd hη hL hS hc
  adj.linear_leftAdjoint

end SatakeTheory.MainEquivalence

end
