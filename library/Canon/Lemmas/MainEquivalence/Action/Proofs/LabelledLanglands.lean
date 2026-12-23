import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# Langlands functors with labels

A Langlands functor extends to half-twisted crystals on bundles with a tuple of points, with values
in sheaves on local systems with a tuple of points. It takes the action of a colour to the tensor
product with the restriction of the colour.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_labelledFunctor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Langlands functors with labels.** -/
theorem exists_labelledFunctor (hG : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S)
    (hLS : (localSystems X BG).IsPerfectArtinStack)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (m : ℕ) :
    ∃ c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m)), IsLabelledFunctor hS.1 hC c c₁ := by
  obtain ⟨j, -, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨-, χ', hχ', i, hi, Φ, hΦ, hcc, hcolim, hcol, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hS hLS hc hj
  obtain ⟨hL, hC'⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨-, c₁, -, -, -, -, h⟩ := exists_labelledFunctor_of_plainMap hG hS.1 hj hi hΦ hcc hcolim
    hcol hF hL hC (hC' L χ' hχ')
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ)
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ' hχ') m
  exact ⟨c₁, h⟩

end SatakeTheory.CoarseFunctor

end
