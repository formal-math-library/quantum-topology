import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Proofs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.DerivedWeights
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Sheaves on `pt/𝔾ₘ` split into weights

Sheaves on a classifying stack of the multiplicative group are the product over the integers of
sheaves on the point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

/-- The underlying infinity-categories of equivalent symmetric monoidal ones are equivalent. -/
theorem isEquivalence_underlyingMap_of_isEquivalence {P V : SSet.{u + 1}} {p : P ⟶ NFin.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} (hp : IsSymmetricMonoidal p) (hq : IsSymmetricMonoidal q)
    {F : P ⟶ V} (hF : F ≫ q = p) (h : InfinityCat.IsEquivalence F) :
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap F hF) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hp.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  exact (h.isEquivalenceOver hp.isCoCartesianFibration hq.isCoCartesianFibration hF
    ).isEquivalence_underlyingMap

end SatakeTheory.RankOne.DerivedGeometry

end
