import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.AdditiveFunctors
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Additivity of the functor from stable systems to crystals

The functor from stable systems of modules on the lattice ambients to crystals on a prestack with
loops is additive when the crystals of the levels are.

## Main results

* `SatakeTheory.OneLabel.additive_crystalPullback`: pullback of crystals is additive.
* `SatakeTheory.OneLabel.LatticeCrystals.additive_toCrystals`.
-/

noncomputable section

universe u v w x v'

open CategoryTheory AlgebraicGeometry LanglandsStatement
  DerivedGeometry LanglandsTheory SSet InfinityCat Functor

namespace SatakeTheory

namespace OneLabel

/-- Crystals can be added. -/
@[reducible] def additiveCrystals {k : Type u} [Field k] [CharZero k] (T : ClassicalPrestack k) :
    Preadditive (Crystals T) :=
  preadditiveCrystals T

attribute [local instance] additiveCrystals

attribute [local instance] preadditiveCrystals in
/-- Pullback of crystals is additive. -/
theorem additive_crystalPullback {k : Type u} [Field k] [CharZero k] {T T' : ClassicalPrestack k}
    (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) : (crystalPullback F).Additive :=
  have := Prestack.quasicategory_qcoh T.deRham
  have := Prestack.quasicategory_qcoh T'.deRham
  have h : (hoFunctor.map
      (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F))).toFunctor.Additive :=
    additive_hoFunctor_map.{u} (Prestack.isStableCategory_qcoh _) (Prestack.isStableCategory_qcoh _)
      (Prestack.isCocomplete_qcoh _) (Prestack.preservesSmallColimits_underlyingPullback_field _)
  h

attribute [local instance] additive_crystalPullback

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)} [∀ n, Preadditive (C n)]

/-- **The functor from stable systems to crystals** is additive. -/
theorem LatticeCrystals.additive_toCrystals (L : LatticeCrystals ρ hP)
    (hL : ∀ n, (L.crystal n).Additive) {I : Type v} {T : ClassicalPrestack k}
    (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I) (R : Type v') [CommRing R]
    [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R] :
    (L.toCrystals ℓ i j R).Additive :=
  LevelFunctors.additive_onSystems _ fun n =>
    have := L.isClosedUnderIsomorphisms n
    (L.spread ℓ i j n).additive (isEquivalenceOnto_ofLevel ρ ℓ i j) (L.isEquivalenceOnto n le_rfl)
      (L.invariant_obj n)

end

end OneLabel

end SatakeTheory

end
