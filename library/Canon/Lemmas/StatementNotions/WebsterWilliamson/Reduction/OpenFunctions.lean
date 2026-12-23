import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Chains
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Families

/-!
# Functions on the open part of a linear stack

The open part of the linear stack of a braid word is where the coordinates of no locus have a common
zero. The functions on the linear stack that vanish on the loci belong to the open part.

## Main definitions

* `WebsterWilliamson.openFunctions`: the functions that vanish on the loci, with values in the group
  ring of the Weil group.
* `WebsterWilliamson.openFrobenius`: their Frobenius automorphism.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (χ : Coordinate w → Fin (w.length + 1) × Fin n → ℤ)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The functions on the linear stack that vanish on the loci, for the zeros of the coordinates of
the letters. -/
def openFunctions : Finset (Fin w.length) ⥤
    Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]) :=
  Monotone.functor (f := Finset.map .inr) (fun _ _ h ↦ Finset.map_subset_map.2 h) ⋙
    lociComplex (regularFunctor F ℓ (linearStack.coordinate χ ∅ k)) ⋙
      HomologicalComplex.cyclesFunctor _ _ 0

/-- The Frobenius automorphism of these functions. -/
def openFrobenius : openFunctions (F := F) (ℓ := ℓ) (k := k) χ ⟶ openFunctions χ :=
  Functor.whiskerLeft _ (Functor.whiskerRight
    (lociComplexMap (regularFrobenius F ℓ (linearStack.coordinate χ ∅ k))) _)

end WebsterWilliamson
