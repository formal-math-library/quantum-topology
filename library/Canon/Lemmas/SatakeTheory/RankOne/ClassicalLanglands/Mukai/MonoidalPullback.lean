import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionsEquivalence
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Monoidal derived pullbacks of a family of derived categories

In a coCartesian family of derived categories of quasi-coherent sheaves the monoidal
infinity-category `D(X)^⊗` is the base change of the family along `[n] ↦ (X, n)`.  So monoidal
pullbacks exist, preserve coCartesian edges, compose, and are unique up to an invertible
transformation over `N(Δᵒᵖ)`.

## Main results
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

namespace operatorBase

open _root_.AlgebraicGeometry.Scheme.operatorBase

/-- The map to the base with given components. -/
def pair {K : SSet.{u + 1}} (g : K ⟶ nerve P.FullSubcategoryᵒᵖ) (g' : K ⟶ NFin.{u + 1}) :
    K ⟶ operatorBase P where
  app Δ := ↾fun k => Functor.prod' (g.app Δ k) (g'.app Δ k)
  naturality Δ Δ' φ := by
    ext k
    change Functor.prod' (g.app Δ' (K.map φ k)) (g'.app Δ' (K.map φ k)) = _
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    rfl

/-- A map to the base is the pair of its components. -/
theorem pair_eta {K : SSet.{u + 1}} (g : K ⟶ operatorBase P) :
    pair (g ≫ toSchemes) (g ≫ toFinPointed) = g :=
  rfl

/-- Maps to the base with equal components are equal. -/
theorem hom_ext {K : SSet.{u + 1}} {g g' : K ⟶ operatorBase P}
    (h₁ : g ≫ toSchemes = g' ≫ toSchemes) (h₂ : g ≫ toFinPointed = g' ≫ toFinPointed) : g = g' := by
  rw [← pair_eta g, ← pair_eta g', h₁, h₂]

end operatorBase

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
