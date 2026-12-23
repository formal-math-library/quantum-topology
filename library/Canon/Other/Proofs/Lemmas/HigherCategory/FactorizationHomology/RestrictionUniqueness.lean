import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PointComparison

/-!
# Restriction is invariant and unique up to equivalence

Restriction to an iterated algebra depends on the algebra over little discs and on the iterated
algebra only up to equivalence, and the iterated algebra is determined up to equivalence: small
grids are final over multi-simplices, so the comparison over grids loses nothing.

## Main results

* `Canon.DiscAlgebra.RestrictsTo.of_isEquivalentTo`
* `Canon.DiscAlgebra.RestrictsTo.trans_isEquivalentTo`
* `Canon.DiscAlgebra.RestrictsTo.isEquivalentTo`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.DiscAlgebra.RestrictsTo

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {D D' : DiscAlgebra n S}
  {A A' : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))}

/-- An algebra over little discs equivalent to one that restricts to `A` restricts to `A`. -/
theorem of_isEquivalentTo (h : D'.toSection.IsEquivalentTo D.toSection.app)
    (hA : D.RestrictsTo A) : D'.RestrictsTo A :=
  (h.pullback (GridDiscs.toLittleDiscs n).ofNerve).trans S.isQuasicategory
    (t := D.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve) hA

/-- An iterated algebra equivalent to the one restricted to is restricted to. -/
theorem trans_isEquivalentTo (hA : D.RestrictsTo A) (h : A.1.IsEquivalentTo A'.1.app) :
    D.RestrictsTo A' := by
  obtain ⟨t, ht⟩ := hA.exists_eq
  obtain ⟨H, h₀, h₁, hH⟩ := hA
  obtain ⟨K, k₀, k₁, hK⟩ := (h.push (S.oneLabel n)).pullback (nerveMap (GridDiscs.toBase n))
  refine NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := t)
    ⟨H, h₀, fun c ↦ (h₁ c).trans (ht c).symm, hH⟩
    ⟨NerveSection.ofComp K, fun c ↦ (k₀ c).trans (ht c).symm, fun c ↦ k₁ c, hK⟩

/-- The iterated algebra to which an algebra over little discs restricts is unique up to
equivalence. -/
theorem isEquivalentTo (hA : D.RestrictsTo A) (hA' : D.RestrictsTo A') :
    A.1.IsEquivalentTo A'.1.app := by
  have hF := S.isQuasicategory
  let p := SmallGrid.toBase n
  let a₀ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (labelledSection A.1).pullback (nerveMap p)
  let a₁ : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (labelledSection A'.1).pullback (nerveMap p)
  let d : NerveSection (nerveMap (p ⋙ SegalGamma.ofSimplices n)) S.diagram :=
    (D.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
      (nerveMap (SmallGrid.toGrid n))
  have h₀ : d.IsEquivalentTo a₀.app := by
    obtain ⟨K, e₀, e₁, hK⟩ := NerveSection.IsEquivalentTo.pullback hA
      (nerveMap (SmallGrid.toGrid n))
    exact ⟨K, fun c ↦ e₀ c, fun c ↦ e₁ c, hK⟩
  have h₁ : d.IsEquivalentTo a₁.app := by
    obtain ⟨K, e₀, e₁, hK⟩ := NerveSection.IsEquivalentTo.pullback hA'
      (nerveMap (SmallGrid.toGrid n))
    exact ⟨K, fun c ↦ e₀ c, fun c ↦ e₁ c, hK⟩
  exact isEquivalentTo_of_labelledSection (NerveSection.isEquivalentTo_of_pullback p hF
    (SmallGrid.toBase_surjective n) SmallGrid.isWeakEquivalence_nerve_structuredArrow_toOver
    (s := labelledSection A.1) (t := labelledSection A'.1) ((h₀.symm hF).trans hF h₁))

end Canon.DiscAlgebra.RestrictsTo
