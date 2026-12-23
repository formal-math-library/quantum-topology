import Canon.Lemmas.MainEquivalence.Contraction.ChartVariables
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.TorsionCharts
import Canon.Lemmas.MainEquivalence.ZeroSections.PolynomialVariables

/-!
# Crystals on a contracting chart that vanish off the zero section

A crystal on a contracting chart that vanishes off the zero section and has cohomology in degree `0`
has a map that is not zero to such a crystal in non-positive degrees.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_ne_zero_of_vanishingOn`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point

/-- **Crystals that vanish off the zero section** of a contracting chart have maps to such crystals
in non-positive degrees. -/
theorem exists_hom_ne_zero_of_vanishingOn {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} (c : X.ContractingChart) {d : ℕ}
    (hd : CoordinateSystem k c.base (Fin d)) {U : ObjectProperty X.obj}
    (hU : ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤)
    {Q : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec c.point)))}
    (hQ : vanishingOn U c.point Q)
    (h₀ : ¬ IsZero ((homologyFunctor _ 0).obj ((toComplex c.point).obj Q))) :
    ∃ J, vanishingOn U c.point J ∧
      (∀ n : ℤ, 0 < n → IsZero ((homologyFunctor _ n).obj ((toComplex c.point).obj J))) ∧
        ∃ φ : Q ⟶ J, φ ≠ 0 := by
  let := c.baseAlgebra
  have := c.isScalarTower_baseAlgebra
  obtain ⟨J, hJ, hJ', φ, hφ⟩ := exists_hom_ne_zero_of_polynomial hd c.polynomialEquiv
    ((vanishingOn_iff_powerTorsion hU).1 hQ) h₀
  let i := (toComplex c.point).objObjPreimageIso J
  obtain ⟨ψ, hψ⟩ := (toComplex c.point).map_surjective (φ ≫ i.inv)
  refine ⟨(toComplex c.point).objPreimage J, (vanishingOn_iff_powerTorsion hU).2 fun j =>
    (powerTorsion _).prop_of_iso i.symm (hJ j), fun n hn => (hJ' n hn).of_iso
      ((homologyFunctor _ n).mapIso i), ψ, fun h => hφ ((cancel_mono i.inv).1 ?_)⟩
  rw [← hψ, h, Functor.map_zero, zero_comp]

end SatakeTheory.MainEquivalence

end
