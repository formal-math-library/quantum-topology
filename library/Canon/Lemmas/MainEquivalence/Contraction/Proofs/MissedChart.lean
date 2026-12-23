import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.ScaledCharts

/-!
# Contracting charts that miss the support of a crystal

Let a crystal be carried by a map that does not meet the zero section of a contracting chart. Then
the direct image of the crystal from the chart to the zero section is zero.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.projection`: the coefficients.
* `SatakeTheory.MainEquivalence.isZero_directImage_of_isCarriedBy`
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X W : ClassicalPrestack k}

/-- The coefficients of the coordinates of a contracting chart. -/
def _root_.DerivedGeometry.ClassicalPrestack.ContractingChart.projection (c : X.ContractingChart) :
    let _ := c.commRing
    let _ := c.algebra
    c.base →ₐ[k] X.p.obj c.point :=
  let _ := c.commRing
  let _ := c.algebra
  (c.coordinates.symm : MvPolynomial (Fin c.n) c.base →ₐ[k] X.p.obj c.point).comp
    (IsScalarTower.toAlgHom k c.base (MvPolynomial (Fin c.n) c.base))

/-- **Contracting charts that miss the support**: the direct image of a crystal to the zero section
of a contracting chart is zero if the map that carries the crystal does not meet it. -/
theorem isZero_directImage_of_isCarriedBy (c : X.ContractingChart)
    [Algebra.Smooth k (X.p.obj c.point)] {m : ℕ}
    (d : let _ := c.commRing; let _ := c.algebra; CoordinateSystem k c.base (Fin m))
    (hc : ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : c.point ⟶ d),
      (X.p.map m).hom.toRingHom.Smooth ∧ ∀ {y : X.obj} (f : x ⟶ y) (g : c.point ⟶ y),
        ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hF : ∀ (x : W.obj) (y : X.obj) (_ : F.obj x ⟶ y) (n : c.point ⟶ y),
      c.zeroIdeal.map (X.p.map n).hom = ⊤)
    {N : StableHomotopy (isStableCategory_qcoh X.deRham)} (hN : IsCarriedBy F N) :
    let _ := c.commRing
    let _ := c.algebra
    have := c.smooth
    IsZero ((directImage c.projection).obj ((chartComplex c.point).obj N)) := by
  let _ := c.commRing
  let _ := c.algebra
  have := c.smooth
  let := c.baseAlgebra
  have := c.isScalarTower_baseAlgebra
  exact isZero_directImage d c.polynomialEquiv c.weight_pos
    (integralSpectrum_contractingChart c d N) fun Z hZ =>
      hN.eq_zero hc (fun a n => hF a _ (𝟙 _) n) hZ

end SatakeTheory.MainEquivalence

end
