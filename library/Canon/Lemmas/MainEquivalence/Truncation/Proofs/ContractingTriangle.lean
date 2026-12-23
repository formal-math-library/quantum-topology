import Canon.Lemmas.MainEquivalence.Contraction.OrthogonalTriangle
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.ScaledCharts
import Canon.Lemmas.MainEquivalence.Contraction.Reflection
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.TorsionCharts

/-!
# Crystals on a contracting chart

The restriction of a crystal to a contracting chart has a universal arrow to crystals that vanish
away from the zero section.

## Main results

* `SatakeTheory.MainEquivalence.exists_triangle_contractingChart`
-/

noncomputable section

universe u

open CategoryTheory Pretriangulated DerivedCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point

/-- **Crystals on a contracting chart** have a universal arrow to crystals that vanish away from the
zero section. -/
theorem exists_triangle_contractingChart (c : X.ContractingChart) {d : ℕ}
    (hd : CoordinateSystem k c.base (Fin d)) {U : ObjectProperty X.obj}
    (hU : ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    ∃ (A Z : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec c.point))))
      (f : A ⟶ (chartRestriction c.point).obj F) (g : (chartRestriction c.point).obj F ⟶ Z)
      (δ : Z ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang _ ∧
        vanishingOn U c.point Z ∧ (vanishingOn U c.point).leftOrthogonal A := by
  let := c.baseAlgebra
  have := c.isScalarTower_baseAlgebra
  let W := hd.positiveCoordinates c.polynomialEquiv c.weight c.weight_pos
  obtain ⟨Y, Z, f, g, δ, hT, hZ, hY, -⟩ :=
    W.exists_reflection k (integralSpectrum_contractingChart c hd F)
  let Q : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k
    (X.p.obj c.point)))) := fun Z => ∀ j, powerTorsion (mulOperator
      (c.coordinates.symm (MvPolynomial.X j)) : differentialOperators k (X.p.obj c.point)) Z
  have : Q.IsStableUnderShift ℤ := ⟨fun n => ⟨fun _ h j => (powerTorsion _).le_shift n _ (h j)⟩⟩
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e h j => (powerTorsion _).prop_of_iso e (h j)⟩
  exact exists_triangle_of_equivalence (toComplex c.point) (P := vanishingOn U c.point) (Q := Q)
    (fun Z => vanishingOn_iff_powerTorsion hU) hT (fun Z' l hZ' => hY Z' hZ' l) hZ

end SatakeTheory.MainEquivalence

end
