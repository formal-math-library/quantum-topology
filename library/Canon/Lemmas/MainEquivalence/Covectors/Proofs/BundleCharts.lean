import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts

/-!
# Charts of the stack of bundles have smooth fibre products

Two smooth charts of the gerbe of square roots of a line on the stack of bundles have a fibre
product, and it is smooth over both. So conditions on covectors that are local for smooth maps do
not depend on the chart.

## Main results

* `SatakeTheory.CoarseFunctor.haveSmoothCoproduct`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **Charts of the gerbe of square roots** have smooth fibre products. -/
theorem haveSmoothCoproduct
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {a b : (squareRootGerbe L).obj} (ha : (squareRootGerbe L).HasInfinitesimalLifting a)
    (hb : (squareRootGerbe L).HasInfinitesimalLifting b)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj a)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj b)] :
    ClassicalPrestack.HaveSmoothCoproduct a b := by
  obtain ⟨c, m, n, h, hc⟩ := exists_coproduct_squareRootGerbe_bunStack L a b
  have := hc inferInstance inferInstance
  exact ⟨c, m, n, h, smooth_of_coproduct hb h, smooth_of_coproduct ha fun f g => by
    simpa only [and_comm] using h g f⟩

end SatakeTheory.CoarseFunctor
