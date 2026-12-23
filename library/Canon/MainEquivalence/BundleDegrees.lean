import Canon.MainEquivalence.BorelForm
import Canon.MainEquivalence.RationalPoint

/-!
# Degrees of a bundle under a subgroup of a reductive group

Let `L` be a subgroup of a split reductive group. A rational point of a torsor under `L` on a curve
may become regular at each place after a translation by a point of `L` in a Borel subgroup. The
degrees of these points are degrees of the torsor.

## Main definition

* `HopfAlgebra.CellDatum.HasDegrees`: torsors with given degrees.
-/

noncomputable section

universe u

open AlgebraicSet CurveField TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (RationalPoint)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.CellDatum

variable {k H L F X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} [Field F]
  [Algebra k F]

/-- A torsor under a subgroup `L` has the degrees `μ` if a rational point becomes regular at each
place after a translation by a point of `L`, where these points form a Borel form with the degrees
`μ`. -/
def HasDegrees (b : D.P.Base) (φ : H →ₐc[k] L) {C : TwoChartCurve k} (ψ : k ⊗[k] C.A →ₐ[k] F)
    (W : ClassicalLanglands.BunG.TwoChartTorsor L C k) (μ : X →+ ℤ) : Prop :=
  ∃ (w : W.RationalPoint ψ) (β : D.BorelForm F b) (m : Place k F → Points k L F), β.degree = μ ∧
    ∀ x, Points.comap φ (m x) = β.point x ∧ (w.act (m x)).IsRegularAt x

end HopfAlgebra.CellDatum

end
