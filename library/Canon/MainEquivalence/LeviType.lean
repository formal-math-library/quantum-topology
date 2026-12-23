import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.MainEquivalence.BorelForm
import Canon.MainEquivalence.CohomologyBound

/-!
# Bundles under a Levi subgroup with given degrees

The fixed points `M` of a cocharacter of a maximal torus of a reductive group are a Levi subgroup.
The highest weights that are orthogonal to the roots of `M` are characters of `M`, so they give
lines on a curve for each bundle under `M`. The other weights give a bundle of higher rank.

## Main definition

* `HopfAlgebra.CellDatum.HasLeviType`: the degrees of the lines and the vanishing of the first
  cohomology of the other parts.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.CellDatum

variable {k H X R : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] [CommRing R] [Algebra k R] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {n : b.support → ℕ} {C : TwoChartCurve k}

/-- A family of bundles under the fixed points of `l` has type `θ` on a set `J` of simple roots if
its lines for the highest weights of `V j`, for `j` in `J`, have the degrees `θ j` and a twist of
the other part of `V j` has no first cohomology. Here `g` is the genus of the curve and `δ` the
degree of the coordinate. -/
structure HasLeviType (V : ∀ i : b.support, D.FundamentalRep b i (n i)) (J : Set b.support)
    (δ g : ℕ) (θ : b.support → ℤ) {l : X →+ ℤ}
    (W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C R) : Prop where
  line_le : ∀ j ∈ J, W.LineDegreeLE
    (fun _ _ : Fin 1 ↦ Ideal.Quotient.mk _ ((V j).c 0 0)) δ g (θ j)
  le_line : ∀ j ∈ J, W.LineDegreeLE
    (fun _ _ : Fin 1 ↦ Ideal.Quotient.mk _ (antipode k ((V j).c 0 0))) δ g (-θ j)
  cohomology_le : ∀ j ∈ J, W.CohomologyLE
    (fun p q : Fin (n j) ↦ Ideal.Quotient.mk _ ((V j).c p.succ q.succ)) ((θ j - 2) / δ) 0

end HopfAlgebra.CellDatum

end
