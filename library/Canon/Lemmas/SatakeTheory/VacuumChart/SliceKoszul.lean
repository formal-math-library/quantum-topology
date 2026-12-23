import Canon.Lemmas.ClassicalLanglands.Koszul.ExactComplex
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceOperators

/-!
# The Koszul complex of a slice in a chart

In a chart around an affine space the weighted coordinates are the operators of the slice. So the
twisted restriction of a module to the affine space is exact in a degree if and only if the cocycles
of these operators are coboundaries.

## Main results

* `SatakeTheory.CoarseFunctor.operator_eq_sliceOperator`
* `SatakeTheory.CoarseFunctor.exactAt_sliceKoszul_iff_isExactAt`
-/

noncomputable section

universe u

open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped ModuleCat

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {b : Y.obj} {n : ℕ}
  (S : SliceChart Y b n) {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {s : Set (Fin n)}
  (hs : ∀ i, i ∈ s ↔ 0 < S.weight i)
include hs

/-- The operators of the chart are those of the slice. -/
theorem operator_eq_sliceOperator (i : Fin n) :
    (S.weightedCoordinates hc).operator i = sliceOperator S.coordinates s c i := by
  by_cases hi : 0 < S.weight i
  · exact (if_pos hi).trans (if_pos ((hs i).2 hi)).symm
  · exact (if_neg hi).trans (if_neg (mt (hs i).1 hi)).symm

/-- Exactness of the twisted restriction in terms of cochains. -/
theorem exactAt_sliceKoszul_iff_isExactAt
    (M : ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))) {l : ℤ} {p : ℕ}
    (hp : l + n = p) : (S.sliceKoszul hc M).ExactAt l ↔
      Koszul.IsExactAt (sliceEnd S.coordinates s c M) Finset.univ p :=
  Koszul.exactAt_koszulComplex_iff_isExactAt (fun i x =>
    congrArg (· • x) (operator_eq_sliceOperator S hc hs i)) hp

end SatakeTheory.CoarseFunctor

end
