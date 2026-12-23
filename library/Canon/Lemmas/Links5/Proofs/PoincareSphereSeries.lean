/-
The two series of the Poincaré homology sphere in the Habiro ring.
-/
import Canon.Lemmas.WRT.PoincareElement
import Canon.Published5.PoincareSphereSeries

/-!
# The series of the Poincaré homology sphere

The published series `Published5.poincareSphereSeries` and the series
`HabiroRingB.poincareSphereSeries` of the proofs are the same element of the Habiro ring: their
terms are the same polynomials.
-/

open Polynomial

namespace Links5

/-- The terms of the two series are the same polynomials. -/
theorem poincareSphereTerm_eq (n : ℕ) :
    HabiroRingB.poincareSphereTerm n = X ^ n * HabiroRingB.shiftedPochhammer n := by
  rw [HabiroRingB.poincareSphereTerm, HabiroRingB.shiftedPochhammer, mul_assoc]
  refine congrArg (fun t => X ^ n * ((∑ i ∈ Finset.range (n + 1), X ^ i) * t)) ?_
  exact Finset.prod_congr rfl fun j _ => by rw [show n + 1 + j + 1 = n + 2 + j by omega]

/-- **The two series of the Poincaré homology sphere are equal.** -/
theorem poincareSphereSeries_eq :
    Published5.poincareSphereSeries = HabiroRingB.poincareSphereSeries := by
  refine HabiroRingB.ext fun n => ?_
  rw [HabiroRingB.proj_poincareSphereSeries, Finset.sum_congr rfl fun k _ => poincareSphereTerm_eq k,
    Published5.poincareSphereSeries, HabiroRingB.proj_seriesSum, ← map_sum,
    HabiroRingB.proj_ofPolynomial]

end Links5
