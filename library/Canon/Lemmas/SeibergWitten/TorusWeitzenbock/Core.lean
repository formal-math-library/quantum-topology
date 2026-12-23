/-
The Weitzenböck argument for the Seiberg-Witten equations on the flat three-torus.
-/
import Canon.SeibergWitten.Monopole
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Fifteen squares, and the coordinates of quaternions

* `SeibergWitten.eq_zero_of_sum_sq_eq_zero`: fifteen real numbers whose squares, with positive
  weights, add up to zero all vanish.
* `SeibergWitten.quaternionCoord`: the coordinates of a quaternion, as continuous linear maps.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

namespace SeibergWitten

/-- Fifteen real numbers whose squares, with positive weights, add up to zero all vanish. -/
theorem eq_zero_of_sum_sq_eq_zero (e : Fin 12 → ℝ) (r0 r1 r2 : ℝ)
    (h : (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 + (e 4 ^ 2 + e 5 ^ 2 + e 6 ^ 2 + e 7 ^ 2)
      + (e 8 ^ 2 + e 9 ^ 2 + e 10 ^ 2 + e 11 ^ 2)) + 1 / 8 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) = 0) :
    (∀ i, e i = 0) ∧ r0 = 0 ∧ r1 = 0 ∧ r2 = 0 := by
  have hn : ∀ i, 0 ≤ e i ^ 2 := fun i => sq_nonneg _
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
  have h4 := hn 4; have h5 := hn 5; have h6 := hn 6; have h7 := hn 7
  have h8 := hn 8; have h9 := hn 9; have h10 := hn 10; have h11 := hn 11
  have g0 := sq_nonneg r0; have g1 := sq_nonneg r1; have g2 := sq_nonneg r2
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have : e i ^ 2 ≤ 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (hn i))
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) g0)
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) g1)
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) g2)

end SeibergWitten

namespace SeibergWitten

/-- The coordinates of a quaternion, as continuous linear maps. -/
def quaternionCoord (p : Fin 4) : ℍ[ℝ] →L[ℝ] ℝ :=
  (EuclideanSpace.proj p).comp
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv :
      ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4))

end SeibergWitten
