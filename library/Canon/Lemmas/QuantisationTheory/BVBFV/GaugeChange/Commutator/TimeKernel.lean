/-
Polynomial families of collapsing fields as fields over series with polynomials in the time.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.TimeKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeDerivative

/-!
# The collapsing field of a polynomial family

A family of collapsing fields with finitely many coefficients on each list is one collapsing field
over series with polynomials in the time.  At every real time it is the weighted sum of the
coefficients, and the derivative in the time has the values of the derivative of the family.

## Main definitions

* `QuantisationTheory.BVBFV.timeKernel`: the field over series with polynomials in the time.

## Main results

* `QuantisationTheory.BVBFV.evalTime_collapseField_timeKernel`: its values at one time.
* `QuantisationTheory.BVBFV.evalTime_collapseField_timeDeriv_timeKernel`: those of the derivative.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Polynomial

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {W : GradedSpace.{0}}
  (κ : ℕ → List W.Point → List (StateRing × List W.Point)) (m : List W.Point → ℕ)

/-- The collapsing field of the family with the coefficients `κ i`, `i < m S`. -/
def timeKernel (S : List W.Point) :
    List (PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point) :=
  (List.range (m S)).flatMap fun i =>
    (κ i S).map fun c => (PowerSeries.C (Polynomial.X ^ i) * constTime c.1, c.2)

/-- It has no term of order zero when the coefficients have none. -/
theorem constantCoeff_timeKernel (h : ∀ i S, ∀ c ∈ κ i S, PowerSeries.constantCoeff c.1 = 0)
    {S : List W.Point} {e : PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point}
    (he : e ∈ timeKernel κ m S) : PowerSeries.constantCoeff e.1 = 0 := by
  obtain ⟨i, -, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  have h0 : PowerSeries.constantCoeff (constTime c.1) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_constTime,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h i S c hc, map_zero]
  rw [map_mul, h0, mul_zero]

/-- **At a real time** it is the weighted sum of the coefficients. -/
theorem mapKernel_evalTime_timeKernel (t : ℝ) :
    mapKernel (evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t)) (timeKernel κ m) =
      weightedKernel κ (fun i => t ^ i) m := by
  funext S
  simp only [mapKernel, timeKernel, weightedKernel, List.map_flatMap, List.map_map,
    Function.comp_def, map_mul, evalTime_constTime, PowerSeries.algebraMap_apply, map_pow]
  simp [evalTime]

/-- Its values at a real time. -/
theorem evalTime_collapseField_timeKernel (t : ℝ)
    (G : List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) :
    evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) ∘ collapseFieldLinear (timeKernel κ m) G =
      collapseField (weightedKernel κ (fun i => t ^ i) m)
        (evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) ∘ G) := by
  rw [evalTime_collapseField, mapKernel_evalTime_timeKernel]

/-- The values of the derivative in the time are those of the derivative of the family. -/
theorem listKernelValue_evalTime_timeDeriv_timeKernel (t : ℝ) {S : List W.Point}
    (hm : ∀ i, m S ≤ i → κ i S = []) (g : List W.Point → StateRing) :
    listKernelValue (mapKernel (evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t))
        (mapKernel timeDeriv (timeKernel κ m)) S) g =
      listKernelValue (derivativeKernel κ t m S) g := by
  rw [listKernelValue_derivativeKernel κ t hm, mapKernel, mapKernel, timeKernel,
    List.map_flatMap, List.map_flatMap, listKernelValue_flatMap,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hX : evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t)
      (timeDeriv (PowerSeries.C (Polynomial.X ^ i))) =
      algebraMap ℝ StateRing ((i : ℝ) * t ^ (i - 1)) := by
    ext1 k
    rw [coeff_evalTime, coeff_timeDeriv, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
      PowerSeries.coeff_C]
    split_ifs <;> simp [Polynomial.derivative_X_pow]
  simp only [listKernelValue, List.map_map, Function.comp_def, timeDeriv_mul, timeDeriv_constTime,
    mul_zero, add_zero, map_mul, evalTime_constTime, hX, mul_assoc, List.sum_map_mul_left,
    Algebra.smul_def]

/-- The values of the derivative of the operator at a real time. -/
theorem evalTime_collapseField_timeDeriv_timeKernel (t : ℝ)
    (hm : ∀ S i, m S ≤ i → κ i S = [])
    (G : List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) :
    evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) ∘
        collapseFieldLinear (mapKernel timeDeriv (timeKernel κ m)) G =
      collapseField (derivativeKernel κ t m)
        (evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) ∘ G) := by
  rw [evalTime_collapseField]
  exact funext fun l => splitSum_congr fun S T _ =>
    listKernelValue_evalTime_timeDeriv_timeKernel κ m t (hm S) _

end QuantisationTheory.BVBFV
