/-
Series of symmetric functions of one degree in the Schur functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.Lemmas.SkeinStructure.SchurDegree
import Canon.Lemmas.Young.Covers

/-!
# Series of one degree in the Schur functions

A series whose coefficients involve only diagrams of `n` cells is the sum, over these diagrams, of
its Schur series times the Schur functions.  The Schur series of a product are then given by the
structure constants, and the specialised series by the values of the Schur functions.

## Main results

* `SkeinStructure.PlaneCurve.eq_sum_schurSeries`: the expansion of the series.
* `SkeinStructure.PlaneCurve.schurSeries_mul`: the Schur series of a product.
* `SkeinStructure.PlaneCurve.evalSeries_eq_sum`: the specialised series.
-/

noncomputable section

open MvPolynomial
open SymmetricFunction (schur schurBasis schurBasis_apply partWeight isWeightedHomogeneous_schur)

namespace SkeinStructure.PlaneCurve

/-- A homogeneous symmetric function involves only diagrams of its degree. -/
theorem repr_eq_zero_of_isWeightedHomogeneous {R : Type*} [CommRing R] {f : MvPolynomial ℕ R}
    {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) {μ : YoungDiagram} (h : μ.card ≠ d) :
    (schurBasis R).repr f μ = 0 :=
  by_contra fun h' => h (Macdonald.card_eq_of_repr_ne_zero hf h')

/-- A symmetric function with diagrams of `n` cells is the sum over these diagrams. -/
theorem eq_sum_repr_of_forall_card {n : ℕ} {f : MvPolynomial ℕ ℤ}
    (hf : ∀ μ : YoungDiagram, μ.cells.card ≠ n → (schurBasis ℤ).repr f μ = 0) :
    f = ∑ μ ∈ YoungDiagram.ofCard n, (schurBasis ℤ).repr f μ • schur ℤ μ := by
  conv_lhs => rw [← (schurBasis ℤ).linearCombination_repr f, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ (s := YoungDiagram.ofCard n)
    (fun μ hμ => YoungDiagram.mem_ofCard.2 ?_) _ fun μ _ => by simp]
  · exact Finset.sum_congr rfl fun μ _ => by rw [schurBasis_apply]
  · by_contra h
    exact Finsupp.mem_support_iff.1 hμ (hf μ h)

variable {n m : ℕ} {G G' : PowerSeries (MvPolynomial ℕ ℤ)}

/-- **A series of degree `n` is the sum of its Schur series times the Schur functions.** -/
theorem eq_sum_schurSeries (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ n →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0) :
    G = ∑ μ ∈ YoungDiagram.ofCard n,
      PowerSeries.map (Int.castRingHom _) (schurSeries μ G) * PowerSeries.C (schur ℤ μ) := by
  refine PowerSeries.ext fun l => ?_
  rw [map_sum, eq_sum_repr_of_forall_card (hG l)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, schurSeries, PowerSeries.coeff_mk,
    eq_intCast, zsmul_eq_mul]

/-- The Schur series are additive. -/
theorem schurSeries_sum {ι : Type*} (μ : YoungDiagram) (t : Finset ι)
    (F : ι → PowerSeries (MvPolynomial ℕ ℤ)) :
    schurSeries μ (∑ i ∈ t, F i) = ∑ i ∈ t, schurSeries μ (F i) :=
  PowerSeries.ext fun l => by simp [schurSeries, map_sum, Finsupp.finsetSum_apply]

/-- The Schur series of an integral series times one symmetric function. -/
theorem schurSeries_map_mul_C (ρ : YoungDiagram) (a : PowerSeries ℤ) (f : MvPolynomial ℕ ℤ) :
    schurSeries ρ (PowerSeries.map (Int.castRingHom _) a * PowerSeries.C f) =
      a * PowerSeries.C ((schurBasis ℤ).repr f ρ) := by
  refine PowerSeries.ext fun l => ?_
  rw [schurSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_map, eq_intCast, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

/-- **The Schur series of a product of series of degrees `n` and `m`.** -/
theorem schurSeries_mul (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ n →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0)
    (hG' : ∀ l (μ : YoungDiagram), μ.cells.card ≠ m →
      (schurBasis ℤ).repr (PowerSeries.coeff l G') μ = 0) (ρ : YoungDiagram) :
    schurSeries ρ (G * G') = ∑ μ ∈ YoungDiagram.ofCard n, ∑ ν ∈ YoungDiagram.ofCard m,
      schurSeries μ G * schurSeries ν G' *
        PowerSeries.C ((schurBasis ℤ).repr (schur ℤ μ * schur ℤ ν) ρ) := by
  conv_lhs => rw [eq_sum_schurSeries hG, eq_sum_schurSeries hG', Finset.sum_mul_sum,
    schurSeries_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [schurSeries_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul PowerSeries.C, schurSeries_map_mul_C]

/-- The product of two Schur functions involves only the diagrams of the sum of their degrees. -/
theorem repr_schur_mul_schur_eq_zero {μ ν ρ : YoungDiagram}
    (h : ρ.cells.card ≠ μ.cells.card + ν.cells.card) :
    (schurBasis ℤ).repr (schur ℤ μ * schur ℤ ν) ρ = 0 :=
  repr_eq_zero_of_isWeightedHomogeneous
    ((isWeightedHomogeneous_schur ℤ μ).mul (isWeightedHomogeneous_schur ℤ ν)) h

/-- **The specialised series of a series of degree `n`.** -/
theorem evalSeries_eq_sum (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ n →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0) :
    evalSeries G = ∑ μ ∈ YoungDiagram.ofCard n,
      PowerSeries.map (Int.castRingHom _) (schurSeries μ G) * unknotEval (schur ℤ μ) := by
  refine PowerSeries.ext fun l => ?_
  rw [evalSeries, PowerSeries.coeff_mk, map_sum]
  simp only [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [eq_sum_repr_of_forall_card (hG j)]
  simp only [schurSeries, PowerSeries.coeff_mk, map_sum, zsmul_eq_mul, map_mul,
    map_intCast, eq_intCast]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

end SkeinStructure.PlaneCurve

end
