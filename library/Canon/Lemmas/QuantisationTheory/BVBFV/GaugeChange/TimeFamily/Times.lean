/-
Families in the time known by their values at natural times.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeAssembly
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Families known by their values

A polynomial in the time over Laurent polynomials is known by its values at the natural numbers,
so identities and membership pass from these times to families.

## Main results

* `QuantisationTheory.BVBFV.eq_of_evalTime_eq`: families with equal values at all natural times.
* `QuantisationTheory.BVBFV.mem_timeFunctionals_of_evalTime`
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

section Times

variable {α : Type*}

/-- **A family is known by its values at the natural times.** -/
theorem eq_of_evalTime_eq {x y : PowerSeries (LaurentPolynomial ℂ)[X]}
    (h : ∀ r : ℕ, evalTime (r : LaurentPolynomial ℂ) x = evalTime (r : LaurentPolynomial ℂ) y) :
    x = y := by
  refine PowerSeries.ext fun k => Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun r : ℕ => (r : LaurentPolynomial ℂ))
      (fun a b hab => ?_) fun r => ?_)
  · have hab' : LaurentPolynomial.C (R := ℂ) a = LaurentPolynomial.C (b : ℂ) := by
      simpa using hab
    exact Nat.cast_injective (RingHom.injective (LaurentPolynomial.C (R := ℂ)) hab')
  have := congrArg (PowerSeries.coeff k) (h r)
  rwa [coeff_evalTime, coeff_evalTime] at this

/-- The same for functions. -/
theorem funext_evalTime {G G' : α → PowerSeries (LaurentPolynomial ℂ)[X]}
    (h : ∀ r : ℕ, evalTime (r : LaurentPolynomial ℂ) ∘ G =
      evalTime (r : LaurentPolynomial ℂ) ∘ G') : G = G' :=
  funext fun l => eq_of_evalTime_eq fun r => congrFun (h r) l

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- **A family is formal and symmetric in the letters if all its values are.** -/
theorem mem_timeFunctionals_of_evalTime
    {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (h : ∀ r : ℕ, evalTime (r : LaurentPolynomial ℂ) ∘ F ∈
        formalFunctionals (G.variables ι) StateRing ∧
      IsWordSymmetric G (evalTime (r : LaurentPolynomial ℂ) ∘ F)) :
    F ∈ timeFunctionals ι G := by
  refine ⟨⟨fun pre post i v v' => eq_of_evalTime_eq fun r => ?_,
    fun pre post i c v => eq_of_evalTime_eq fun r => ?_,
    fun pre post x y => eq_of_evalTime_eq fun r => ?_⟩,
    fun pre post inA u v a b q α => eq_of_evalTime_eq fun r => ?_⟩
  · rw [map_add]
    exact (h r).1.1 pre post i v v'
  · refine ((h r).1.2.1 pre post i c v).trans ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    refine congrArg (· * _) (PowerSeries.ext fun k => ?_)
    rw [coeff_evalTime, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  · refine ((h r).1.2.2 pre post x y).trans ?_
    simp [koszulSign]
  · refine ((h r).2 pre post inA u v a b q α).trans ?_
    simp [koszulSign]

end Times

end QuantisationTheory.BVBFV

end
