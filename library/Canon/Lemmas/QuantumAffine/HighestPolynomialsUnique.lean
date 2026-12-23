/-
Uniqueness of the polynomials of a highest ℓ-weight vector of a simple module.
-/
import Canon.Lemmas.QuantumAffine.DrinfeldTuple

/-!
# The polynomials of a simple module are unique

`QuantumGroup.QuantumAffine.IsHighestLWeightVector.polynomials_unique`: in a simple type 1 module,
for `q` not a root of unity, any two highest ℓ-weight vectors have the same polynomials.
-/

namespace QuantumGroup.QuantumAffine

open Polynomial

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- In a simple type 1 module highest ℓ-weight vectors have one tuple of polynomials. -/
theorem IsHighestLWeightVector.polynomials_unique {V : TypeOneModule C q}
    [IsSimpleModule (QuantumAffine C q) V] (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {P Q : I → ℂ[X]} {v w : V} (hv : IsHighestLWeightVector C q V P v)
    (hw : IsHighestLWeightVector C q V Q w) : P = Q := by
  have hfr : ∀ R : I → ℂ[X],
      (fun i => frPolynomial C q i ((R i).comp (Polynomial.C (qPow C q i : ℂ) * X))) = R :=
    fun R => funext fun i => by simp [frPolynomial, comp_assoc, ← mul_assoc, ← map_mul]
  have h0 : ∀ {R : I → ℂ[X]} {u : V}, IsHighestLWeightVector C q V R u →
      HasDrinfeldTuple C q V fun i => (R i).comp (Polynomial.C (qPow C q i : ℂ) * X) :=
    fun {R u} hu => ⟨fun i => by
      simp only [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_X, mul_zero]
      rw [← coeff_zero_eq_eval_zero]
      exact (hu.2.2.2 i).1, V.typeOne, u, (hfr R).symm ▸ hu,
      IsSimpleModule.span_singleton_eq_top _ hu.1⟩
  rw [← hfr P, ← hfr Q]
  have := hasDrinfeldTuple_unique hC hq V.typeOne (h0 hv) (h0 hw)
  funext i
  rw [congrFun this i]

end QuantumGroup.QuantumAffine
