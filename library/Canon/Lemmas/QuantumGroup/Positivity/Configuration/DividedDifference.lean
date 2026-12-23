import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Div

/-!
# Divided differences of polynomials over root sets

The sum of the values of a polynomial at the roots of a product of distinct linear factors, each
divided by the product of its differences with the other roots, is a coefficient of a remainder.
So it is polynomial in the coefficients of the polynomial and of the product, whatever the roots.

## Main results

* `QuantumGroup.Positivity.sum_eval_div_prod_sub`
* `QuantumGroup.Positivity.sum_eval_map_div_prod_sub`
-/

open Polynomial Finset

namespace QuantumGroup.Positivity

variable {L : Type*} [Field L] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → L}

/-- The divided difference of a polynomial over distinct nodes is the top coefficient of its
remainder by the product of the linear factors. -/
theorem sum_eval_div_prod_sub (hv : Set.InjOn v s) (P : L[X]) :
    ∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) =
      (P %ₘ Lagrange.nodal s v).coeff (s.card - 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (Lagrange.nodal s v).Monic := Lagrange.nodal_monic
  have hdeg : (P %ₘ Lagrange.nodal s v).degree < s.card := by
    simpa [Lagrange.degree_nodal] using degree_modByMonic_lt P hN
  rw [Lagrange.coeff_eq_sum hv hdeg]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  conv_lhs => rw [← modByMonic_add_div P (Lagrange.nodal s v)]
  simp [Lagrange.eval_nodal_at_node hi]

variable {A : Type*} [CommRing A] (φ : A →+* L) {N : A[X]}

/-- Over a ring mapping to the field, a divided difference is the image of one element, as soon
as the product of the linear factors comes from the ring. -/
theorem sum_eval_map_div_prod_sub (hv : Set.InjOn v s) (hN : N.Monic)
    (hNφ : N.map φ = Lagrange.nodal s v) (P : A[X]) :
    ∑ i ∈ s, (P.map φ).eval (v i) / ∏ j ∈ s.erase i, (v i - v j) =
      φ ((P %ₘ N).coeff (s.card - 1)) := by
  rw [sum_eval_div_prod_sub hv, ← hNφ, ← map_modByMonic φ hN, coeff_map]

end QuantumGroup.Positivity
