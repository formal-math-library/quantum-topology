/-
Monic polynomials given by their lower coefficients.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Monic polynomials given by their lower coefficients

The polynomial `X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` is monic of degree `d`, and over the complex
numbers it has `d` roots, counted with multiplicity.
-/

open Polynomial

/-- The polynomial `X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` has degree `d`. -/
theorem Polynomial.natDegree_X_pow_add_sum_fin {R : Type*} [Semiring R] [Nontrivial R] {d : ℕ}
    (e : Fin d → R) : (X ^ d + ∑ i : Fin d, C (e i) * X ^ (i : ℕ)).natDegree = d := by
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt e

/-- The polynomial `X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` is monic. -/
theorem Polynomial.monic_X_pow_add_sum_fin {R : Type*} [Semiring R] [Nontrivial R] {d : ℕ}
    (e : Fin d → R) : (X ^ d + ∑ i : Fin d, C (e i) * X ^ (i : ℕ)).Monic :=
  monic_X_pow_add (degree_sum_fin_lt e)

/-- A complex polynomial `X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` has `d` roots, counted with
multiplicity. -/
theorem Polynomial.card_roots_X_pow_add_sum_fin {d : ℕ} (e : Fin d → ℂ) :
    Multiset.card (X ^ d + ∑ i : Fin d, C (e i) * X ^ (i : ℕ)).roots = d := by
  rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_X_pow_add_sum_fin]
