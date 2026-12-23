/-
Degrees and self-duality on the coefficients of forms in dimension four.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coefficients

/-!
# Degrees of coefficients

On the coefficients of forms the part of one degree is a projection.  In dimension four the star
preserves the degree two and is there an involution.

## Main definitions

* `FormCoeff.degree k`: the part of degree `k`.

## Main results

* `FormCoeff.inner_star`: the star preserves inner products.
* `FormCoeff.degree_two_star`, `FormCoeff.star_star`: the star in degree two.
-/

open Module Finset
open scoped RealInnerProductSpace

noncomputable section

namespace FormCoeff

variable {n : ℕ}

/-- The part of degree `k`. -/
def degree (k : ℕ) : Coeff n →L[ℝ] Coeff n :=
  signedReindex (fun S => if S.card = k then 1 else 0) id

/-- The coefficients of the part of degree `k`. -/
theorem degree_apply (k : ℕ) (u : Coeff n) (S : Finset (Fin n)) :
    degree k u S = if S.card = k then u S else 0 :=
  (ite_mul _ _ _ _).trans (by simp)

/-- The parts are projections. -/
theorem degree_degree (k : ℕ) (u : Coeff n) : degree k (degree k u) = degree k u := by
  ext S
  simp only [degree_apply]
  split_ifs <;> rfl

/-- The star preserves inner products. -/
theorem inner_star (u v : Coeff n) : ⟪star u, star v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, star_apply]
  refine Fintype.sum_bijective _ compl_bijective _ _ fun S => ?_
  linear_combination (u Sᶜ * v Sᶜ) * starSign_mul_self Sᶜ

section Four

/-- The star keeps the degree two. -/
theorem degree_two_star (u : Coeff 4) : degree 2 (star u) = star (degree 2 u) := by
  ext S
  simp only [degree_apply, star_apply, Finset.card_compl, Fintype.card_fin]
  have := (Finset.card_le_univ S).trans (Fintype.card_fin 4).le
  split_ifs <;> first | omega | rfl | ring

/-- On degree two the star is an involution. -/
theorem star_star {u : Coeff 4} (hu : degree 2 u = u) : star (star u) = u := by
  ext S
  rw [star_apply, star_apply, compl_compl, ← mul_assoc, mul_comm (starSign Sᶜ),
    starSign_mul_starSign_compl]
  by_cases hS : S.card = 2
  · rw [hS, Finset.card_compl, hS]
    norm_num
  · have h := congrArg (fun w : Coeff 4 => w S) hu
    rw [degree_apply, if_neg hS] at h
    rw [← h, mul_zero]

end Four

end FormCoeff
