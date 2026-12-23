/-
Linear forms in the ideal of the squares, over any field.
-/
import Canon.Lemmas.Dowlin.CircleAlgebra

/-!
# The algebra of the circles over any field

The facts on linear forms that `Dowlin.CircleAlgebra` draws from evaluations at vectors of
signs hold over every field, also of characteristic two: the members of the ideal of the squares
have no square-free monomials, so they can be read off from the coefficients.

## Main results

* `FarTopology.KH.coeff_eq_zero_of_mem_squareIdeal`: no square-free monomials.
* `FarTopology.KH.linear_eq_zero_of_mem`: no linear forms in the ideal.
-/

open MvPolynomial Dowlin

namespace FarTopology.KH

variable {K : Type*} [Field K] {C : Type*}

/-- A member of the ideal of the squares has no square-free monomial. -/
theorem coeff_eq_zero_of_mem_squareIdeal {f : MvPolynomial C K} (hf : f ∈ squareIdeal K C)
    {m : C →₀ ℕ} (hm : ∀ a, m a ≤ 1) : coeff m f = 0 := by
  classical
  have hsq : ∀ (a : C) (q : MvPolynomial C K), coeff m (X a ^ 2 * q) = 0 := fun a q => by
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro h
    have h' := h a
    have := hm a
    rw [Finsupp.single_eq_same] at h'
    omega
  suffices h : ∀ g, coeff m (g * f) = 0 by simpa using h 1
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    intro g
    rw [mul_comm g, sub_mul, coeff_sub, hsq, hsq, sub_zero]
  | zero => simp
  | add x y _ _ hx hy => intro g; rw [mul_add, coeff_add, hx, hy, add_zero]
  | smul r x _ hx => intro g; rw [smul_eq_mul, ← mul_assoc]; exact hx _

variable [Fintype C]

/-- A linear form in the ideal of the squares is zero. -/
theorem linear_eq_zero_of_mem {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    (hmem : f ∈ squareIdeal K C) : f = 0 := by
  classical
  rw [eq_sum_of_isHomogeneous_one hf]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [coeff_eq_zero_of_mem_squareIdeal hmem fun b => ?_, zero_smul]
  rw [Finsupp.single_apply]
  split_ifs <;> omega

end FarTopology.KH
