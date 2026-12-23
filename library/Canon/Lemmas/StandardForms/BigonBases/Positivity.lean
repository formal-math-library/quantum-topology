/-
Positivity of the geometric bases of the bigon, as a property of the coefficients.
-/
import Canon.Lemmas.Algebra.LaurentNonneg
import Canon.Lemmas.Skein.BigonPositivity
import Canon.Lemmas.StandardForms.BigonBases.Basis
import Canon.Lemmas.StandardForms.BigonBases.Coefficients

/-!
# Positivity of the coefficients

In any basis of the module whose members are the canonical, or the positively ordered, diagrams
of the bigon, the coefficients of a product of two members and the coefficients of the coproduct
of a member are values at `q = r²` of Laurent polynomials with nonnegative coefficients.

## Main results

* `StandardForms.BigonBases.repr_mul_mem`: the coefficients of products.
* `StandardForms.BigonBases.repr_coproduct_mem`: the coefficients of coproducts.
-/

open scoped Manifold TensorProduct
open Set Module Skein Skein.Bigon

noncomputable section

namespace StandardForms.BigonBases

variable (R : Type*) [CommRing R] (r : Rˣ) {ι : Type*}
  (b : Basis ι R (StatedSkein orientation R r))
  (hb : range b ∈ ({canonicalBasis R r, positiveBasis R r} :
    Set (Set (StatedSkein orientation R r))))

include hb in
/-- The coefficients of a product of two members of either geometric basis are Laurent
polynomials in `q = r²` with nonnegative coefficients. -/
theorem repr_mul_mem (i j k : ι) :
    b.repr (b i * b j) k ∈
      (LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom R) (r ^ 2)) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_oqSL2 R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  rw [LaurentPolynomial.map_eval₂_nonneg_int (r ^ 2)]
  exact repr_mem_of_mem_span b _
    (((image_basis_eq_kashiwaraBasis_and_positivity_of_algEquiv R r φ hφ Δ hΔ).2 _ hb).1
      _ ⟨i, rfl⟩ _ ⟨j, rfl⟩) k

include hb in
/-- The coefficients of the coproduct of a member of either geometric basis, in the basis of the
tensors of two members, are Laurent polynomials in `q = r²` with nonnegative coefficients. -/
theorem repr_coproduct_mem
    {Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r}
    (hΔ : IsCoproduct R r Δ) (i : ι) (p : Fin 2 → ι) :
    (Basis.piTensorProduct fun _ : Fin 2 => b).repr (Δ (b i)) p ∈
      (LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom R) (r ^ 2)) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_oqSL2 R r
  rw [LaurentPolynomial.map_eval₂_nonneg_int (r ^ 2)]
  exact repr_piTensorProduct_mem_of_mem_span b _
    (((image_basis_eq_kashiwaraBasis_and_positivity_of_algEquiv R r φ hφ Δ hΔ).2 _ hb).2
      _ ⟨i, rfl⟩) p

end StandardForms.BigonBases
