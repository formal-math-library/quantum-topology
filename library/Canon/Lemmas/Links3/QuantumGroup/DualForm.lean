/-
The dual lattice of Lusztig's integral form is closed under products.
-/
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords
import Canon.Lemmas.QuantumGroup.LusztigTwisted

/-!
# The form of a product against the integral form

Lusztig's form on the algebra `f` is adjoint to the comultiplication `r`: `(x y, z)` is the value of
`x ⊗ y` on `r (z)`.  Since `r` maps the integral form `A_f` to sums of tensors of its elements, a
product of two elements that pair with `A_f` in `ℤ[q, q⁻¹]` does so too.

## Main results

* `Published3.Links.DualForm.form_mul_left`: the adjunction.
* `Published3.Links.DualForm.form_mul_mem`: the values of the form at a product.
-/

namespace Published3.Links.DualForm

open QuantumGroup QuantumGroup.LusztigAlgebraB TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- The adjunction of the comultiplication with the product: `(x y, z) = (x ⊗ y, r (z))`. -/
theorem form_mul_left (x y z : LusztigAlgebraB C) :
    form C (x * y) z = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (form C x) (form C y) (comul C z)) := by
  induction x using induction_on with
  | h a =>
  induction y using induction_on with
  | h b =>
  induction z using induction_on with
  | h c =>
    rw [← map_mul, form_mk, LusztigFree.form_symm, ← LusztigFree.form_contract_comul, comul_mk]
    generalize LusztigFree.comul C c = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [LusztigFree.contract_tmul, map_smul, LinearMap.smul_apply, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, form_mk, LinearMap.mul'_apply, smul_eq_mul]
      rw [LusztigFree.form_symm C u, LusztigFree.form_symm C v, mul_comm]
    | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

/-- If `x` and `y` pair with the integral form in `ℤ[q, q⁻¹]`, so does `x y`. -/
theorem form_mul_mem {x y : LusztigAlgebraB C}
    (hx : ∀ z ∈ integralForm C, form C x z ∈ laurentSubalgebra ℤ ℚ)
    (hy : ∀ z ∈ integralForm C, form C y z ∈ laurentSubalgebra ℤ ℚ)
    {z : LusztigAlgebraB C} (hz : z ∈ integralForm C) :
    form C (x * y) z ∈ laurentSubalgebra ℤ ℚ := by
  obtain ⟨l, -, hl⟩ := exists_comul_eq_sum_of_mem_integralForm C hz
  rw [form_mul_left, hl]
  clear hl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, map_add, map_add, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    exact add_mem (mul_mem (hx _ p.1.2) (hy _ p.2.2)) ih

end Published3.Links.DualForm
