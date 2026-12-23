/-
The tensor square of a proper extension field over the ground field is not a field.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor square of a field extension

For a field `K` that is an algebra over a field `k`, the ring `K ⊗[k] K` is a field only when
`K` is `k`. This is the algebra behind the failure of fusion categories over a field that is
not algebraically closed to be closed under the Deligne–Kelly product, unless the
endomorphisms of their unit objects are the scalars.

* `PrTensorLemmas.tmul_one_ne_one_tmul`: for `x` in `K` outside the image of `k`, the
  elements `x ⊗ 1` and `1 ⊗ x` of `K ⊗[k] K` are different.
* `PrTensorLemmas.not_isField_tensorProduct_self`: if `k → K` is not surjective, then
  `K ⊗[k] K` is not a field.
-/

namespace PrTensorLemmas

open TensorProduct

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- For an element `x` of an extension field `K` of `k` that is not the image of a scalar,
the elements `x ⊗ 1` and `1 ⊗ x` of `K ⊗[k] K` are different: a `k`-linear form on `K` that
vanishes at `1` and not at `x` separates them. -/
theorem tmul_one_ne_one_tmul {x : K} (hx : x ∉ Set.range (algebraMap k K)) :
    x ⊗ₜ[k] (1 : K) ≠ (1 : K) ⊗ₜ[k] x := by
  intro heq
  have hxW : x ∉ Submodule.span k {(1 : K)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    exact hx ⟨a, by rw [← ha, Algebra.smul_def, mul_one]⟩
  obtain ⟨f, hfx, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxW inferInstance
  have hf1 : f 1 = 0 := by
    have h1 : f 1 ∈ (Submodule.span k {(1 : K)}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rw [hfW] at h1
    simpa using h1
  have h := congrArg (fun t => TensorProduct.lid k K (TensorProduct.map f LinearMap.id t)) heq
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.lid_tmul, hf1,
    zero_smul] at h
  exact hfx (by simpa using h)

/-- If the field `K` is a proper extension of `k`, then `K ⊗[k] K` is not a field: for `x`
outside the image of `k` the element `x ⊗ 1 - 1 ⊗ x` is not zero, and the multiplication
`K ⊗[k] K → K` sends it to zero. -/
theorem not_isField_tensorProduct_self (h : ¬ Function.Surjective (algebraMap k K)) :
    ¬ IsField (K ⊗[k] K) := by
  intro hF
  obtain ⟨x, hx⟩ := not_forall.1 h
  have hz : x ⊗ₜ[k] (1 : K) - (1 : K) ⊗ₜ[k] x ≠ 0 :=
    sub_ne_zero.2 (tmul_one_ne_one_tmul k K (fun ⟨a, ha⟩ => hx ⟨a, ha⟩))
  obtain ⟨w, hw⟩ := hF.mul_inv_cancel hz
  have h1 := congrArg (Algebra.TensorProduct.lmul' k (S := K)) hw
  simp at h1

end PrTensorLemmas
