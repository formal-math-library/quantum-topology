/-
Constants that are combinations of functions with integral zero.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Constant combinations

Let an integral be zero on a submodule of an algebra.  A combination of elements of the submodule,
with coefficients in a faithfully flat extension, is no constant unless it is zero.

## Main result

* `eq_zero_of_forall_algHom`
-/

open TensorProduct

/-- A constant that is a combination of functions with integral zero is zero. -/
theorem eq_zero_of_forall_algHom {k B H C : Type*} [Field k] [IsAlgClosed k] [CommRing B]
    [CommRing H] [Algebra k H] [Algebra B H] [CommRing C] [Algebra B C] [Module.FaithfullyFlat B C]
    [Algebra.FiniteType k (H ⊗[B] C)] [IsReduced (H ⊗[B] C)] {N : Submodule B H} {μ : H →ₗ[k] k}
    (hμ : μ 1 = 1) (hN : ∀ x ∈ N, μ x = 0) {n : ℕ} {x : Fin n → H} (hx : ∀ i, x i ∈ N)
    (c : Fin n → C) {r : k} (h : ∀ p : H ⊗[B] C →ₐ[k] k, p (∑ i, x i ⊗ₜ c i) = r) : r = 0 := by
  -- the combination is the constant
  have h1 : ∑ i, x i ⊗ₜ c i = algebraMap k (H ⊗[B] C) r := by
    have := isJacobsonRing_of_finiteType (A := k) (B := H ⊗[B] C)
    refine sub_eq_zero.1 (isNilpotent_iff_eq_zero.1 (mem_nilradical.1 ?_))
    rw [nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k ((H ⊗[B] C) ⧸ m)
    let e := AlgEquiv.ofBijective (Algebra.ofId k ((H ⊗[B] C) ⧸ m))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := (H ⊗[B] C) ⧸ m))
    have h2 := h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact e.symm.injective (h2.trans (e.symm.commutes r).symm)
  have h2 : algebraMap k H r ∈ N := by
    refine (Submodule.Quotient.mk_eq_zero N).1
      (Module.FaithfullyFlat.tensorProduct_mk_injective (A := B) (B := C) (H ⧸ N) ?_)
    have h3 := congrArg (fun t => TensorProduct.comm B (H ⧸ N) C (N.mkQ.rTensor C t)) h1
    simp only [map_sum, LinearMap.rTensor_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).2 (hx _), zero_tmul, map_zero, Finset.sum_const_zero] at h3
    rw [map_zero, h3]
    rfl
  rw [← hN _ h2, Algebra.algebraMap_eq_smul_one, map_smul, hμ, smul_eq_mul, mul_one]
