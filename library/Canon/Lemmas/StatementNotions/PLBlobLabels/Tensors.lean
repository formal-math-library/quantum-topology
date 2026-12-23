import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products of modules of linear combinations

## Main results

* `PLBlob.exists_coefficient_product`: the product of the sums of coefficients.
* `PLBlob.lof_tprod_ne_zero`: a pure tensor is not zero if its factors have sum of coefficients `1`.
* `PLBlob.eq_of_lof_tprod_eq`: such a pure tensor lies in no other summand.
-/

open DirectSum TensorProduct

namespace PLBlob

variable {K ι τ : Type*} [CommRing K] [DecidableEq ι] {F : τ → Type*}

/-- The product of the sums of coefficients. -/
theorem exists_coefficient_product [Fintype τ] (N : ι → ∀ t, Submodule K (F t →₀ K)) :
    ∃ φ : (⨁ i, ⨂[K] t, N i t) →ₗ[K] K, ∀ i w,
      φ (lof K ι (fun i => ⨂[K] t, N i t) i (PiTensorProduct.tprod K w)) =
        ∏ t, Finsupp.linearCombination K (fun _ => (1 : K)) (w t).1 :=
  ⟨toModule K ι K fun i => PiTensorProduct.lift <|
    (MultilinearMap.mkPiAlgebra K τ K).compLinearMap fun t =>
      Finsupp.linearCombination K (fun _ => (1 : K)) ∘ₗ (N i t).subtype, fun _ _ =>
    (toModule_lof ..).trans (PiTensorProduct.lift.tprod _)⟩

variable [Nontrivial K] [Finite τ] {N : ι → ∀ t, Submodule K (F t →₀ K)} {i : ι} {w : ∀ t, N i t}
  (hw : ∀ t, Finsupp.linearCombination K (fun _ => (1 : K)) (w t).1 = 1)
include hw

/-- A pure tensor in a direct sum of tensor products of modules of linear combinations is not zero
if the sum of the coefficients of each factor is `1`. -/
theorem lof_tprod_ne_zero :
    lof K ι (fun i => ⨂[K] t, N i t) i (PiTensorProduct.tprod K w) ≠ 0 := fun h => by
  have := Fintype.ofFinite τ
  obtain ⟨φ, hφ⟩ := exists_coefficient_product N
  have h0 := hφ i w
  rw [h, map_zero, Finset.prod_eq_one fun t _ => hw t] at h0
  exact zero_ne_one h0

/-- Such a pure tensor lies in no other summand. -/
theorem eq_of_lof_tprod_eq {j : ι} {z : ⨂[K] t, N j t}
    (h : lof K ι (fun i => ⨂[K] t, N i t) i (PiTensorProduct.tprod K w) =
      lof K ι (fun i => ⨂[K] t, N i t) j z) : i = j := by
  by_contra hij
  have h0 := congrArg (component K ι _ i) h
  rw [component.lof_self, component.of, dif_neg (Ne.symm hij)] at h0
  exact lof_tprod_ne_zero hw (by rw [h0, map_zero])

end PLBlob
