/-
Lemmas on the comultiplication `r` of the free algebra `'f`.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Canon.QuantumGroup.LusztigFreeComul
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigAlgebra

/-!
# Lemmas on the comultiplication `r`

The defining rules of `r` on all elements, its adjunction with the product for Lusztig's form,
`(r (x), y ⊗ z) = (x, y z)`, stated through contraction of the second tensor factor, and the
consequence that `r` maps the radical of the form into the kernel of `'f ⊗ 'f → f ⊗ f`.
-/

namespace QuantumGroup

open TensorProduct

/-- A tensor `s` of `V ⊗ W` over a field is killed by `id ⊗ g` as soon as all its contractions
`(id ⊗ φ z) s` with a family of functionals `φ z` vanish, provided that `g` kills every vector
killed by all `φ z`. -/
theorem tensor_map_eq_zero_of_contract {K V W W' ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (g : W →ₗ[K] W') (φ : ι → (W →ₗ[K] K)) (hφ : ∀ w, (∀ z, φ z w = 0) → g w = 0)
    (s : V ⊗[K] W)
    (hs : ∀ z, TensorProduct.rid K V (TensorProduct.map LinearMap.id (φ z) s) = 0) :
    TensorProduct.map LinearMap.id g s = 0 := by
  classical
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.Basis.ofVectorSpace K V) s
  have hc : ∀ i z, φ z (c i) = 0 := by
    intro i z
    have h := hs z
    rw [Finsupp.sum, map_sum, map_sum] at h
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul] at h
    have h2 := congrArg (fun v => (Module.Basis.ofVectorSpace K V).repr v i) h
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply, smul_eq_mul] at h2
    by_cases hi : i ∈ c.support
    · rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj
        simp [hj]
      · intro h'
        exact absurd hi h'
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [TensorProduct.map_tmul, hφ (c i) (fun z => hc i z), TensorProduct.tmul_zero]

namespace LusztigFree

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- On a monomial, `r` is given by the recursion `comulWord`. -/
theorem comul_word (w : List I) : comul C (word w) = comulWord C w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => comulWord C (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- `r (1) = 1 ⊗ 1`. -/
@[simp] theorem comul_one : comul C 1 = (1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1 := by
  rw [← word_nil, comul_word]; rfl

/-- The defining rule of `r`: `r (θ_i x) = (θ_i ⊗ 1) r (x) + (1 ⊗ θ_i) r (x)` for the twisted
product. -/
theorem comul_ι_mul (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (ι (RatFunc ℚ) i * x) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
          (comul C x) +
        TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) (comul C x) := by
  induction x using induction_word with
  | hw w => rw [← word_cons, comul_word, comul_word]; rfl
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add, map_add]
    abel
  | hsmul a x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, map_smul, map_smul, smul_add]

/-- `r (θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i`. -/
theorem comul_ι (i : I) : comul C (ι (RatFunc ℚ) i) =
    ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i := by
  have h := comul_ι_mul C i 1
  rw [mul_one, comul_one] at h
  rw [h]
  simp

/-- Contraction of the second tensor factor against `z` by the form:
`x₁ ⊗ x₂ ↦ (x₂, z) x₁`. -/
noncomputable def contract (z : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I :=
  (TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id ((form C).flip z)

/-- The contraction on pure tensors. -/
@[simp] theorem contract_tmul (z x₁ x₂ : FreeAlgebra (RatFunc ℚ) I) :
    contract C z (x₁ ⊗ₜ[RatFunc ℚ] x₂) = form C x₂ z • x₁ := by
  simp [contract]

/-- Contraction commutes with left multiplication by `θ_i ⊗ 1`. -/
theorem contract_map_mulLeft (i : I) (z : FreeAlgebra (RatFunc ℚ) I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    contract C z (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i))
      LinearMap.id t) = ι (RatFunc ℚ) i * contract C z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ => simp
  | add a b ha hb => simp only [map_add, ha, hb, mul_add]

/-- Contraction after left multiplication by `1 ⊗ θ_i` for the twisted product. -/
theorem contract_map_twist_mulLeft (i : I) (z : FreeAlgebra (RatFunc ℚ) I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    contract C z (TensorProduct.map (twist C i).toLinearMap
      (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • twist C i (contract C (der C i z) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      contract_tmul, form_ι_mul, map_smul, smul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- The adjunction of `r` with the product: `(r (x), y ⊗ z) = (x, y z)`, where the left side is
computed by contracting the second factor of `r (x)` against `z` and pairing with `y`. -/
theorem form_contract_comul (x y z : FreeAlgebra (RatFunc ℚ) I) :
    form C (contract C z (comul C x)) y = form C x (y * z) := by
  induction x using induction_word generalizing y z with
  | hw w =>
    induction w generalizing y z with
    | nil =>
      rw [word_nil, comul_one, contract_tmul, map_smul, LinearMap.smul_apply, form_one, form_one,
        form_one, map_mul, smul_eq_mul, mul_comm]
    | cons i w ih =>
      rw [word_cons, comul_ι_mul, map_add, contract_map_mulLeft, contract_map_twist_mulLeft,
        map_add, LinearMap.add_apply, form_ι_mul, ih, map_smul, LinearMap.smul_apply, form_twist,
        ih, form_ι_mul, der_mul, map_add, smul_eq_mul, mul_add]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The comultiplication `r` maps the radical of the form into the kernel of the projection
`'f ⊗ 'f → f ⊗ f`. -/
theorem map_mk_comul_eq_zero {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0) :
    TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
      (comul C x) = 0 := by
  have key : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      ∀ z, TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map LinearMap.id ((form C).flip z)
          (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap LinearMap.id t)) =
        LusztigAlgebraB.mk C (contract C z t) := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have h := tensor_map_eq_zero_of_contract (LusztigAlgebraB.mk C).toLinearMap
    (fun z => (form C).flip z)
    (fun w hw => (LusztigAlgebraB.mk_eq_zero_iff C w).mpr hw)
    (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap LinearMap.id (comul C x))
    (fun z => by
      rw [key]
      refine (LusztigAlgebraB.mk_eq_zero_iff C _).mpr fun y => ?_
      rw [form_contract_comul, hx])
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at h
  exact h

end LusztigFree

end QuantumGroup
