/-
The defining relations of the h-adic quantum group with a parameter for each component do not
change when every parameter is replaced by its negative.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Relations

/-!
# The quantum group `UhComp.ofSeries` at the families `t` and `-t`

The relations of `QuantumGroup.UhComp.ofSeries k C t` are those of
`QuantumGroup.UhComp.ofSeries k C (-t)`: the series `sinh(h T s) / sinh(h s)` is even in `s`, and
the quantum binomial coefficients at `q_i` and at `q_i⁻¹` agree.  So there is an algebra map from
the algebra at `-t` to the algebra at `t` that sends every generator `E_i`, `F_i`, `H_i` to the
generator of the same name; it sends `K_i` to `K_i⁻¹`, as `e^{-d_i t_i h H_i}` is the inverse of
`e^{d_i t_i h H_i}`.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.ofNeg`: the algebra map
  `UhComp.ofSeries k C (-t) → UhComp.ofSeries k C t`.

## Main statements

* `QuantumGroup.UhComp.ofSeries.preEval_eq_zero_of_neg`: elements that satisfy the relations at `-t`
  satisfy the relations at `t`.
* `QuantumGroup.UhComp.ofSeries.ofNeg_K`, `QuantumGroup.UhComp.ofSeries.ofNeg_K_inv`: the map
  exchanges `K_i` and `K_i⁻¹`.
* `QuantumGroup.UhComp.ofSeries.preEval_eq_zero_of_tensor_inv`: the elements
  `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `F_i ⊗ K_i + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the tensor square satisfy
  the defining relations.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

namespace UhComp.ofSeries

open UhB (cartanArg cartanSeries_neg preEval q_neg_eq qSerre_inv)

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I}
  {t : C.Component → k⟦X⟧}

section Complete

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Elements of a complete algebra that satisfy the defining relations of the quantum group
`UhComp.ofSeries` at the family `-t` satisfy the relations at the family `t`. -/
theorem preEval_eq_zero_of_neg (e f h : I → B)
    (hrel : ∀ r ∈ relators k C (-t), preEval k e f h r = 0) :
    ∀ r ∈ relators k C t, preEval k e f h r = 0 := by
  have hE := lift_E e f h hrel
  have hF := lift_F e f h hrel
  have hH := lift_H e f h hrel
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · have h1 := congrArg (lift k C (-t) e f h hrel) (H_mul_H k C (-t) i j)
    rwa [map_mul, map_mul, hH, hH] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (H_mul_E_sub k C (-t) i j)
    rwa [map_sub, map_mul, map_mul, map_zsmul, hH, hE] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (H_mul_F_sub k C (-t) i j)
    rwa [map_sub, map_mul, map_mul, map_neg, map_zsmul, hH, hF] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (E_mul_F_sub k C (-t) i)
    rwa [map_sub, map_mul, map_mul, hE, hF, map_cartan, hH, Pi.neg_apply, smul_neg,
      cartanSeries_neg] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (E_mul_F_of_ne k C (-t) hij)
    rwa [map_mul, map_mul, hE, hF] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (qSerre_E k C (-t) hij)
    rwa [map_qSerre, hE, hE, map_zero, Pi.neg_apply, q_neg_eq, inv_pow, qSerre_inv] at h1
  · have h1 := congrArg (lift k C (-t) e f h hrel) (qSerre_F k C (-t) hij)
    rwa [map_qSerre, hF, hF, map_zero, Pi.neg_apply, q_neg_eq, inv_pow, qSerre_inv] at h1

/-- Elements of a complete algebra that satisfy the defining relations of the quantum group
`UhComp.ofSeries` at the family `t` satisfy the relations at the family `-t`. -/
theorem preEval_eq_zero_neg (e f h : I → B)
    (hrel : ∀ r ∈ relators k C t, preEval k e f h r = 0) :
    ∀ r ∈ relators k C (-t), preEval k e f h r = 0 :=
  preEval_eq_zero_of_neg e f h (by rwa [neg_neg])

end Complete

variable (k C t)

/-- The homomorphism from the quantum group `UhComp.ofSeries` at the family `-t` to the one at the
family `t` that sends the generators `E_i`, `F_i`, `H_i` to the generators of the same name. -/
noncomputable def ofNeg : ofSeries k C (-t) →ₐ[k⟦X⟧] ofSeries k C t :=
  lift k C (-t) (E k C t) (F k C t) (H k C t)
    (preEval_eq_zero_neg _ _ _ (preEval_algHom_eq_zero (AlgHom.id k⟦X⟧ (ofSeries k C t))))

@[simp]
theorem ofNeg_E (i : I) : ofNeg k C t (E k C (-t) i) = E k C t i :=
  lift_E _ _ _ _ i

@[simp]
theorem ofNeg_F (i : I) : ofNeg k C t (F k C (-t) i) = F k C t i :=
  lift_F _ _ _ _ i

@[simp]
theorem ofNeg_H (i : I) : ofNeg k C t (H k C (-t) i) = H k C t i :=
  lift_H _ _ _ _ i

/-- The homomorphism from the algebra at `-t` to the algebra at `t` sends `K_i` to the inverse
of the `K_i` of the algebra at `t`. -/
theorem ofNeg_K (i : I) :
    ofNeg k C t (K k C (-t) i : ofSeries k C (-t)) =
      (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) := by
  rw [K_val, map_cartan, ofNeg_H, K_inv_eq_cartanEval, Pi.neg_apply, smul_neg, cartanArg, map_neg,
    mul_neg, cartanArg]

/-- The homomorphism from the algebra at `-t` to the algebra at `t` sends the inverse of `K_i`
to the `K_i` of the algebra at `t`. -/
theorem ofNeg_K_inv (i : I) :
    ofNeg k C t (((K k C (-t) i)⁻¹ : (ofSeries k C (-t))ˣ) : ofSeries k C (-t)) =
      (K k C t i : ofSeries k C t) := by
  have h1 : ofNeg k C t (((K k C (-t) i)⁻¹ : (ofSeries k C (-t))ˣ) : ofSeries k C (-t)) *
      ofNeg k C t (K k C (-t) i : ofSeries k C (-t)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [ofNeg_K] at h1
  rw [← mul_one (ofNeg k C t _), ← Units.inv_mul (K k C t i), ← mul_assoc, h1, one_mul]

variable {k C t}

/-- The elements `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `F_i ⊗ K_i + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the
tensor square of the quantum group `UhComp.ofSeries`, mapped to a complete algebra by an algebra
map, satisfy the defining relations of the quantum group `UhComp.ofSeries`: they are the images of
the elements `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the algebra at
the family `-t`. -/
theorem preEval_eq_zero_of_tensor_inv {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (Φ : ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t →ₐ[k⟦X⟧] B) (e f h : I → B)
    (he : ∀ i, e i = Φ (E k C t i ⊗ₜ[k⟦X⟧] 1 +
      (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t i))
    (hf : ∀ i, f i = Φ (F k C t i ⊗ₜ[k⟦X⟧] (K k C t i : ofSeries k C t) + 1 ⊗ₜ[k⟦X⟧] F k C t i))
    (hh : ∀ i, h i = Φ (H k C t i ⊗ₜ[k⟦X⟧] 1 + 1 ⊗ₜ[k⟦X⟧] H k C t i)) :
    ∀ r ∈ relators k C t, preEval k e f h r = 0 := by
  refine preEval_eq_zero_of_neg e f h (preEval_eq_zero_of_tensor
    (Φ.comp (Algebra.TensorProduct.map (ofNeg k C t) (ofNeg k C t))) e f h
    (fun i => ?_) (fun i => ?_) (fun i => ?_))
  · simp only [he, tensE, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
      ofNeg_E, ofNeg_K, map_one]
  · simp only [hf, tensF, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
      ofNeg_F, ofNeg_K_inv, map_one]
  · simp only [hh, tensH, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
      ofNeg_H, map_one]

end UhComp.ofSeries

end QuantumGroup
