/-
Relations in the h-adic quantum group with a parameter for each component: the elements `K_i`,
and the values of the coproduct and of the antipode on generators.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Lift
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# Relations in the quantum group `UhComp.ofSeries`

This file carries the computations behind the Hopf structure of `QuantumGroup.UhB k C t` over to
the algebra `QuantumGroup.UhComp.ofSeries k C t`, in which the node `i` has the parameter
`t_i = t (C.component i)` of its component:

* the relations of the elements `K_i = e^{d_i t_i h H_i}` with the generators, with
  `q_i = e^{d_i t_i h}`;
* the elements `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the tensor
  square, mapped to a complete algebra, satisfy the defining relations
  (`QuantumGroup.UhComp.ofSeries.preEval_eq_zero_of_tensor`), and so do the elements `-K_i⁻¹ E_i`,
  `-F_i K_i`, `-H_i` of the opposite algebra
  (`QuantumGroup.UhComp.ofSeries.preEval_eq_zero_of_antipode`).

That the parameter is constant on the components enters through the symmetry
`q_i^{a_ij} = q_j^{a_ji}` (`QuantumGroup.UhComp.ofSeries.q_pow_cartan_symm`): nodes `i`, `j` with
`a i j ≠ 0` lie in one component.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

namespace UhComp.ofSeries

open UhB (cartanEval cartanSeries cartanArg preEval q cartanEval_commute
  cartanEval_exp_mul_of_sub_eq_zsmul cartanEval_exp_neg_mul_of_sub_eq_zsmul q_pow_zpow_val
  q_pow_val q_pow_inv_val smul_cartanEval_cartanSeries cartanEval_add_cartanSeries cartanEval_op
  cartanEval_neg_cartanSeries serreExp_eq_succ)

section K

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)


/-- `K_i` is the value of the exponential series at `H_i`. -/
theorem K_eq_cartanEval (i : I) : (K k C t i : ofSeries k C t) =
    cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • t (C.component i))))
        := by
  rw [K_val, cartan_eq_cartanEval]

/-- `K_i⁻¹` is the value of the inverse exponential series at `H_i`. -/
theorem K_inv_eq_cartanEval (i : I) : (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) =
    cartanEval k (H k C t i) ((exp (Polynomial k)).subst (-cartanArg k (C.d i • t (C.component i))))
        := by
  rw [K_inv_val, cartan_eq_cartanEval]

/-- `K_i` commutes with `H_j`. -/
theorem K_commute_H (i j : I) : Commute (K k C t i : ofSeries k C t) (H k C t j) := by
  rw [K_eq_cartanEval]
  exact cartanEval_commute (H_mul_H k C t i j) _

/-- `K_i` commutes with `K_j`. -/
theorem K_commute_K (i j : I) : Commute (K k C t i : ofSeries k C t) (K k C t j) := by
  rw [K_eq_cartanEval k C t j]
  exact (cartanEval_commute (K_commute_H k C t i j).symm _).symm

/-- `K_i E_j = q_i^{a_ij} E_j K_i`. -/
theorem K_mul_E (i j : I) : (K k C t i : ofSeries k C t) * E k C t j =
    (((q k (t (C.component i)) ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * K k C t i)
        := by
  rw [K_eq_cartanEval, q_pow_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul _ (H_mul_E_sub k C t i j)

/-- `K_i F_j = q_i^{-a_ij} F_j K_i`. -/
theorem K_mul_F (i j : I) : (K k C t i : ofSeries k C t) * F k C t j =
    (((q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * K k C t
        i) := by
  rw [K_eq_cartanEval, q_pow_zpow_val]
  refine cartanEval_exp_mul_of_sub_eq_zsmul _ ?_
  rw [H_mul_F_sub, neg_smul]

/-- `K_i⁻¹ E_j = q_i^{-a_ij} E_j K_i⁻¹`. -/
theorem K_inv_mul_E (i j : I) : (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t j =
    (((q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (E k C t j * ((K k C t i)⁻¹ : (ofSeries k C t)ˣ)) := by
  rw [K_inv_eq_cartanEval, q_pow_zpow_val]
  exact cartanEval_exp_neg_mul_of_sub_eq_zsmul _ (H_mul_E_sub k C t i j)

/-- `K_i⁻¹ F_j = q_i^{a_ij} F_j K_i⁻¹`. -/
theorem K_inv_mul_F (i j : I) : (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * F k C t j =
    (((q k (t (C.component i)) ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t j * ((K k C t i)⁻¹ : (ofSeries k C t)ˣ)) := by
  rw [K_inv_eq_cartanEval, q_pow_zpow_val]
  have h : H k C t i * F k C t j - F k C t j * H k C t i = (-C.cartan i j) • F k C t j := by
    rw [H_mul_F_sub, neg_smul]
  have h2 := cartanEval_exp_neg_mul_of_sub_eq_zsmul (C.d i • t (C.component i)) h
  rwa [neg_neg] at h2

/-- The relation between `E_i` and `F_i` in its usual form: `(q_i - q_i⁻¹) (E_i F_i - F_i E_i) = K_i
- K_i⁻¹`. -/
theorem smul_E_mul_F_sub (i : I) :
    (((q k (t (C.component i)) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k (t (C.component i)) ^ C.d i)⁻¹ :
        (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C t i * F k C t i - F k C t i * E k C t i) =
      (K k C t i : ofSeries k C t) - (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) := by
  rw [E_mul_F_sub, cartan_eq_cartanEval, q_pow_val, q_pow_inv_val, K_eq_cartanEval,
    K_inv_eq_cartanEval]
  exact smul_cartanEval_cartanSeries _ _

end K

section TensorSquare

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The element `E_i ⊗ 1 + K_i ⊗ E_i` of the tensor square of the quantum group `UhComp.ofSeries`.
-/
noncomputable def tensE (i : I) : ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t :=
  E k C t i ⊗ₜ[k⟦X⟧] 1 + (K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t i

/-- The element `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of the tensor square of the quantum group `UhComp.ofSeries`.
-/
noncomputable def tensF (i : I) : ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t :=
  F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) + 1 ⊗ₜ[k⟦X⟧] F k C t i

/-- The element `H_i ⊗ 1 + 1 ⊗ H_i` of the tensor square of the quantum group `UhComp.ofSeries`. -/
noncomputable def tensH (i : I) : ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t :=
  H k C t i ⊗ₜ[k⟦X⟧] 1 + 1 ⊗ₜ[k⟦X⟧] H k C t i

theorem tensH_mul_tensH (i j : I) :
    tensH k C t i * tensH k C t j = tensH k C t j * tensH k C t i := by
  simp only [tensH, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    H_mul_H k C t i j]
  abel

theorem tensH_mul_tensE_sub (i j : I) :
    tensH k C t i * tensE k C t j - tensE k C t j * tensH k C t i =
      C.cartan i j • tensE k C t j := by
  have h1 : H k C t i * E k C t j = E k C t j * H k C t i + C.cartan i j • E k C t j := by
    rw [← H_mul_E_sub]; abel
  have h2 : H k C t i * (K k C t j : ofSeries k C t) = K k C t j * H k C t i :=
    (K_commute_H k C t j i).eq.symm
  simp only [tensH, tensE, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

theorem tensH_mul_tensF_sub (i j : I) :
    tensH k C t i * tensF k C t j - tensF k C t j * tensH k C t i =
      -(C.cartan i j • tensF k C t j) := by
  have h1 : H k C t i * F k C t j = F k C t j * H k C t i - C.cartan i j • F k C t j := by
    rw [sub_eq_add_neg, ← H_mul_F_sub]; abel
  have h2 : H k C t i * (((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) =
      ((K k C t j)⁻¹ : (ofSeries k C t)ˣ) * H k C t i :=
    ((K_commute_H k C t j i).units_inv_left).eq.symm
  simp only [tensH, tensF, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h1, h2, smul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-- The commutator of the images of `E_i` and `F_i` in the tensor square. -/
theorem tensE_mul_tensF_sub (i : I) :
    tensE k C t i * tensF k C t i - tensF k C t i * tensE k C t i =
      (E k C t i * F k C t i - F k C t i * E k C t i) ⊗ₜ[k⟦X⟧]
          (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) +
        (K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧] (E k C t i * F k C t i - F k C t i * E k C t i) := by
  have h3 : ((K k C t i : ofSeries k C t) * F k C t i) ⊗ₜ[k⟦X⟧]
        (E k C t i * (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) =
      (F k C t i * (K k C t i : ofSeries k C t)) ⊗ₜ[k⟦X⟧]
        ((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i) := by
    rw [K_mul_F, K_inv_mul_E, TensorProduct.smul_tmul]
  simp only [tensE, tensF, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h3, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- The powers `q_i^{a_ij}` are symmetric in `i` and `j`: both are `1` when `a i j = 0`, and
otherwise `i` and `j` lie in one component and `d_i a_ij = d_j a_ji`. -/
theorem q_pow_cartan_symm (i j : I) :
    (q k (t (C.component i)) ^ C.d i) ^ C.cartan i j = (q k (t (C.component j)) ^ C.d j) ^ C.cartan
        j i := by
  by_cases h : C.cartan i j = 0
  · have h' : C.cartan j i = 0 := by
      have hs := C.symm i j
      rw [h, mul_zero] at hs
      have hd : (C.d j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (C.d_pos j).ne'
      exact (mul_eq_zero.mp hs.symm).resolve_left hd
    rw [h, h', zpow_zero, zpow_zero]
  · rw [CartanDatum.component_eq_of_cartan_ne_zero h, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ←
      zpow_mul, C.symm i j]

theorem tensE_mul_tensF_of_ne {i j : I}
    (hij : i ≠ j) :
    tensE k C t i * tensF k C t j = tensF k C t j * tensE k C t i := by
  have h3 : ((K k C t i : ofSeries k C t) * F k C t j) ⊗ₜ[k⟦X⟧]
        (E k C t i * (((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) =
      (F k C t j * (K k C t i : ofSeries k C t)) ⊗ₜ[k⟦X⟧]
        ((((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i) := by
    rw [K_mul_F, K_inv_mul_E, TensorProduct.smul_tmul, zpow_neg, zpow_neg,
      q_pow_cartan_symm k C t i j]
  simp only [tensE, tensF, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, h3, E_mul_F_of_ne k C t hij]
  abel

/-- The images of the `E_i` in the tensor square satisfy the quantum Serre relations. -/
theorem qSerre_tensE {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (tensE k C t i) (tensE k C t j) =
        0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq_succ C hij
  have hS := qSerre_E k C t hij
  rw [hm] at hS ⊢
  have hxy : ((K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t i) * (E k C t i ⊗ₜ[k⟦X⟧] 1) =
      (((q k (t (C.component i)) ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t i ⊗ₜ[k⟦X⟧] 1) * ((K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      C.cartan_diag, TensorProduct.smul_tmul', mul_one, one_mul]
  have hxw : ((K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t i) * (E k C t j ⊗ₜ[k⟦X⟧] 1) =
      (((q k (t (C.component i)) ^ C.d i) ^ (-(m : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((E k C t j ⊗ₜ[k⟦X⟧] 1) * ((K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      hm', neg_neg, TensorProduct.smul_tmul', mul_one, one_mul]
  have hyz : (E k C t i ⊗ₜ[k⟦X⟧] 1) * ((K k C t j : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t j) =
      (((q k (t (C.component i)) ^ C.d i) ^ (m : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (((K k C t j : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t j) * (E k C t i ⊗ₜ[k⟦X⟧] 1)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      ← q_pow_cartan_symm k C t i j, TensorProduct.smul_tmul', smul_smul, ← Units.val_mul,
      ← zpow_add, hm', neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_one, one_mul]
  unfold tensE
  rw [add_comm (E k C t i ⊗ₜ[k⟦X⟧] 1), add_comm (E k C t j ⊗ₜ[k⟦X⟧] 1),
    qSerre_add_add (q k (t (C.component i)) ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k⟦X⟧ (q k (t (C.component i)) ^ C.d i) (m + 1) ((K k C t i : ofSeries k C t)
      ⊗ₜ[k⟦X⟧] E k C t i)
      ((K k C t j : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t j) = 0 := by
    have e1 : ∀ l : I, (K k C t l : ofSeries k C t) ⊗ₜ[k⟦X⟧] E k C t l =
        (Algebra.TensorProduct.includeRight :
            ofSeries k C t →ₐ[k⟦X⟧] ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t) (E k C t l) *
          ((K k C t l : ofSeries k C t) ⊗ₜ[k⟦X⟧] (1 : ofSeries k C t)) := fun l => by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1 i, e1 j]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, (K_commute_K k C t i j).eq]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k⟦X⟧ (q k (t (C.component i)) ^ C.d i) (m + 1)
      (E k C t i ⊗ₜ[k⟦X⟧] (1 : ofSeries k
      C t))
      (E k C t j ⊗ₜ[k⟦X⟧] (1 : ofSeries k C t)) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeLeft :
      ofSeries k C t →ₐ[k⟦X⟧] ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t)
        (q k (t (C.component i)) ^ C.d i) (m
          + 1) (E k C t i)
      (E k C t j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

/-- The images of the `F_i` in the tensor square satisfy the quantum Serre relations. -/
theorem qSerre_tensF {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (tensF k C t i) (tensF k C t j) =
        0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq_succ C hij
  have hS := qSerre_F k C t hij
  rw [hm] at hS ⊢
  have hxy : (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) *
        ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t i) =
      (((q k (t (C.component i)) ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t i) *
          (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_inv_mul_F,
      C.cartan_diag, TensorProduct.tmul_smul, mul_one, one_mul]
  have hxw : (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) *
        ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t j) =
      (((q k (t (C.component i)) ^ C.d i) ^ (-(m : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t j) *
          (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_inv_mul_F,
      hm', neg_neg, TensorProduct.tmul_smul, mul_one, one_mul]
  have hyz : ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t i) *
        (F k C t j ⊗ₜ[k⟦X⟧] (((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) =
      (((q k (t (C.component i)) ^ C.d i) ^ (m : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        ((F k C t j ⊗ₜ[k⟦X⟧] (((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) *
          ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_inv_mul_F,
      ← q_pow_cartan_symm k C t i j, TensorProduct.tmul_smul, smul_smul, ← Units.val_mul,
      ← zpow_add, hm', neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_one, one_mul]
  unfold tensF
  rw [qSerre_add_add (q k (t (C.component i)) ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k⟦X⟧ (q k (t (C.component i)) ^ C.d i) (m + 1)
      (F k C t i ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))
      (F k C t j ⊗ₜ[k⟦X⟧] (((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) = 0 := by
    have e1 : ∀ l : I, F k C t l ⊗ₜ[k⟦X⟧] (((K k C t l)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) =
        (Algebra.TensorProduct.includeLeft :
            ofSeries k C t →ₐ[k⟦X⟧] ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t) (F k C t l) *
          ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] (((K k C t l)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) :=
        fun l => by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1 i, e1 j]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ((K_commute_K k C t i j).units_inv_left.units_inv_right).eq]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k⟦X⟧ (q k (t (C.component i)) ^ C.d i) (m + 1)
      ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C
      t i)
      ((1 : ofSeries k C t) ⊗ₜ[k⟦X⟧] F k C t j) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeRight :
      ofSeries k C t →ₐ[k⟦X⟧] ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t)
        (q k (t (C.component i)) ^ C.d i) (m
          + 1) (F k C t i)
      (F k C t j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

variable {k C t}

/-- The elements `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `H_i ⊗ 1 + 1 ⊗ H_i` of the tensor
square of the quantum group `UhComp.ofSeries`, mapped to a complete algebra by an algebra map,
satisfy the defining relations of the quantum group `UhComp.ofSeries`: every relator vanishes on
them. -/
theorem preEval_eq_zero_of_tensor {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span
    {(X : k⟦X⟧)}) B]
    (Φ : ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t →ₐ[k⟦X⟧] B) (e f h : I → B)
    (he : ∀ i, e i = Φ (tensE k C t i)) (hf : ∀ i, f i = Φ (tensF k C t i))
    (hh : ∀ i, h i = Φ (tensH k C t i)) : ∀ r ∈ relators k C t, preEval k e f h r = 0 := by
  refine preEval_eq_zero_of_relations e f h ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [hh, hh, ← map_mul, ← map_mul, tensH_mul_tensH]
  · intro i j
    rw [hh, he, ← map_mul, ← map_mul, ← map_sub, tensH_mul_tensE_sub, map_zsmul]
  · intro i j
    rw [hh, hf, ← map_mul, ← map_mul, ← map_sub, tensH_mul_tensF_sub, map_neg, map_zsmul]
  · intro i
    have hc : Commute (Φ (H k C t i ⊗ₜ[k⟦X⟧] 1)) (Φ (1 ⊗ₜ[k⟦X⟧] H k C t i)) := by
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have m1 := fun P => map_cartan (Φ.comp (Algebra.TensorProduct.includeLeft :
      ofSeries k C t →ₐ[k⟦X⟧] ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t)) i P
    have m2 := fun P => map_cartan (Φ.comp (Algebra.TensorProduct.includeRight :
      ofSeries k C t →ₐ[k⟦X⟧] ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t)) i P
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] at m1 m2
    have hH : h i = Φ (H k C t i ⊗ₜ[k⟦X⟧] 1) + Φ (1 ⊗ₜ[k⟦X⟧] H k C t i) := by
      rw [hh, tensH, map_add]
    have L : e i * f i - f i * e i =
        Φ ((E k C t i * F k C t i - F k C t i * E k C t i) ⊗ₜ[k⟦X⟧]
            (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) +
          Φ ((K k C t i : ofSeries k C t) ⊗ₜ[k⟦X⟧]
            (E k C t i * F k C t i - F k C t i * E k C t i)) := by
      rw [he, hf, ← map_mul, ← map_mul, ← map_sub, tensE_mul_tensF_sub, map_add]
    rw [L, hH, cartanEval_add_cartanSeries _ hc, ← m1, ← m1, ← m2, ← m2, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_one, one_mul, ← K_val, ← K_inv_val, ← E_mul_F_sub]
  · intro i j hij
    rw [he, hf, ← map_mul, ← map_mul, tensE_mul_tensF_of_ne k C t hij]
  · intro i j hij
    rw [he, he, ← map_qSerre, qSerre_tensE k C t hij, map_zero]
  · intro i j hij
    rw [hf, hf, ← map_qSerre, qSerre_tensF k C t hij, map_zero]

section Antipode

open MulOpposite

/-- `K_i⁻¹ E_i F_i K_i = E_i F_i`. -/
theorem K_inv_mul_E_mul_F_mul_K (i : I) :
    (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i *
        (F k C t i * (K k C t i : ofSeries k C t)) =
      E k C t i * F k C t i := by
  rw [K_inv_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc _ (F k C t i), K_inv_mul_F,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, Units.inv_mul, mul_one,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- For units `c i` of `k⟦X⟧`, the elements `-c_i K_i⁻¹ E_i`, `-c_i⁻¹ F_i K_i`, `-H_i` satisfy the
defining relations of the quantum group `UhComp.ofSeries` in the opposite algebra.  For `c = 1`
these are the values of the antipode on the generators. -/
theorem preEval_eq_zero_of_antipode (c : I → (k⟦X⟧)ˣ) (e f h : I → (ofSeries k C t)ᵐᵒᵖ)
    (he : ∀ i, e i = op (-((c i : k⟦X⟧) •
      ((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i))))
    (hf : ∀ i, f i = op (-((((c i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t i * (K k C t i : ofSeries k C t)))))
    (hh : ∀ i, h i = op (-H k C t i)) :
    ∀ r ∈ relators k C t, preEval k e f h r = 0 := by
  obtain rfl : e = fun i => op (-((c i : k⟦X⟧) •
      ((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i))) := funext he
  obtain rfl : f = fun i => op (-((((c i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t i * (K k C t i : ofSeries k C t)))) := funext hf
  obtain rfl : h = fun i => op (-H k C t i) := funext hh
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · rw [← op_mul, ← op_mul, neg_mul_neg, neg_mul_neg, H_mul_H]
  · have h1 : H k C t i * E k C t j = E k C t j * H k C t i + C.cartan i j • E k C t j := by
      rw [← H_mul_E_sub]; abel
    have h2 : H k C t i * (((K k C t j)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) =
        ((K k C t j)⁻¹ : (ofSeries k C t)ˣ) * H k C t i :=
      ((K_commute_H k C t j i).units_inv_left).eq.symm
    rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, neg_mul_neg, neg_mul_neg, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, smul_neg, smul_comm (C.cartan i j), ← smul_neg]
    congr 2
    rw [← mul_assoc (H k C t i), h2, mul_assoc, mul_assoc, h1, mul_add, mul_smul_comm]
    abel
  · have h1 : H k C t i * F k C t j = F k C t j * H k C t i - C.cartan i j • F k C t j := by
      rw [sub_eq_add_neg, ← H_mul_F_sub]; abel
    have h2 : (K k C t j : ofSeries k C t) * H k C t i = H k C t i * K k C t j :=
      (K_commute_H k C t j i).eq
    rw [← op_mul, ← op_mul, ← op_sub, ← op_smul, ← op_neg, neg_mul_neg, neg_mul_neg,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_neg, neg_neg, smul_comm (C.cartan i j)]
    congr 2
    rw [← mul_assoc (H k C t i), h1, sub_mul, mul_assoc, mul_assoc, h2, smul_mul_assoc]
    abel
  · rw [cartanEval_op, cartanEval_neg_cartanSeries, ← cartan_eq_cartanEval, ← E_mul_F_sub,
      ← op_mul, ← op_mul, ← op_sub, neg_mul_neg, neg_mul_neg, smul_mul_smul_comm,
      smul_mul_smul_comm, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel,
      Units.val_one, one_smul, one_smul]
    congr 1
    rw [K_inv_mul_E_mul_F_mul_K, mul_assoc, ← mul_assoc _ _ (E k C t i), Units.mul_inv, one_mul]
    abel
  · rw [← op_mul, ← op_mul, neg_mul_neg, neg_mul_neg, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((c i : (k⟦X⟧)ˣ) : k⟦X⟧)]
    congr 2
    have h1 : (K k C t j : ofSeries k C t) *
        ((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k
        C t i) =
        (((q k (t (C.component j)) ^ C.d j) ^ C.cartan j i : (k⟦X⟧)ˣ) : k⟦X⟧) •
          ((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) *
            (E k C t i * (K k C t j : ofSeries k C
              t))) := by
      rw [← mul_assoc, (K_commute_K k C t j i).units_inv_right.eq, mul_assoc, K_mul_E,
        mul_smul_comm]
    have h2 : (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i *
          (F k C t j * (K k C t j : ofSeries k C t)) =
        (((q k (t (C.component i)) ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (F k C t j * ((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) *
            (E k C t i * (K k C t j : ofSeries k C t)))) := by
      rw [mul_assoc, ← mul_assoc (E k C t i), E_mul_F_of_ne k C t hij, mul_assoc, ← mul_assoc,
        K_inv_mul_F, smul_mul_assoc, mul_assoc]
    rw [mul_assoc, h1, h2, mul_smul_comm, q_pow_cartan_symm k C t j i]
  · have e1 : ∀ l : I, op (-((c l : k⟦X⟧) •
          ((((K k C t l)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t l))) =
        op (E k C t l * ((-((c l : k⟦X⟧) *
          (((q k (t (C.component l)) ^ C.d l) ^ (-C.cartan l l) : (k⟦X⟧)ˣ) : k⟦X⟧))) •
            (((K k C t l)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))) := fun l => by
      rw [K_inv_mul_E, mul_smul_comm, neg_smul, smul_smul]
    simp only [e1]
    refine qSerre_op_eq_zero _ _ (qSerre_mul_right_eq_zero
      (a := (((q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i i) : (k⟦X⟧)ˣ) : k⟦X⟧))
      (b := (((q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧)) _ _ ?_ ?_ ?_
          ?_
      (qSerre_E k C t hij))
    · rw [smul_mul_assoc, K_inv_mul_E, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_inv_mul_E, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_inv_mul_E, mul_smul_comm, smul_comm, zpow_neg,
        q_pow_cartan_symm k C t j i, ← zpow_neg]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm,
        ((K_commute_K k C t i j).units_inv_left.units_inv_right).eq, mul_comm]
  · have e1 : ∀ l : I, op (-((((c l)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (F k C t l * (K k C t l : ofSeries k C t)))) =
        op (F k C t l * ((-(((c l)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • (K k C t l : ofSeries k C t))) :=
        fun l => by
      rw [mul_smul_comm, neg_smul]
    simp only [e1]
    refine qSerre_op_eq_zero _ _ (qSerre_mul_right_eq_zero
      (a := (((q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i i) : (k⟦X⟧)ˣ) : k⟦X⟧))
      (b := (((q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧)) _ _ ?_ ?_ ?_
          ?_
      (qSerre_F k C t hij))
    · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm, zpow_neg,
        q_pow_cartan_symm k C t j i, ← zpow_neg]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, (K_commute_K k C t i j).eq, mul_comm]

end Antipode

end TensorSquare

end UhComp.ofSeries

end QuantumGroup
