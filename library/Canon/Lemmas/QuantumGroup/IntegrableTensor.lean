/-
The generators of a quantum group on tensor products of integrable highest weight modules.
-/
import Canon.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Canon.Lemmas.QuantumGroup.Shapovalov
import Canon.Lemmas.PiTensorProduct.Snoc

/-!
# `E_i` and `F_i` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

Properties of the operators `QuantumGroup.IntegrableModule.Carrier.piTensorE` and
`Carrier.piTensorF`
and of the integral form `Carrier.piTensorIntegralForm` of a tensor product of integrable highest
weight modules.

## Main results

* `piTensorE_eq_sum_lsmul`, `piTensorF_eq_sum_lsmul`: the operators as sums of tensor products of
  the actions of the generators of the quantum group on the factors.
* `piTensorE_eq_sum_ite`, `piTensorF_eq_sum_ite`: the operators as sums of tensor products of the
  operators `opE`, `opF`, `opK`, `opKInv` of the factors.
* `piTensorE_tprod`, `piTensorF_tprod`: the values on pure tensors.
* `piTensorE_snocTensor`, `piTensorF_snocTensor`: the coproduct, `E_i (x ⊗ y) = E_i x ⊗ y +
  K_i x ⊗ E_i y` and `F_i (x ⊗ y) = F_i x ⊗ K_i⁻¹ y + x ⊗ F_i y` for `x` in the tensor product
  of the first factors and `y` in the last factor.
* `subsingletonEquiv_piTensorE`, `subsingletonEquiv_piTensorF`: one factor.
* `piTensorE_mul_piTensorF_of_ne`, `piTensorE_mul_piTensorF_sub`: the commutator of `E_i` and
  `F_j` is `δ_ij (K_i ⊗ ⋯ ⊗ K_i - K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) / (q_i - q_i⁻¹)`.
* `map_opK_mul_piTensorE`, `map_opK_mul_piTensorF`: the relations of `K_i ⊗ ⋯ ⊗ K_i` with `E_j`
  and `F_j`.
* `piTensorE_mem_piTensorIntegralForm`, `piTensorF_mem_piTensorIntegralForm`,
  `range_integralPiTensorMap`,
  `smul_tprod_vector_mem_piTensorIntegralForm_iff`, `span_piTensorIntegralForm`: the integral
  form.
-/

namespace QuantumGroup

namespace IntegrableModule.Carrier

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator `v ↦ Δ^(ℓ)(E_i) v` on the tensor product of the spaces of the integrable highest
weight modules with `⟨h_i, λ_m⟩ = lam m i`, for the iterated coproduct
`Δ^(ℓ)(E_i) = QuantumGroup.Uq.iteratedComulE` in the `ℓ`-fold tensor power of the quantum group of
the root lattice datum, which acts factor by factor.  For the numbers `⟨h_i, λ_m⟩` of dominant
weights `λ_m` of a weight lattice it is `QuantumGroup.IntegrableModule.piTensorE`
(`QuantumGroup.IntegrableModule.piTensorE_eq`). -/
noncomputable def piTensorE (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, Carrier C (lam m)) :=
  PiTensorProduct.piTensorHomMap₂
    (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (Carrier C (lam m))).toLinearMap)
    (Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) l i)

/-- The operator `v ↦ Δ^(ℓ)(F_i) v` on the tensor product of the spaces of the integrable highest
weight modules with `⟨h_i, λ_m⟩ = lam m i`, for the iterated coproduct
`Δ^(ℓ)(F_i) = QuantumGroup.Uq.iteratedComulF` in the `ℓ`-fold tensor power of the quantum group of
the root lattice datum, which acts factor by factor.  For the numbers `⟨h_i, λ_m⟩` of dominant
weights `λ_m` of a weight lattice it is `QuantumGroup.IntegrableModule.piTensorF`
(`QuantumGroup.IntegrableModule.piTensorF_eq`). -/
noncomputable def piTensorF (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, Carrier C (lam m)) :=
  PiTensorProduct.piTensorHomMap₂
    (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (Carrier C (lam m))).toLinearMap)
    (Uq.iteratedComulF (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) l i)

/-- The submodule over `ℤ[q, q⁻¹]` of the tensor product of the spaces of the integrable highest
weight modules with `⟨h_i, λ_m⟩ = lam m i` spanned by the pure tensors `x₁ ⊗ ⋯ ⊗ x_ℓ` of vectors
`x_m` in Lusztig's integral form of the factor `m`.  For the numbers `⟨h_i, λ_m⟩` of dominant
weights `λ_m` of a weight lattice it is `QuantumGroup.IntegrableModule.piTensorIntegralForm`
(`QuantumGroup.IntegrableModule.piTensorIntegralForm_eq`). -/
noncomputable def piTensorIntegralForm :
    Submodule (laurentSubalgebra ℤ ℚ) (⨂[RatFunc ℚ] m, Carrier C (lam m)) :=
  Submodule.span (laurentSubalgebra ℤ ℚ)
    {x | ∃ y : ∀ m, Carrier C (lam m),
      (∀ m, y m ∈ RootForm.integralForm C (lam m)) ∧ x = PiTensorProduct.tprod (RatFunc ℚ) y}

end IntegrableModule.Carrier

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

section Tensor

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator `E_i` of the tensor product as a sum of tensor products of the actions of the
elements `K_i`, `E_i` and `1` of the quantum group on the factors. -/
theorem piTensorE_eq_sum_lsmul (i : I) :
    Carrier.piTensorE C lam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m'))
        (if m' < m then
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
        else if m' = m then
          Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i
        else 1) := by
  unfold Carrier.piTensorE Uq.iteratedComulE
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => piTensorHomMap₂_lsmul_tprod lam _

/-- The operator `F_i` of the tensor product as a sum of tensor products of the actions of the
elements `1`, `F_i` and `K_i⁻¹` of the quantum group on the factors. -/
theorem piTensorF_eq_sum_lsmul (i : I) :
    Carrier.piTensorF C lam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m'))
        (if m' < m then 1
        else if m' = m then
          Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i
        else
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) := by
  unfold Carrier.piTensorF Uq.iteratedComulF
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => piTensorHomMap₂_lsmul_tprod lam _

/-- The operator `E_i` of the tensor product in terms of the operators `opE` and `opK` of the
factors: the sum over the factors `m` of `K_i ⊗ ⋯ ⊗ K_i ⊗ E_i ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem piTensorE_eq_sum_ite (i : I) :
    Carrier.piTensorE C lam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
      if m' < m then opK C (lam m') i else if m' = m then opE C (lam m') i else 1 := by
  rw [piTensorE_eq_sum_lsmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext m'
  split_ifs
  · exact lsmul_K_root C _ i
  · exact lsmul_E C _ i
  · exact map_one _

/-- The operator `F_i` of the tensor product in terms of the operators `opF` and `opKInv` of the
factors: the sum over the factors `m` of `1 ⊗ ⋯ ⊗ 1 ⊗ F_i ⊗ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem piTensorF_eq_sum_ite (i : I) :
    Carrier.piTensorF C lam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
      if m' < m then 1 else if m' = m then opF C (lam m') i else opKInv C (lam m') i := by
  rw [piTensorF_eq_sum_lsmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext m'
  split_ifs
  · exact map_one _
  · exact lsmul_F C _ i
  · exact lsmul_K_neg_root C _ i

/-- The value of `E_i` on a pure tensor. -/
theorem piTensorE_tprod (i : I) (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      ∑ m : Fin l, PiTensorProduct.tprod (RatFunc ℚ) fun m' =>
        if m' < m then opK C (lam m') i (x m')
        else if m' = m then opE C (lam m') i (x m') else x m' := by
  rw [piTensorE_eq_sum_ite, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext m'
  split_ifs <;> rfl

/-- The value of `F_i` on a pure tensor. -/
theorem piTensorF_tprod (i : I) (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      ∑ m : Fin l, PiTensorProduct.tprod (RatFunc ℚ) fun m' =>
        if m' < m then x m'
        else if m' = m then opF C (lam m') i (x m') else opKInv C (lam m') i (x m') := by
  rw [piTensorF_eq_sum_ite, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext m'
  split_ifs <;> rfl

/-- Without factors, `E_i` is zero. -/
theorem piTensorE_zero (lam : Fin 0 → I → ℕ) (i : I) : Carrier.piTensorE C lam i = 0 := by
  rw [piTensorE_eq_sum_ite]
  exact Finset.sum_empty

/-- Without factors, `F_i` is zero. -/
theorem piTensorF_zero (lam : Fin 0 → I → ℕ) (i : I) : Carrier.piTensorF C lam i = 0 := by
  rw [piTensorF_eq_sum_ite]
  exact Finset.sum_empty

end Tensor

section Snoc

variable {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- The coproduct of `F_i`: on `(V(λ₁) ⊗ ⋯ ⊗ V(λ_l)) ⊗ V(λ_{l+1})` the operator `F_i` is
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem piTensorF_snocTensor (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    Carrier.piTensorF C lam i (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam
        m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (Carrier.piTensorF C (fun m => lam m.castSucc) i x) (opKInv C (lam (Fin.last l)) i y) +
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (opF C (lam (Fin.last l)) i y) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, LinearMap.smul_apply]
    rw [← smul_add]
    congr 1
    rw [PiTensorProduct.snocTensor_tprod, PiTensorProduct.snocTensor_tprod, piTensorF_tprod,
      piTensorF_tprod, Fin.sum_univ_castSucc, map_sum, LinearMap.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [PiTensorProduct.snocTensor_tprod]
      congr 1
      funext m'
      cases m' using Fin.lastCases with
      | last =>
        have h1 : ¬ Fin.last l < m.castSucc := not_lt.mpr (Fin.le_last _)
        have h2 : Fin.last l ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
        simp only [h1, h2, if_false, Fin.snoc_last]
      | cast k =>
        simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, Fin.snoc_castSucc]
    · congr 1
      funext m'
      cases m' using Fin.lastCases with
      | last => simp only [lt_irrefl, if_false, if_true, Fin.snoc_last]
      | cast k => simp only [Fin.castSucc_lt_last, if_true, Fin.snoc_castSucc]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    abel

/-- The coproduct of `E_i`: on `(V(λ₁) ⊗ ⋯ ⊗ V(λ_l)) ⊗ V(λ_{l+1})` the operator `E_i` is
`E_i ⊗ 1 + K_i ⊗ E_i`, where `K_i` acts on the first factor as `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem piTensorE_snocTensor (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    Carrier.piTensorE C lam i (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam
        m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (Carrier.piTensorE C (fun m => lam m.castSucc) i x) y +
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (PiTensorProduct.map (fun m : Fin l => opK C (lam m.castSucc) i) x)
          (opE C (lam (Fin.last l)) i y) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, LinearMap.smul_apply]
    rw [← smul_add]
    congr 1
    rw [PiTensorProduct.snocTensor_tprod, PiTensorProduct.map_tprod,
      PiTensorProduct.snocTensor_tprod, piTensorE_tprod,
      piTensorE_tprod, Fin.sum_univ_castSucc, map_sum, LinearMap.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [PiTensorProduct.snocTensor_tprod]
      congr 1
      funext m'
      cases m' using Fin.lastCases with
      | last =>
        have h1 : ¬ Fin.last l < m.castSucc := not_lt.mpr (Fin.le_last _)
        have h2 : Fin.last l ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
        simp only [h1, h2, if_false, Fin.snoc_last]
      | cast k =>
        simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, Fin.snoc_castSucc]
    · congr 1
      funext m'
      cases m' using Fin.lastCases with
      | last => simp only [lt_irrefl, if_false, if_true, Fin.snoc_last]
      | cast k => simp only [Fin.castSucc_lt_last, if_true, Fin.snoc_castSucc]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    abel

end Snoc

section One

variable (lam : Fin 1 → I → ℕ)

/-- For a single factor, `E_i` on the tensor product is `E_i` on `V(λ)`. -/
theorem subsingletonEquiv_piTensorE (i : I)
    (t : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (Carrier.piTensorE C lam i t) =
      opE C (lam 0) i (PiTensorProduct.subsingletonEquiv (0 : Fin 1) t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    rw [piTensorE_tprod, Fin.sum_univ_one, PiTensorProduct.subsingletonEquiv_apply_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod]
    simp only [lt_irrefl, if_false, if_true]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a single factor, `F_i` on the tensor product is `F_i` on `V(λ)`. -/
theorem subsingletonEquiv_piTensorF (i : I)
    (t : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (Carrier.piTensorF C lam i t) =
      opF C (lam 0) i (PiTensorProduct.subsingletonEquiv (0 : Fin 1) t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    rw [piTensorF_tprod, Fin.sum_univ_one, PiTensorProduct.subsingletonEquiv_apply_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod]
    simp only [lt_irrefl, if_false, if_true]
  | add x y hx hy => simp only [map_add, hx, hy]

end One

section Commutator

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The family of operators whose tensor product is the `m`-th summand of `E_i`. -/
noncomputable def piTensorESummand (i : I) (m : Fin l) :
    ∀ k : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam k)) :=
  fun k => if k < m then opK C (lam k) i else if k = m then opE C (lam k) i else 1

/-- The family of operators whose tensor product is the `m`-th summand of `F_i`. -/
noncomputable def piTensorFSummand (i : I) (m : Fin l) :
    ∀ k : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam k)) :=
  fun k => if k < m then 1 else if k = m then opF C (lam k) i else opKInv C (lam k) i

/-- `E_i` is the sum of the tensor products of the families `piTensorESummand`. -/
theorem piTensorE_eq_sum (i : I) :
    Carrier.piTensorE C lam i = ∑ m, PiTensorProduct.map (piTensorESummand C lam i m) :=
  piTensorE_eq_sum_ite C lam i

/-- `F_i` is the sum of the tensor products of the families `piTensorFSummand`. -/
theorem piTensorF_eq_sum (i : I) :
    Carrier.piTensorF C lam i = ∑ m, PiTensorProduct.map (piTensorFSummand C lam i m) :=
  piTensorF_eq_sum_ite C lam i

/-- Summands of `E_i` and `F_j` at different factors commute. -/
theorem map_piTensorESummand_mul_piTensorFSummand_of_ne (i j : I) {m m' : Fin l} (h : m ≠ m') :
    PiTensorProduct.map (fun k => piTensorESummand C lam i m k * piTensorFSummand C lam j m' k) =
      PiTensorProduct.map
        (fun k => piTensorFSummand C lam j m' k * piTensorESummand C lam i m k) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · congr 1
    funext k
    unfold piTensorESummand piTensorFSummand
    by_cases hk : k ≤ m
    · have h1 : k < m' := lt_of_le_of_lt hk hlt
      rw [if_pos h1, mul_one, one_mul]
    · have h1 : ¬ k < m := fun h' => hk h'.le
      have h2 : k ≠ m := fun h' => hk h'.le
      rw [if_neg h1, if_neg h2, mul_one, one_mul]
  · set a : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) with ha
    set b : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ C.pairing i j with hb
    have hab : a * b = 1 := by
      rw [ha, hb, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero]
    have hji : C.pairing j i = C.pairing i j := C.symm j i
    have key : (fun k => piTensorESummand C lam i m k * piTensorFSummand C lam j m' k) =
        fun k => ((if k = m' then a else 1) * (if k = m then b else 1)) •
          (piTensorFSummand C lam j m' k * piTensorESummand C lam i m k) := by
      funext k
      unfold piTensorESummand piTensorFSummand
      rcases lt_trichotomy k m' with h1 | h1 | h1
      · have h2 : k < m := h1.trans hgt
        rw [if_pos h1, if_pos h2, if_neg h1.ne, if_neg h2.ne, mul_one, mul_one, one_smul, one_mul]
      · subst h1
        rw [if_pos hgt, if_neg (lt_irrefl k), if_pos rfl, if_pos rfl, if_neg hgt.ne, mul_one]
        ext x
        rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
          opK_opF_general]
      · have h3 : ¬ k < m' := not_lt.mpr h1.le
        rw [if_neg h3, if_neg h1.ne', if_neg h1.ne', one_mul]
        rcases lt_trichotomy k m with h2 | h2 | h2
        · rw [if_pos h2, if_neg h2.ne, one_smul]
          ext x
          rw [Module.End.mul_apply, Module.End.mul_apply, opK_opKInv_comm]
        · subst h2
          rw [if_neg (lt_irrefl k), if_pos rfl, if_pos rfl]
          ext x
          rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
            opKInv_opE_pair, hji, smul_smul, hb, ← zpow_add₀ RatFunc.X_ne_zero,
            add_neg_cancel, zpow_zero, one_smul]
        · have h4 : ¬ k < m := not_lt.mpr h2.le
          rw [if_neg h4, if_neg h2.ne', if_neg h2.ne', one_smul, mul_one, one_mul]
    rw [key, PiTensorProduct.map_smul_family, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), hab, one_smul]

/-- The commutator of the summands of `E_i` and `F_j` at the same factor `m`: the tensor product
of `K_i` on the left of `m`, the commutator of `E_i` and `F_j` at `m`, and `K_j⁻¹` on the right
of `m`. -/
theorem map_piTensorESummand_mul_piTensorFSummand_sub (i j : I) (m : Fin l) :
    PiTensorProduct.map (fun k => piTensorESummand C lam i m k * piTensorFSummand C lam j m k) -
        PiTensorProduct.map (fun k => piTensorFSummand C lam j m k * piTensorESummand C lam i m k) =
      PiTensorProduct.map (Function.update
        (fun k => if k < m then opK C (lam k) i else opKInv C (lam k) j) m
        (opE C (lam m) i * opF C (lam m) j - opF C (lam m) j * opE C (lam m) i)) := by
  have h1 : (fun k => piTensorESummand C lam i m k * piTensorFSummand C lam j m k) =
      Function.update (fun k => if k < m then opK C (lam k) i else opKInv C (lam k) j) m
        (opE C (lam m) i * opF C (lam m) j) := by
    funext k
    unfold piTensorESummand piTensorFSummand
    by_cases hk : k = m
    · subst hk
      rw [Function.update_self, if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]
    · rw [Function.update_of_ne hk]
      by_cases h2 : k < m
      · rw [if_pos h2, if_pos h2, if_pos h2, mul_one]
      · rw [if_neg h2, if_neg hk, if_neg h2, if_neg hk, if_neg h2, one_mul]
  have h2 : (fun k => piTensorFSummand C lam j m k * piTensorESummand C lam i m k) =
      Function.update (fun k => if k < m then opK C (lam k) i else opKInv C (lam k) j) m
        (opF C (lam m) j * opE C (lam m) i) := by
    funext k
    unfold piTensorESummand piTensorFSummand
    by_cases hk : k = m
    · subst hk
      rw [Function.update_self, if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]
    · rw [Function.update_of_ne hk]
      by_cases h2 : k < m
      · rw [if_pos h2, if_pos h2, if_pos h2, one_mul]
      · rw [if_neg h2, if_neg hk, if_neg h2, if_neg hk, if_neg h2, mul_one]
  rw [h1, h2, PiTensorProduct.map_update_sub]

/-- Summands of `E_i` and `F_j` commute when `j ≠ i`. -/
theorem map_piTensorESummand_mul_piTensorFSummand_comm {i j : I} (h : j ≠ i) (m m' : Fin l) :
    PiTensorProduct.map (fun k => piTensorESummand C lam i m k * piTensorFSummand C lam j m' k) =
      PiTensorProduct.map
        (fun k => piTensorFSummand C lam j m' k * piTensorESummand C lam i m k) := by
  by_cases hm : m = m'
  · subst hm
    have h0 : opE C (lam m) i * opF C (lam m) j - opF C (lam m) j * opE C (lam m) i = 0 := by
      rw [sub_eq_zero]
      ext x
      exact opE_opF_of_ne C (lam m) h x
    have h1 := map_piTensorESummand_mul_piTensorFSummand_sub C lam i j m
    rw [h0] at h1
    rw [← sub_eq_zero, h1, PiTensorProduct.map_update_zero]
  · exact map_piTensorESummand_mul_piTensorFSummand_of_ne C lam i j hm

/-- On the tensor product, `E_i` and `F_j` commute for `j ≠ i`. -/
theorem piTensorE_mul_piTensorF_of_ne {i j : I} (h : j ≠ i) :
    Carrier.piTensorE C lam i * Carrier.piTensorF C lam j = Carrier.piTensorF C lam j *
        Carrier.piTensorE C lam i := by
  rw [piTensorE_eq_sum, piTensorF_eq_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  exact map_piTensorESummand_mul_piTensorFSummand_comm C lam h m m'

/-- The family `K_i, …, K_i, K_i⁻¹, …, K_i⁻¹` of operators, with `K_i` on the first `r`
factors. -/
noncomputable def piTensorKStep (i : I) (r : ℕ) :
    ∀ k : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam k)) :=
  fun k => if (k : ℕ) < r then opK C (lam k) i else opKInv C (lam k) i

/-- On the tensor product, the commutator of `E_i` and `F_i` is
`(K_i ⊗ ⋯ ⊗ K_i - K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem piTensorE_mul_piTensorF_sub (i : I) :
    Carrier.piTensorE C lam i * Carrier.piTensorF C lam i - Carrier.piTensorF C lam i *
        Carrier.piTensorE C lam i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (PiTensorProduct.map (fun k => opK C (lam k) i) -
          PiTensorProduct.map (fun k => opKInv C (lam k) i)) := by
  set c : RatFunc ℚ := ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹
    with hc
  have hdiag : ∀ m : Fin l,
      PiTensorProduct.map (fun k => piTensorESummand C lam i m k * piTensorFSummand C lam i m k) -
        PiTensorProduct.map (fun k => piTensorFSummand C lam i m k * piTensorESummand C lam i m k) =
      c • (PiTensorProduct.map (piTensorKStep C lam i ((m : ℕ) + 1)) -
        PiTensorProduct.map (piTensorKStep C lam i (m : ℕ))) := by
    intro m
    have h0 : opE C (lam m) i * opF C (lam m) i - opF C (lam m) i * opE C (lam m) i =
        c • (opK C (lam m) i - opKInv C (lam m) i) := by
      ext x
      exact opE_opF_sub_eq C (lam m) i x
    rw [map_piTensorESummand_mul_piTensorFSummand_sub, h0, PiTensorProduct.map_update_smul]
    congr 1
    have h1 : piTensorKStep C lam i ((m : ℕ) + 1) =
        Function.update (fun k => if k < m then opK C (lam k) i else opKInv C (lam k) i) m
          (opK C (lam m) i) := by
      funext k
      unfold piTensorKStep
      by_cases hk : k = m
      · subst hk
        rw [Function.update_self, if_pos (Nat.lt_succ_self _)]
      · rw [Function.update_of_ne hk]
        by_cases h2 : k < m
        · rw [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
        · rw [if_neg h2, if_neg]
          intro h3
          exact h2 (lt_of_le_of_ne (Nat.lt_succ_iff.mp h3) hk)
    have h2 : piTensorKStep C lam i (m : ℕ) =
        Function.update (fun k => if k < m then opK C (lam k) i else opKInv C (lam k) i) m
          (opKInv C (lam m) i) := by
      funext k
      unfold piTensorKStep
      by_cases hk : k = m
      · subst hk
        rw [Function.update_self, if_neg (lt_irrefl _)]
      · rw [Function.update_of_ne hk]
        rfl
    rw [h1, h2, PiTensorProduct.map_update_sub]
  rw [piTensorE_eq_sum, piTensorF_eq_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  have hrow : ∀ m' : Fin l,
      (∑ m : Fin l, PiTensorProduct.map (piTensorESummand C lam i m) *
          PiTensorProduct.map (piTensorFSummand C lam i m')) -
        ∑ m : Fin l, PiTensorProduct.map (piTensorFSummand C lam i m') *
          PiTensorProduct.map (piTensorESummand C lam i m) =
      c • (PiTensorProduct.map (piTensorKStep C lam i ((m' : ℕ) + 1)) -
        PiTensorProduct.map (piTensorKStep C lam i (m' : ℕ))) := by
    intro m'
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m']
    · rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
      exact hdiag m'
    · intro m _ hm
      rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul, sub_eq_zero]
      exact map_piTensorESummand_mul_piTensorFSummand_of_ne C lam i i hm
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun m' _ => hrow m', ← Finset.smul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range
    (fun r => PiTensorProduct.map (piTensorKStep C lam i (r + 1)) -
      PiTensorProduct.map (piTensorKStep C lam i r)) l,
    Finset.sum_range_sub (fun r => PiTensorProduct.map (piTensorKStep C lam i r))]
  congr 2
  funext k
  unfold piTensorKStep
  rw [if_pos k.isLt]

/-- On the tensor product, `K_i E_j = q ^ (α_i | α_j) E_j K_i`, where `K_i` acts on all
factors. -/
theorem map_opK_mul_piTensorE (i j : I) :
    PiTensorProduct.map (fun k => opK C (lam k) i) * Carrier.piTensorE C lam j =
      (RatFunc.X : RatFunc ℚ) ^ C.pairing i j •
        (Carrier.piTensorE C lam j * PiTensorProduct.map (fun k => opK C (lam k) i)) := by
  rw [piTensorE_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  have key : (fun k => opK C (lam k) i * piTensorESummand C lam j m k) =
      fun k => (if k = m then (RatFunc.X : RatFunc ℚ) ^ C.pairing i j else 1) •
        (piTensorESummand C lam j m k * opK C (lam k) i) := by
    funext k
    unfold piTensorESummand
    rcases lt_trichotomy k m with h | h | h
    · rw [if_pos h, if_neg h.ne, one_smul]
      ext x
      rw [Module.End.mul_apply, Module.End.mul_apply, opK_comm]
    · subst h
      rw [if_neg (lt_irrefl k), if_pos rfl, if_pos rfl]
      ext x
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, opK_opE_pair]
    · rw [if_neg (not_lt.mpr h.le), if_neg h.ne', if_neg h.ne', one_smul, mul_one, one_mul]
  rw [key, PiTensorProduct.map_smul_family, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]

/-- On the tensor product, `K_i F_j = q ^ (-(α_i | α_j)) F_j K_i`, where `K_i` acts on all
factors. -/
theorem map_opK_mul_piTensorF (i j : I) :
    PiTensorProduct.map (fun k => opK C (lam k) i) * Carrier.piTensorF C lam j =
      (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) •
        (Carrier.piTensorF C lam j * PiTensorProduct.map (fun k => opK C (lam k) i)) := by
  rw [piTensorF_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  have key : (fun k => opK C (lam k) i * piTensorFSummand C lam j m k) =
      fun k => (if k = m then (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) else 1) •
        (piTensorFSummand C lam j m k * opK C (lam k) i) := by
    funext k
    unfold piTensorFSummand
    rcases lt_trichotomy k m with h | h | h
    · rw [if_pos h, if_neg h.ne, one_smul, mul_one, one_mul]
    · subst h
      rw [if_neg (lt_irrefl k), if_pos rfl, if_pos rfl]
      ext x
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, opK_opF_general]
    · rw [if_neg (not_lt.mpr h.le), if_neg h.ne', if_neg h.ne', one_smul]
      ext x
      rw [Module.End.mul_apply, Module.End.mul_apply, opK_opKInv_comm]
  rw [key, PiTensorProduct.map_smul_family, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]

end Commutator

section TensorForm

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- A pure tensor of integral vectors lies in the integral form of the tensor product. -/
theorem tprod_mem_piTensorIntegralForm {y : ∀ m, IntegrableModule.RootForm C (lam m)}
    (hy : ∀ m, y m ∈ integralForm C (lam m)) :
    PiTensorProduct.tprod (RatFunc ℚ) y ∈ Carrier.piTensorIntegralForm C lam :=
  Submodule.subset_span ⟨y, hy, rfl⟩

/-- The tensor product of the highest weight vectors lies in the integral form. -/
theorem tprod_vector_mem_piTensorIntegralForm :
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ∈ Carrier.piTensorIntegralForm C
        lam :=
  tprod_mem_piTensorIntegralForm C lam fun m => vector_mem_dividedPowerSpan C (lam m) _

/-- The action of a Laurent polynomial on the tensor product is that of the rational function. -/
theorem laurent_smul_eq (a : laurentSubalgebra ℤ ℚ)
    (x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) : a • x = (a : RatFunc ℚ) • x := by
  rw [← smul_one_smul (RatFunc ℚ) a x]
  congr 1
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one]

/-- A linear map defined on the tensor product sends the integral form into a submodule over
`ℤ[q, q⁻¹]` as soon as it does so for the pure tensors of integral vectors. -/
theorem map_mem_of_mem_piTensorIntegralForm {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (f : (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] M)
    (N : Submodule (laurentSubalgebra ℤ ℚ) M)
    (hf : ∀ y : ∀ m, IntegrableModule.RootForm C (lam m), (∀ m, y m ∈ integralForm C (lam m)) →
      f (PiTensorProduct.tprod (RatFunc ℚ) y) ∈ N)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    f x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    exact hf y hy
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [laurent_smul_eq, map_smul]
    exact N.smul_mem a hy

/-- The integral form of the tensor product is stable under `F_i`. -/
theorem piTensorF_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    Carrier.piTensorF C lam i x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam (Carrier.piTensorF C lam i) _ (fun y hy => ?_) hx
  rw [piTensorF_tprod]
  refine Submodule.sum_mem _ fun m _ => tprod_mem_piTensorIntegralForm C lam fun m' => ?_
  split_ifs
  · exact hy m'
  · exact opF_mem_integralForm C (lam m') i (hy m')
  · exact opKInv_mem_integralForm C (lam m') i (hy m')

/-- The integral form of the tensor product is stable under `E_i`. -/
theorem piTensorE_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    Carrier.piTensorE C lam i x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam (Carrier.piTensorE C lam i) _ (fun y hy => ?_) hx
  rw [piTensorE_tprod]
  refine Submodule.sum_mem _ fun m _ => tprod_mem_piTensorIntegralForm C lam fun m' => ?_
  split_ifs
  · exact opK_mem_integralForm C (lam m') i (hy m')
  · exact opE_mem_integralForm C (lam m') i (hy m')
  · exact hy m'

/-- The integral form of the tensor product is stable under `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem map_opK_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    PiTensorProduct.map (fun m => opK C (lam m) i) x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam _ _ (fun y hy => ?_) hx
  rw [PiTensorProduct.map_tprod]
  exact tprod_mem_piTensorIntegralForm C lam fun m => opK_mem_integralForm C (lam m) i (hy m)

/-- On the integral form of the tensor product the coefficient of `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` is a
Laurent polynomial with integer coefficients. -/
theorem piTensorCounit_mem_of_mem_piTensorIntegralForm
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    piTensorCounit C lam x ∈ laurentSubalgebra ℤ ℚ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    rw [piTensorCounit_tprod]
    exact Subalgebra.prod_mem _ fun m _ => counit_mem_of_mem_dividedPowerSpan C (lam m) _ (hy m)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [laurent_smul_eq, map_smul, smul_eq_mul]
    exact mul_mem a.2 hy

/-- A multiple `a • (v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ})` of the tensor product of the highest weight vectors
lies in the integral form exactly when `a` is a Laurent polynomial with integer coefficients. -/
theorem smul_tprod_vector_mem_piTensorIntegralForm_iff (a : RatFunc ℚ) :
    a • (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ∈
      Carrier.piTensorIntegralForm C lam ↔ a ∈ laurentSubalgebra ℤ ℚ := by
  constructor
  · intro h
    have h1 := piTensorCounit_mem_of_mem_piTensorIntegralForm C lam h
    rw [map_smul, piTensorCounit_tprod, smul_eq_mul] at h1
    simpa only [counit_vector, Finset.prod_const_one, mul_one] using h1
  · intro ha
    have h1 := (Carrier.piTensorIntegralForm C lam).smul_mem (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ)
      (tprod_vector_mem_piTensorIntegralForm C lam)
    rwa [laurent_smul_eq] at h1

/-- Without factors, the integral form of the tensor product `ℚ(q)` is `ℤ[q, q⁻¹]`. -/
theorem mem_piTensorIntegralForm_zero (lam : Fin 0 → I → ℕ)
    (x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    x ∈ Carrier.piTensorIntegralForm C lam ↔
      PiTensorProduct.isEmptyEquiv (Fin 0) x ∈ laurentSubalgebra ℤ ℚ := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      rw [PiTensorProduct.isEmptyEquiv_apply_tprod]
      exact one_mem _
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | smul a y _ hy =>
      rw [laurent_smul_eq, map_smul, smul_eq_mul]
      exact mul_mem a.2 hy
  · intro hx
    have h1 : x = PiTensorProduct.isEmptyEquiv (Fin 0) x •
        PiTensorProduct.tprod (RatFunc ℚ) (fun m => vector C (lam m)) := by
      apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
      rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
    rw [h1]
    exact (smul_tprod_vector_mem_piTensorIntegralForm_iff C lam _).2 hx

/-- For a single factor, the integral form of the tensor product is Lusztig's integral form of
`V(λ)`. -/
theorem mem_piTensorIntegralForm_one (lam : Fin 1 → I → ℕ)
    (x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :
    x ∈ Carrier.piTensorIntegralForm C lam ↔
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) x ∈ integralForm C (lam 0) := by
  constructor
  · intro hx
    exact map_mem_of_mem_piTensorIntegralForm C lam
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap (integralForm C (lam 0))
      (fun y hy => by
        rw [LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_apply_tprod]
        exact hy 0) hx
  · intro hx
    have h2 := PiTensorProduct.subsingletonEquiv_symm_apply (R := RatFunc ℚ)
      (s := fun m : Fin 1 => IntegrableModule.RootForm C (lam m)) (0 : Fin 1)
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1) x)
    rw [LinearEquiv.symm_apply_apply] at h2
    rw [h2]
    refine tprod_mem_piTensorIntegralForm C lam fun m => ?_
    obtain rfl : m = 0 := Subsingleton.elim _ _
    simp only [Function.update_self]
    exact hx

/-- The integral form of the tensor product is the image of the tensor product over
`ℤ[q, q⁻¹]` of the integral forms of the factors. -/
theorem range_integralPiTensorMap :
    LinearMap.range (integralPiTensorMap C lam) = Carrier.piTensorIntegralForm C lam := by
  rw [← Submodule.map_top, ← PiTensorProduct.span_tprod_eq_top, Submodule.map_span,
    Carrier.piTensorIntegralForm]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨fun m => y m, fun m => (y m).2, integralPiTensorMap_tprod C lam y⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨fun m => ⟨y m, hy m⟩, rfl⟩, integralPiTensorMap_tprod C lam _⟩

/-- The integral form of the tensor product spans the tensor product over `ℚ(q)`. -/
theorem span_piTensorIntegralForm :
    Submodule.span (RatFunc ℚ)
      (Carrier.piTensorIntegralForm C lam : Set (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam
          m))) = ⊤ := by
  set S := Submodule.span (RatFunc ℚ)
    (Carrier.piTensorIntegralForm C lam : Set (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)))
        with hS
  have key : ∀ (s : Finset (Fin l)) (x : ∀ m, IntegrableModule.RootForm C (lam m)),
      (∀ m, m ∉ s → x m ∈ integralForm C (lam m)) →
        PiTensorProduct.tprod (RatFunc ℚ) x ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      exact Submodule.subset_span
        (tprod_mem_piTensorIntegralForm C lam fun m => hx m (Finset.notMem_empty m))
    | insert a s ha ih =>
      intro x hx
      have hxa : x a ∈ Submodule.span (RatFunc ℚ)
          (integralForm C (lam a) : Set (IntegrableModule.RootForm C (lam a))) := by
        rw [integralForm_eq_dividedPowerSpan, span_dividedPowerSpan]
        exact Submodule.mem_top
      have hstep : ∀ y ∈ Submodule.span (RatFunc ℚ)
          (integralForm C (lam a) : Set (IntegrableModule.RootForm C (lam a))),
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update x a y) ∈ S := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          refine ih _ fun m hm => ?_
          by_cases hma : m = a
          · subst hma
            rw [Function.update_self]
            exact hy
          · rw [Function.update_of_ne hma]
            exact hx m fun h => (Finset.mem_insert.mp h).elim hma hm
        | zero =>
          rw [MultilinearMap.map_update_zero]
          exact zero_mem S
        | add y z _ _ hy hz =>
          rw [MultilinearMap.map_update_add]
          exact add_mem hy hz
        | smul c y _ hy =>
          rw [MultilinearMap.map_update_smul]
          exact Submodule.smul_mem S c hy
      have h := hstep (x a) hxa
      rwa [Function.update_eq_self] at h
  have hall : ∀ x, x ∈ S := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      exact Submodule.smul_mem S c
        (key Finset.univ x fun m hm => absurd (Finset.mem_univ m) hm)
    | add x y hx hy => exact add_mem hx hy
  exact eq_top_iff.mpr fun x _ => hall x

end TensorForm

section Values

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- `E_i` kills the tensor product of the highest weight vectors. -/
theorem piTensorE_tprod_vector (i : I) :
    Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) = 0 :=
        by
  rw [piTensorE_tprod]
  refine Finset.sum_eq_zero fun m _ => ?_
  refine (PiTensorProduct.tprod (RatFunc ℚ)).map_coord_zero m ?_
  rw [if_neg (lt_irrefl m), if_pos rfl, opE_vector]

/-- `K_i ⊗ ⋯ ⊗ K_i` multiplies the tensor product of the highest weight vectors by
`q_i ^ ⟨h_i, λ₁ + ⋯ + λ_ℓ⟩`. -/
theorem map_opK_tprod_vector (i : I) :
    PiTensorProduct.map (fun m => opK C (lam m) i)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * ∑ m, lam m i) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  rw [PiTensorProduct.map_tprod]
  have h : (fun m => opK C (lam m) i (vector C (lam m))) =
      fun m => ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam m i)) • vector C (lam m) :=
    funext fun m => opK_vector C (lam m) i
  rw [h, MultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹` multiplies the tensor product of the highest weight vectors by
`q_i ^ (-⟨h_i, λ₁ + ⋯ + λ_ℓ⟩)`. -/
theorem map_opKInv_tprod_vector (i : I) :
    PiTensorProduct.map (fun m => opKInv C (lam m) i)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * ∑ m, lam m i))⁻¹ •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  rw [PiTensorProduct.map_tprod]
  have h : (fun m => opKInv C (lam m) i (vector C (lam m))) =
      fun m => ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam m i))⁻¹ • vector C (lam m) :=
    funext fun m => opKInv_vector C (lam m) i
  rw [h, MultilinearMap.map_smul_univ, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.mul_sum]

/-- `K_i ⊗ ⋯ ⊗ K_i` and `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹` are inverse to each other. -/
theorem map_opK_mul_map_opKInv (i : I) :
    PiTensorProduct.map (fun m => opK C (lam m) i) *
          PiTensorProduct.map (fun m => opKInv C (lam m) i) = 1 ∧
      PiTensorProduct.map (fun m => opKInv C (lam m) i) *
          PiTensorProduct.map (fun m => opK C (lam m) i) = 1 := by
  constructor
  · rw [Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
    have h : (fun m => opK C (lam m) i ∘ₗ opKInv C (lam m) i) = fun _ => LinearMap.id :=
      funext fun m => LinearMap.ext fun x => opK_opKInv C (lam m) i x
    rw [h, PiTensorProduct.map_id]
    rfl
  · rw [Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
    have h : (fun m => opKInv C (lam m) i ∘ₗ opK C (lam m) i) = fun _ => LinearMap.id :=
      funext fun m => LinearMap.ext fun x => opKInv_opK C (lam m) i x
    rw [h, PiTensorProduct.map_id]
    rfl

/-- On the tensor product of the highest weight vectors, `E_i F_i` is the quantum integer
`[⟨h_i, λ₁ + ⋯ + λ_ℓ⟩]_{q_i}`: the tensor product of the highest weight vectors is a highest
weight vector of weight `λ₁ + ⋯ + λ_ℓ`. -/
theorem piTensorE_piTensorF_tprod_vector (i : I) :
    Carrier.piTensorE C lam i
        (Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * ∑ m, lam m i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * ∑ m, lam m i))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  have h := LinearMap.congr_fun (piTensorE_mul_piTensorF_sub C lam i)
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, piTensorE_tprod_vector,
    map_zero, sub_zero, LinearMap.smul_apply, LinearMap.sub_apply, map_opK_tprod_vector,
    map_opKInv_tprod_vector, ← sub_smul, smul_smul] at h
  exact h

end Values

section Two

variable (lam : Fin 2 → I → ℕ)

/-- On two factors, `F_i (v ⊗ v') = q_i ^ (-⟨h_i, λ₂⟩) • F_i v ⊗ v' + v ⊗ F_i v'` for the highest
weight vectors: the first summand carries the scalar of `K_i⁻¹` on the second factor. -/
theorem piTensorF_tprod_vector_two (i : I) :
    Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) i (vector C (lam 0)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1)))) := by
  rw [piTensorF_tprod, Fin.sum_univ_two]
  congr 1
  · have h : (fun m' : Fin 2 => if m' < 0 then vector C (lam m')
        else if m' = 0 then opF C (lam m') i (vector C (lam m'))
        else opKInv C (lam m') i (vector C (lam m'))) =
        Function.update (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0)))) 1
          (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
            Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) i (vector C (lam 0))) 1) := by
      funext m'
      fin_cases m'
      · simp
      · simp [opKInv_vector]
    rw [h, MultilinearMap.map_update_smul, Function.update_eq_self]
  · congr 1
    funext m'
    fin_cases m'
    · simp
    · simp

/-- On two factors, `E_i (F_i v ⊗ v') = [⟨h_i, λ₁⟩]_{q_i} • v ⊗ v'`. -/
theorem piTensorE_tprod_update_zero (i : I) :
    Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  rw [piTensorE_tprod, Fin.sum_univ_two]
  have h1 : (PiTensorProduct.tprod (RatFunc ℚ) fun m' : Fin 2 =>
      if m' < 1 then opK C (lam m') i (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))) m')
      else if m' = 1 then opE C (lam m') i (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))) m')
      else Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))) m') = 0 := by
    refine (PiTensorProduct.tprod (RatFunc ℚ)).map_coord_zero 1 ?_
    simp [opE_vector]
  have h0 : (fun m' : Fin 2 =>
      if m' < 0 then opK C (lam m') i (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))) m')
      else if m' = 0 then opE C (lam m') i (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))) m')
      else Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))) m') =
      Function.update (fun m => vector C (lam m)) 0
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i))⁻¹)) •
          (fun m => vector C (lam m)) 0) := by
    funext m'
    fin_cases m'
    · simp [opE_opF_vector]
    · simp
  rw [h1, add_zero, h0, MultilinearMap.map_update_smul, Function.update_eq_self]

/-- On two factors, `E_i (v ⊗ F_i v') = q_i ^ ⟨h_i, λ₁⟩ [⟨h_i, λ₂⟩]_{q_i} • v ⊗ v'`: the
operator `K_i` acts on the first factor. -/
theorem piTensorE_tprod_update_one (i : I) :
    Carrier.piTensorE C lam i (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1))))) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹))) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  rw [piTensorE_tprod, Fin.sum_univ_two]
  have h0 : (PiTensorProduct.tprod (RatFunc ℚ) fun m' : Fin 2 =>
      if m' < 0 then opK C (lam m') i (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1))) m')
      else if m' = 0 then opE C (lam m') i (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1))) m')
      else Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1))) m') = 0 := by
    refine (PiTensorProduct.tprod (RatFunc ℚ)).map_coord_zero 0 ?_
    simp [opE_vector]
  have h1 : (fun m' : Fin 2 =>
      if m' < 1 then opK C (lam m') i (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1))) m')
      else if m' = 1 then opE C (lam m') i (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1))) m')
      else Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1))) m') =
      fun m' : Fin 2 => (if m' = 0 then (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i)
        else ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹)) • vector C (lam m') := by
    funext m'
    fin_cases m'
    · simp [opK_vector]
    · simp [opE_opF_vector]
  rw [h0, zero_add, h1, MultilinearMap.map_smul_univ, Fin.prod_univ_two]
  simp

/-- The opposite coproduct `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` gives another vector: for weights with
`⟨h_i, λ₁⟩ ≥ 1` and `⟨h_i, λ₂⟩ ≥ 1`, the vector `F_i (v ⊗ v')` is not
`F_i v ⊗ v' + q_i ^ (-⟨h_i, λ₁⟩) • v ⊗ F_i v'`. -/
theorem piTensorF_tprod_vector_two_ne (i : I) (h0 : 1 ≤ lam 0 i) (h1 : 1 ≤ lam 1 i) :
    Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) ≠
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0)))) +
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
            (opF C (lam 1) i (vector C (lam 1)))) := by
  intro h
  have h2 := congrArg (lowCoeffTwo C lam i) h
  rw [piTensorF_tprod_vector_two, map_add, map_add, map_smul, map_smul, lowCoeffTwo_update_zero,
    lowCoeffTwo_update_one, smul_zero, add_zero, add_zero, smul_eq_mul] at h2
  have h3 := mul_right_cancel₀ (qInt_ne_zero C (lam 0) i h0) (h2.trans (one_mul _).symm)
  rw [inv_eq_one] at h3
  have hd := C.d_pos i
  exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero (by omega) (by omega)) h3

/-- On two factors, `F_j (x ⊗ y) = F_j x ⊗ K_j⁻¹ y + x ⊗ F_j y`. -/
theorem piTensorF_tprod_two (j : I) (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorF C lam j (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (Function.update x 0 (opF C (lam 0) j (x 0))) 1
            (opKInv C (lam 1) j (x 1))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update x 1 (opF C (lam 1) j (x 1))) := by
  rw [piTensorF_tprod, Fin.sum_univ_two]
  congr 1
  · congr 1
    funext m'
    fin_cases m'
    · simp
    · simp
  · congr 1
    funext m'
    fin_cases m'
    · simp
    · simp

/-- On two factors, `F_j (F_i v ⊗ v') = q_j ^ (-⟨h_j, λ₂⟩) • F_j F_i v ⊗ v' + F_i v ⊗ F_j v'`. -/
theorem piTensorF_tprod_update_zero (i j : I) :
    Carrier.piTensorF C lam j (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d j * lam 1 j))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) j (opF C (lam 0) i (vector C (lam 0))))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) i (vector C (lam 0)))) 1 (opF C (lam 1) j (vector C (lam 1)))) := by
  rw [piTensorF_tprod_two]
  congr 1
  rw [Function.update_idem, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), opKInv_vector,
    MultilinearMap.map_update_smul]
  congr 2
  funext m'
  fin_cases m'
  · simp
  · simp

/-- On two factors,
`F_j (v ⊗ F_i v') = q ^ (-(α_j | λ₂ - α_i)) • F_j v ⊗ F_i v' + v ⊗ F_j F_i v'`: the operator
`K_j⁻¹` acts on the vector `F_i v'` of weight `λ₂ - α_i`. -/
theorem piTensorF_tprod_update_one (i j : I) :
    Carrier.piTensorF C lam j (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1))))) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * lam 1 j - C.pairing j i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) j (vector C (lam 0)))) 1 (opF C (lam 1) i (vector C (lam 1)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) j (opF C (lam 1) i (vector C (lam 1))))) := by
  rw [piTensorF_tprod_two]
  congr 1
  · rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      opKInv_opF_vector, MultilinearMap.map_update_smul]
    congr 2
    funext m'
    fin_cases m'
    · simp
    · simp
  · rw [Function.update_idem, Function.update_self]

end Two

end IntegrableModule.RootForm

end QuantumGroup
