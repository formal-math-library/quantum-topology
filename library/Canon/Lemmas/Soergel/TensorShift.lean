import Canon.Lemmas.Soergel.Bridge

/-!
# Shifts in the right factor of a tensor product

A grading shift can be taken out of the right factor of a tensor product of complexes of graded
bimodules: `M ⊗ (Q^a T^b X) ≃ Q^a T^b (M ⊗ X)`. On the underlying modules the isomorphism is
`m ⊗ x ↦ ε(m) m ⊗ x`, where `ε(m) = (-1)^(b q)` for `m` of homological degree `q`: the shift
multiplies the differential of `X` by `(-1)^b`, and the sign makes up for the differential of `M`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section TensorShift

variable (M X : BimoduleComplex k n) (a b : ℤ)

/-- The operator acting on the part of homological degree `q` as `(-1)^(b q)`: the identity when
`b` is even and the sign operator when `b` is odd. -/
def signPow : M.carrier →ₗ[k] M.carrier :=
  if Even b then LinearMap.id else M.sign

/-- The operator `(-1)^(b q)` is a bimodule map preserving both degrees. -/
theorem isBimodHom_signPow : IsBimodHom M M 0 0 (signPow M b) := by
  unfold signPow
  split_ifs
  · exact IsBimodHom.id M
  · exact IsBimodHom.sign M

/-- The operator `(-1)^(b q)` is an involution. -/
theorem signPow_signPow (m : M.carrier) : signPow M b (signPow M b m) = m := by
  unfold signPow
  split_ifs
  · rfl
  · exact M.sign_sign_apply m

/-- The operator `(-1)^(b q)` commutes with the differential up to the sign `(-1)^b`. -/
theorem signPow_d (m : M.carrier) :
    signPow M b (M.d m) = ((b.negOnePow : ℤ) : k) • M.d (signPow M b m) := by
  unfold signPow
  split_ifs with h
  · rw [Int.negOnePow_even b h, Units.val_one, Int.cast_one, one_smul]
    rfl
  · rw [Int.negOnePow_odd b (Int.not_even_iff_odd.mp h), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    exact M.sign_d_apply m

/-- The operator `(-1)^(b q)` commutes with the sign operator. -/
theorem signPow_sign (m : M.carrier) : signPow M b (M.sign m) = M.sign (signPow M b m) := by
  unfold signPow
  split_ifs <;> rfl

/-- The map `m ⊗ x ↦ (-1)^(b q) m ⊗ x` from `M ⊗ (Q^a T^b X)` to `M ⊗ X`. -/
def tensorShiftHom : (M.tensor (X.shift a b)).carrier →ₗ[k] (M.tensor X).carrier :=
  tensorMap (signPow M b) (unshift X a b).toLinearMap (isBimodHom_signPow M b).xr
    (fun i x => unshift_xl X a b i x)

/-- The map from `M ⊗ (Q^a T^b X)` to `M ⊗ X` on pure tensors. -/
theorem tensorShiftHom_tmul (m : M.carrier) (x : (X.shift a b).carrier) :
    tensorShiftHom M X a b (tmul M (X.shift a b) m x) =
      tmul M X (signPow M b m) (unshift X a b x) := rfl

/-- The map `m ⊗ x ↦ (-1)^(b q) m ⊗ x` from `M ⊗ X` to `M ⊗ (Q^a T^b X)`. -/
def tensorShiftInv : (M.tensor X).carrier →ₗ[k] (M.tensor (X.shift a b)).carrier :=
  tensorMap (signPow M b) (unshift X a b).symm.toLinearMap (isBimodHom_signPow M b).xr
    (fun _ _ => rfl)

/-- The map from `M ⊗ X` to `M ⊗ (Q^a T^b X)` on pure tensors. -/
theorem tensorShiftInv_tmul (m : M.carrier) (x : X.carrier) :
    tensorShiftInv M X a b (tmul M X m x) =
      tmul M (X.shift a b) (signPow M b m) ((unshift X a b).symm x) := rfl

/-- The linear equivalence `m ⊗ x ↦ (-1)^(b q) m ⊗ x` between `M ⊗ (Q^a T^b X)` and `M ⊗ X`. -/
def tensorShiftAux : (M.tensor (X.shift a b)).carrier ≃ₗ[k] (M.tensor X).carrier :=
  LinearEquiv.ofLinearMap (tensorShiftHom M X a b) (tensorShiftInv M X a b)
    (tensor_ext M X fun m x => by
      change tensorShiftHom M X a b (tensorShiftInv M X a b (tmul M X m x)) = tmul M X m x
      rw [tensorShiftInv_tmul, tensorShiftHom_tmul, signPow_signPow,
        LinearEquiv.apply_symm_apply])
    (tensor_ext M (X.shift a b) fun m x => by
      change tensorShiftInv M X a b (tensorShiftHom M X a b (tmul M (X.shift a b) m x)) =
        tmul M (X.shift a b) m x
      rw [tensorShiftHom_tmul, tensorShiftInv_tmul, signPow_signPow,
        LinearEquiv.symm_apply_apply])

/-- The identification of `M ⊗ (Q^a T^b X)` with `Q^a T^b (M ⊗ X)`: on the underlying modules it
sends `m ⊗ x` to `(-1)^(b q) m ⊗ x` for `m` of homological degree `q`. -/
def tensorShiftEquiv :
    (M.tensor (X.shift a b)).carrier ≃ₗ[k] ((M.tensor X).shift a b).carrier :=
  (tensorShiftAux M X a b).trans (unshift (M.tensor X) a b).symm

/-- The identification of `M ⊗ (Q^a T^b X)` with `Q^a T^b (M ⊗ X)` on pure tensors. -/
theorem unshift_tensorShiftEquiv_tmul (m : M.carrier) (x : (X.shift a b).carrier) :
    unshift (M.tensor X) a b (tensorShiftEquiv M X a b (tmul M (X.shift a b) m x)) =
      tmul M X (signPow M b m) (unshift X a b x) := rfl

/-- The identification of `M ⊗ (Q^a T^b X)` with `Q^a T^b (M ⊗ X)` is a bimodule map preserving
both degrees. -/
theorem tensorShiftEquiv_isBimodHom :
    IsBimodHom (M.tensor (X.shift a b)) ((M.tensor X).shift a b) 0 0
      (tensorShiftEquiv M X a b).toLinearMap :=
  ((isBimodHom_unshift_symm (M.tensor X) a b).comp
    ((isBimodHom_signPow M b).tensorMap (isBimodHom_unshift X a b))).congr_deg (by ring) (by ring)

/-- The identification of `M ⊗ (Q^a T^b X)` with `Q^a T^b (M ⊗ X)` commutes with the
differentials. -/
theorem tensorShiftEquiv_d (t : (M.tensor (X.shift a b)).carrier) :
    tensorShiftEquiv M X a b ((M.tensor (X.shift a b)).d t) =
      ((M.tensor X).shift a b).d (tensorShiftEquiv M X a b t) := by
  apply (unshift (M.tensor X) a b).injective
  rw [unshift_d]
  have key : (unshift (M.tensor X) a b).toLinearMap ∘ₗ (tensorShiftEquiv M X a b).toLinearMap ∘ₗ
      (M.tensor (X.shift a b)).d =
      ((b.negOnePow : ℤ) : k) • ((M.tensor X).d ∘ₗ (unshift (M.tensor X) a b).toLinearMap ∘ₗ
        (tensorShiftEquiv M X a b).toLinearMap) :=
    tensor_ext M (X.shift a b) fun m x => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
        map_add, unshift_tensorShiftEquiv_tmul, unshift_d, signPow_d, signPow_sign, smul_tmul,
        tmul_smul, LinearMap.smul_apply, smul_add]
  exact LinearMap.congr_fun key t

/-- Shifts can be taken out of the right factor of a tensor product:
`M ⊗ (Q^a T^b X) ≃ Q^a T^b (M ⊗ X)`. -/
def HtpyData.tensorShift : HtpyData (M.tensor (X.shift a b)) ((M.tensor X).shift a b) :=
  HtpyData.ofEquiv' (tensorShiftEquiv M X a b) (tensorShiftEquiv_isBimodHom M X a b)
    (tensorShiftEquiv_d M X a b)

/-- Shifts can be taken out of the right factor of a tensor product, up to homotopy
equivalence. -/
theorem HtpyEquiv.tensorShift : HtpyEquiv (M.tensor (X.shift a b)) ((M.tensor X).shift a b) :=
  ⟨HtpyData.tensorShift M X a b⟩

end TensorShift

end BimoduleComplex

end Soergel
