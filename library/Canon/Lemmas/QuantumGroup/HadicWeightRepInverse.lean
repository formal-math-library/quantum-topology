/-
The coproduct of the h-adic quantum group at the inverse parameter: the operators on a tensor
product of weight representations and their relations.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.HadicWeightRep

/-!
# The coproduct at the inverse parameter

Replacing `q` by `q⁻¹`, that is the form `B` by `-B`, turns a weight representation of the h-adic
quantum group into one with the same operators `H x`, `E i`, `F i` and with `K μ` replaced by
`K (-μ)`.  Carried through this change, the coproduct of the quantum group becomes

`Δ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i ⊗ F_i`,

and its opposite is `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`.  The operators
that these two coproducts define on a tensor product of weight representations satisfy the
relations of the quantum group, so both are tensor products, different from the one of the
coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`.

* `QuantumGroup.HadicWeightRep.negForm`: a weight representation read for the form `-B`.
* `QuantumGroup.HadicWeightRep.tensorEInv`, `tensorFInv`: the operators of the coproduct at
  `q⁻¹`, with their relations `tensorEInv_mul_tensorFInv`, `qSerre_tensorEInv`,
  `qSerre_tensorFInv`.
* `QuantumGroup.HadicWeightRep.tensorEInvOp`, `tensorFInvOp`: the operators of its opposite,
  with their relations `tensorEInvOp_mul_tensorFInvOp`, `qSerre_tensorEInvOp`,
  `qSerre_tensorFInvOp`.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup

/-- The quantum Serre elements at `v⁻¹` and at `v` agree. -/
theorem qSerre_inv {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (n : ℕ)
    (x y : A) : qSerre k v⁻¹ n x y = qSerre k v n x y := by
  simp only [qSerre, qBinomial_inv]

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥}

/-- The pairing of the opposite form is the opposite pairing. -/
theorem pairing_neg_form (l m : Module.Dual ℂ 𝔥) : pairing (-B) l m = -pairing B l m := by
  simp only [pairing, LinearMap.neg_apply]
  ring

/-- For the opposite form the series `q ^ ((l, l) / 2)` is replaced by its inverse. -/
theorem hadicPow_neg_form_half (l : Module.Dual ℂ 𝔥) :
    hadicPow ((-B) l l / 2) = (hadicPow (B l l / 2))⁻¹ := by
  rw [← hadicPow_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_div]

variable [IsCartanForm B α]

/-- The opposite form has the same Cartan matrix. -/
instance isCartanForm_neg : IsCartanForm (-B) α where
  isSymm := ⟨fun l m => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      (IsCartanForm.isSymm (B := B) (α := α)).eq l m]⟩
  linearIndependent := IsCartanForm.linearIndependent (B := B) (α := α)
  root_self_ne_zero i := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply]
    exact neg_ne_zero.mpr (IsCartanForm.root_self_ne_zero (B := B) (α := α) i)
  exists_coroot i := by
    obtain ⟨h, hh⟩ := IsCartanForm.exists_coroot (B := B) (α := α) i
    exact ⟨h, fun γ => by simp only [LinearMap.neg_apply, hh γ, neg_div, neg_mul]⟩
  cartan_nonpos i j hij := by
    obtain ⟨m, hm⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) i j hij
    exact ⟨m, by simp only [LinearMap.neg_apply, mul_neg, neg_div_neg_eq, hm]⟩

variable [Fact (∀ i, α i ∈ Λ)]

/-- A weight representation read at `q⁻¹`: the same module and the same operators `H x`, `E i`,
`F i`, as a weight representation for the opposite form `-B`, for which the operator `K μ` is
the former `K (-μ)`. -/
def negForm (M : HadicWeightRep Λ B α) : HadicWeightRep Λ (-B) α where
  M := M.M
  H := M.H
  E := M.E
  F := M.F
  K μ := M.K (-μ)
  iSup_weightSpace := M.iSup_weightSpace
  mem_of_weightSpace_ne_bot := M.mem_of_weightSpace_ne_bot
  K_apply μ l v hv := by
    rw [M.K_apply (-μ) l v hv, pairing_neg_right, pairing_neg_form]
  lie_H_E := M.lie_H_E
  lie_H_F := M.lie_H_F
  lie_E_F i j := by
    have h := M.lie_E_F i j
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_div, neg_neg, neg_neg, ← neg_sub, neg_smul,
      h]
    split_ifs
    · rw [neg_sub]
    · rw [neg_zero]
  serre_E i j hij n hn := by
    have hn' : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
      rw [hn, pairing_neg_form, LinearMap.neg_apply, LinearMap.neg_apply, mul_neg,
        neg_div_neg_eq]
    rw [hadicPow_neg_form_half, qSerre_inv]
    exact M.serre_E i j hij n hn'
  serre_F i j hij n hn := by
    have hn' : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
      rw [hn, pairing_neg_form, LinearMap.neg_apply, LinearMap.neg_apply, mul_neg,
        neg_div_neg_eq]
    rw [hadicPow_neg_form_half, qSerre_inv]
    exact M.serre_F i j hij n hn'

section Inv

variable (M N : HadicWeightRep Λ B α)

/-- The action of `E i` on the tensor product of two weight representations through the
coproduct at `q⁻¹`, `Δ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
def tensorEInv (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.E i) (N.K (-α i)) + TensorProduct.map 1 (N.E i)

/-- The action of `F i` on the tensor product of two weight representations through the
coproduct at `q⁻¹`, `Δ F_i = F_i ⊗ 1 + K_i ⊗ F_i`. -/
def tensorFInv (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (α i)) (N.F i)

/-- The operator `tensorF` of the representations read at `q⁻¹`, on the tensor product of the
modules of `M` and `N`. -/
private def tensorFNegForm (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (- -α i)) (N.F i)

private theorem tensorFNegForm_eq (i : ι) : tensorFNegForm M N i = tensorFInv M N i := by
  rw [tensorFNegForm, neg_neg, tensorFInv]

/-- The operators of the coproduct at `q⁻¹` satisfy `[H x, E i] = α i x • E i`. -/
theorem tensorH_mul_tensorEInv (x : 𝔥) (i : ι) :
    tensorH M N x * tensorEInv M N i - tensorEInv M N i * tensorH M N x =
      C (α i x) • tensorEInv M N i :=
  tensorH_mul_tensorE (negForm M) (negForm N) x i

/-- The operators of the coproduct at `q⁻¹` satisfy `[H x, F i] = -α i x • F i`. -/
theorem tensorH_mul_tensorFInv (x : 𝔥) (i : ι) :
    tensorH M N x * tensorFInv M N i - tensorFInv M N i * tensorH M N x =
      -(C (α i x) • tensorFInv M N i) := by
  have h : tensorH M N x * tensorFNegForm M N i - tensorFNegForm M N i * tensorH M N x =
      -(C (α i x) • tensorFNegForm M N i) := tensorH_mul_tensorF (negForm M) (negForm N) x i
  rwa [tensorFNegForm_eq] at h

/-- The operators of the coproduct at `q⁻¹` satisfy
`(q_i - q_i⁻¹) • [E i, F j] = δ_ij (K_i ⊗ K_i - K_i⁻¹ ⊗ K_i⁻¹)`. -/
theorem tensorEInv_mul_tensorFInv (i j : ι) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (tensorEInv M N i * tensorFInv M N j - tensorFInv M N j * tensorEInv M N i) =
      if i = j then tensorK M N (α i) - tensorK M N (-α i) else 0 := by
  have h : ((hadicPow ((-B) (α i) (α i) / 2) : ℂ⟦X⟧) -
        (hadicPow (-((-B) (α i) (α i) / 2)) : ℂ⟦X⟧)) •
      (tensorEInv M N i * tensorFNegForm M N j - tensorFNegForm M N j * tensorEInv M N i) =
        if i = j then tensorK M N (-α i) - tensorK M N (- -α i) else 0 :=
    tensorE_mul_tensorF (negForm M) (negForm N) i j
  rw [tensorFNegForm_eq, neg_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_div, neg_neg,
    ← neg_sub (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧)] at h
  have key : ∀ (s : ℂ⟦X⟧) (z : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)), -(s • z) = (-s) • z :=
    fun s z => (neg_smul s z).symm
  rw [← neg_inj, key]
  refine h.trans ?_
  split_ifs
  · rw [neg_sub]
  · rw [neg_zero]

/-- The operators `E i` of the coproduct at `q⁻¹` satisfy the quantum Serre relations. -/
theorem qSerre_tensorEInv (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (tensorEInv M N i) (tensorEInv M N j) = 0 := by
  have hn' : (n : ℂ) = 1 - 2 * pairing (-B) (α i) (α j) / (-B) (α i) (α i) := by
    rw [hn, pairing_neg_form, LinearMap.neg_apply, LinearMap.neg_apply, mul_neg, neg_div_neg_eq]
  have h : qSerre ℂ⟦X⟧ (hadicPow ((-B) (α i) (α i) / 2)) n (tensorEInv M N i)
      (tensorEInv M N j) = 0 := qSerre_tensorE (negForm M) (negForm N) i j hij n hn'
  rwa [hadicPow_neg_form_half, qSerre_inv] at h

/-- The operators `F i` of the coproduct at `q⁻¹` satisfy the quantum Serre relations. -/
theorem qSerre_tensorFInv (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (tensorFInv M N i) (tensorFInv M N j) = 0 := by
  have hn' : (n : ℂ) = 1 - 2 * pairing (-B) (α i) (α j) / (-B) (α i) (α i) := by
    rw [hn, pairing_neg_form, LinearMap.neg_apply, LinearMap.neg_apply, mul_neg, neg_div_neg_eq]
  have h : qSerre ℂ⟦X⟧ (hadicPow ((-B) (α i) (α i) / 2)) n (tensorFNegForm M N i)
      (tensorFNegForm M N j) = 0 := qSerre_tensorF (negForm M) (negForm N) i j hij n hn'
  rwa [hadicPow_neg_form_half, qSerre_inv, tensorFNegForm_eq, tensorFNegForm_eq] at h

end Inv

section Flip

variable (M N : HadicWeightRep Λ B α)

/-- Conjugation by the flip `N ⊗ M ≃ M ⊗ N` exchanges the two factors of a tensor product of
maps. -/
theorem comm_conj_map (f : Module.End ℂ⟦X⟧ N.M) (g : Module.End ℂ⟦X⟧ M.M) :
    (TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ (TensorProduct.map f g) =
      TensorProduct.map g f := by
  refine TensorProduct.ext' fun v w => ?_
  change TensorProduct.comm ℂ⟦X⟧ N.M M.M (TensorProduct.map f g
    ((TensorProduct.comm ℂ⟦X⟧ N.M M.M).symm (v ⊗ₜ[ℂ⟦X⟧] w))) = _
  rw [TensorProduct.comm_symm_tmul, TensorProduct.map_tmul, TensorProduct.comm_tmul,
    TensorProduct.map_tmul]

/-- The action of `E i` on the tensor product of two weight representations through the
opposite of the coproduct at `q⁻¹`, `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`. -/
def tensorEInvOp (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.E i) 1 + TensorProduct.map (M.K (-α i)) (N.E i)

/-- The action of `F i` on the tensor product of two weight representations through the
opposite of the coproduct at `q⁻¹`, `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`. -/
def tensorFInvOp (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.F i) (N.K (α i)) + TensorProduct.map 1 (N.F i)

/-- The flip carries the operators `H x` of `N ⊗ M` to those of `M ⊗ N`. -/
theorem comm_conj_tensorH (x : 𝔥) :
    (TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ (tensorH N M x) = tensorH M N x := by
  rw [tensorH_apply, map_add, comm_conj_map, comm_conj_map, add_comm]
  rfl

/-- The flip carries the operators `K μ` of `N ⊗ M` to those of `M ⊗ N`. -/
theorem comm_conj_tensorK (μ : Module.Dual ℂ 𝔥) :
    (TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ (tensorK N M μ) = tensorK M N μ := by
  rw [tensorK, comm_conj_map]
  rfl

/-- The flip carries the operators `E i` of the coproduct at `q⁻¹` on `N ⊗ M` to those of its
opposite on `M ⊗ N`. -/
theorem comm_conj_tensorEInv (i : ι) :
    (TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ (tensorEInv N M i) =
      tensorEInvOp M N i := by
  rw [tensorEInv, map_add, comm_conj_map, comm_conj_map, add_comm]
  rfl

/-- The flip carries the operators `F i` of the coproduct at `q⁻¹` on `N ⊗ M` to those of its
opposite on `M ⊗ N`. -/
theorem comm_conj_tensorFInv (i : ι) :
    (TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ (tensorFInv N M i) =
      tensorFInvOp M N i := by
  rw [tensorFInv, map_add, comm_conj_map, comm_conj_map, add_comm]
  rfl

/-- The operators of the opposite of the coproduct at `q⁻¹` satisfy
`[H x, E i] = α i x • E i`. -/
theorem tensorH_mul_tensorEInvOp (x : 𝔥) (i : ι) :
    tensorH M N x * tensorEInvOp M N i - tensorEInvOp M N i * tensorH M N x =
      C (α i x) • tensorEInvOp M N i := by
  rw [← comm_conj_tensorH, ← comm_conj_tensorEInv, ← map_mul, ← map_mul, ← map_sub,
    tensorH_mul_tensorEInv, map_smul]

/-- The operators of the opposite of the coproduct at `q⁻¹` satisfy
`[H x, F i] = -α i x • F i`. -/
theorem tensorH_mul_tensorFInvOp (x : 𝔥) (i : ι) :
    tensorH M N x * tensorFInvOp M N i - tensorFInvOp M N i * tensorH M N x =
      -(C (α i x) • tensorFInvOp M N i) := by
  rw [← comm_conj_tensorH, ← comm_conj_tensorFInv, ← map_mul, ← map_mul, ← map_sub,
    tensorH_mul_tensorFInv, map_neg, map_smul]

/-- The operators of the opposite of the coproduct at `q⁻¹` satisfy
`(q_i - q_i⁻¹) • [E i, F j] = δ_ij (K_i ⊗ K_i - K_i⁻¹ ⊗ K_i⁻¹)`. -/
theorem tensorEInvOp_mul_tensorFInvOp (i j : ι) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (tensorEInvOp M N i * tensorFInvOp M N j - tensorFInvOp M N j * tensorEInvOp M N i) =
      if i = j then tensorK M N (α i) - tensorK M N (-α i) else 0 := by
  rw [← comm_conj_tensorEInv, ← comm_conj_tensorFInv, ← map_mul, ← map_mul, ← map_sub,
    ← map_smul, tensorEInv_mul_tensorFInv]
  split_ifs
  · rw [map_sub, comm_conj_tensorK, comm_conj_tensorK]
  · rw [map_zero]

/-- The operators `E i` of the opposite of the coproduct at `q⁻¹` satisfy the quantum Serre
relations. -/
theorem qSerre_tensorEInvOp (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (tensorEInvOp M N i) (tensorEInvOp M N j) =
      0 := by
  have h := map_qSerre ((TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ :
      Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M))
    (hadicPow (B (α i) (α i) / 2)) n (tensorEInv N M i) (tensorEInv N M j)
  rw [qSerre_tensorEInv N M i j hij n hn, map_zero] at h
  rw [← comm_conj_tensorEInv, ← comm_conj_tensorEInv]
  exact h.symm

/-- The operators `F i` of the opposite of the coproduct at `q⁻¹` satisfy the quantum Serre
relations. -/
theorem qSerre_tensorFInvOp (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (tensorFInvOp M N i) (tensorFInvOp M N j) =
      0 := by
  have h := map_qSerre ((TensorProduct.comm ℂ⟦X⟧ N.M M.M).conjAlgEquiv ℂ⟦X⟧ :
      Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M))
    (hadicPow (B (α i) (α i) / 2)) n (tensorFInv N M i) (tensorFInv N M j)
  rw [qSerre_tensorFInv N M i j hij n hn, map_zero] at h
  rw [← comm_conj_tensorFInv, ← comm_conj_tensorFInv]
  exact h.symm

end Flip

end HadicWeightRep

end QuantumGroup
