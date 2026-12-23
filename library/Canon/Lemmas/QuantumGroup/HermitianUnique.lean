/-
Uniqueness of Hermitian forms on tensor products of integrable highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTensor

/-!
# Hermitian forms on a tensor product are determined on the tensors ending in `v_λ`

Let `B` be a form on `V(λ₁) ⊗ ⋯ ⊗ V(λ_{l+1})`, additive in both variables and linear in the
first one, in which the generators of the quantum group can be moved from the second variable
to the first one as `K_i ↦ K_i⁻¹`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i` and `F_i ↦ q_i⁻¹ K_i E_i`.  If `B`
vanishes on the pairs of tensors `x ⊗ v`, `y ⊗ v` with the highest weight vector `v` of the last
factor, then `B = 0`: these tensors span a subspace that is stable under the `E_i` and the `K_i`
and generates the tensor product under the `F_i`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.eq_top_of_vector_mem_of_opF_mem`: the module `V(λ)` is
generated
  by its highest weight vector under the `F_i`.
* `QuantumGroup.IntegrableModule.RootForm.eq_zero_of_hermitian_of_snocTensor_vector`: the vanishing
  statement above.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- A subspace of `V(λ)` that contains the highest weight vector and is stable under the `F_i`
is the whole space. -/
theorem eq_top_of_vector_mem_of_opF_mem (n : I → ℕ)
    (W : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n)) (hv : vector C n ∈ W)
    (hF : ∀ i, ∀ x ∈ W, opF C n i x ∈ W) : W = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  refine LusztigAlgebraB.induction_on C (P := fun P => P • vector C n ∈ W) P fun a => ?_
  refine LusztigFree.induction_word (P := fun a => LusztigAlgebraB.mk C a • vector C n ∈ W)
    (fun w => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) a
  · induction w with
    | nil =>
      rw [LusztigFree.word_nil, map_one, one_smul]
      exact hv
    | cons j w ih =>
      rw [LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι, ← opF_smul_vector]
      exact hF j _ ih
  · rw [map_add, add_smul]
    exact W.add_mem hx hy
  · rw [map_smul, smul_assoc]
    exact W.smul_mem c hx

section Unique

variable {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- Every tensor is a sum of tensors `x ⊗ u` with `u` in the last factor. -/
theorem induction_snocTensor
    {P : (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) → Prop}
    (hs : ∀ (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
      (u : IntegrableModule.RootForm C (lam (Fin.last l))),
      P (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x u))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (z : ⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) : P z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have h := PiTensorProduct.snocTensor_tprod (R := RatFunc ℚ)
      (fun m => IntegrableModule.RootForm C (lam m)) (Fin.init f) (f (Fin.last l))
    rw [Fin.snoc_init_self] at h
    rw [← h, ← map_smul]
    exact hs _ _
  | add x y hx hy => exact hadd x y hx hy

/-- A form on `V(λ₁) ⊗ ⋯ ⊗ V(λ_{l+1})`, linear in the first variable and semilinear in the
second, that is Hermitian for the antiautomorphism `τ` of the quantum group with
`τ(K_i) = K_i⁻¹`, `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i` and `τ(F_i) = q_i⁻¹ K_i E_i`, and that vanishes on
the pairs `x ⊗ v`, `y ⊗ v` with the highest weight vector `v` of the last factor, is zero. -/
theorem eq_zero_of_hermitian_of_snocTensor_vector {σ : RatFunc ℚ →+* RatFunc ℚ}
    (B : (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₛₗ[σ] RatFunc ℚ)
    (hK : ∀ i x y, B x (PiTensorProduct.map (fun m => opK C (lam m) i) y) =
      B (PiTensorProduct.map (fun m => opKInv C (lam m) i) x) y)
    (hE : ∀ i x y, B x (Carrier.piTensorE C lam i y) =
      B (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opKInv C (lam m) i) (Carrier.piTensorF C lam i x)) y)
    (hF : ∀ i x y, B x (Carrier.piTensorF C lam i y) =
      B (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opK C (lam m) i) (Carrier.piTensorE C lam i x)) y)
    (h0 : ∀ x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc),
      B (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y
          (vector C (lam (Fin.last l)))) = 0) :
    B = 0 := by
  -- the operators `K_i` and `K_i⁻¹` on the tensor product and on the first `l` factors
  have hKK : ∀ i z, PiTensorProduct.map (fun m => opK C (lam m) i)
      (PiTensorProduct.map (fun m => opKInv C (lam m) i) z) = z := fun i z =>
    LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).1 z
  have hKK' : ∀ i z, PiTensorProduct.map (fun m => opKInv C (lam m) i)
      (PiTensorProduct.map (fun m => opK C (lam m) i) z) = z := fun i z =>
    LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).2 z
  have hkk : ∀ i (z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)),
      PiTensorProduct.map (fun m : Fin l => opKInv C (lam m.castSucc) i)
        (PiTensorProduct.map (fun m : Fin l => opK C (lam m.castSucc) i) z) = z := fun i z =>
    LinearMap.congr_fun (map_opK_mul_map_opKInv C (fun m : Fin l => lam m.castSucc) i).2 z
  -- moving `K_i` from the first variable to the second
  have hK' : ∀ i x y, B (PiTensorProduct.map (fun m => opK C (lam m) i) x) y =
      B x (PiTensorProduct.map (fun m => opKInv C (lam m) i) y) := fun i x y => by
    have h := hK i (PiTensorProduct.map (fun m => opK C (lam m) i) x)
      (PiTensorProduct.map (fun m => opKInv C (lam m) i) y)
    rw [hKK, hKK'] at h
    exact h
  -- moving `F_i` from the first variable to the second
  have hF' : ∀ i x y, B (Carrier.piTensorF C lam i x) y =
      (RatFunc.X : RatFunc ℚ) ^ C.d i *
        B x (Carrier.piTensorE C lam i (PiTensorProduct.map (fun m => opKInv C (lam m) i) y)) :=
    fun i x y => by
      rw [hE, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hK, hKK, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_mul]
  -- `x ⊗ K_i⁻¹ u = K_i⁻¹ (K_i x ⊗ u)`
  have hsK : ∀ i (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
      (u : IntegrableModule.RootForm C (lam (Fin.last l))),
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (opKInv C (lam (Fin.last l)) i u) =
        PiTensorProduct.map (fun m => opKInv C (lam m) i)
          (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
            (PiTensorProduct.map (fun m : Fin l => opK C (lam m.castSucc) i) x) u) :=
    fun i x u => by rw [PiTensorProduct.map_snocTensor, hkk]
  -- `x ⊗ F_i u = F_i (x ⊗ u) - F_i x ⊗ K_i⁻¹ u`
  have hsF : ∀ i (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
      (u : IntegrableModule.RootForm C (lam (Fin.last l))),
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (opF C (lam (Fin.last l)) i u) =
        Carrier.piTensorF C lam i
            (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x u) -
          PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
            (Carrier.piTensorF C (fun m => lam m.castSucc) i x) (opKInv C (lam (Fin.last l)) i u) :=
    fun i x u => by rw [piTensorF_snocTensor, add_sub_cancel_left]
  -- first step: the vectors `u` with `B (x ⊗ u) (y ⊗ v) = 0` for all `x`, `y`
  let W : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C (lam (Fin.last l))) :=
    { carrier := {u | ∀ x y, B (PiTensorProduct.snocTensor
        (fun m => IntegrableModule.RootForm C (lam m)) x u) (PiTensorProduct.snocTensor
        (fun m => IntegrableModule.RootForm C (lam m)) y (vector C (lam (Fin.last l)))) = 0}
      add_mem' := fun {a b} ha hb x y => by
        rw [map_add, map_add, LinearMap.add_apply, ha x y, hb x y, add_zero]
      zero_mem' := fun x y => by rw [map_zero, map_zero, LinearMap.zero_apply]
      smul_mem' := fun c a ha x y => by
        rw [map_smul, map_smul, LinearMap.smul_apply, ha x y, smul_zero] }
  have hWK : ∀ i, ∀ u ∈ W, opKInv C (lam (Fin.last l)) i u ∈ W := fun i u hu x y => by
    rw [hsK, ← hK, PiTensorProduct.map_snocTensor, opK_vector, map_smul, map_smulₛₗ, hu,
      smul_zero]
  have hW : W = ⊤ := by
    refine eq_top_of_vector_mem_of_opF_mem C _ W h0 fun i u hu x y => ?_
    rw [hsF, map_sub, LinearMap.sub_apply, hWK i u hu, sub_zero, hF',
      PiTensorProduct.map_snocTensor, opKInv_vector, map_smul, map_smul, map_smulₛₗ,
      piTensorE_snocTensor, opE_vector, map_zero, add_zero, hu, smul_zero, mul_zero]
  have h1 : ∀ z y, B z (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y
      (vector C (lam (Fin.last l)))) = 0 := fun z y => by
    refine induction_snocTensor C lam (P := fun z => B z _ = 0) (fun x u => ?_)
      (fun a b ha hb => ?_) z
    · have hu : u ∈ W := by rw [hW]; exact Submodule.mem_top
      exact hu x y
    · rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  -- second step: the vectors `w` with `B z (y ⊗ w) = 0` for all `z`, `y`
  let Z : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C (lam (Fin.last l))) :=
    { carrier := {w | ∀ z y, B z (PiTensorProduct.snocTensor
        (fun m => IntegrableModule.RootForm C (lam m)) y w) = 0}
      add_mem' := fun {a b} ha hb z y => by
        rw [map_add, map_add, ha z y, hb z y, add_zero]
      zero_mem' := fun z y => by rw [map_zero, map_zero]
      smul_mem' := fun c a ha z y => by
        rw [map_smul, map_smulₛₗ, ha z y, smul_zero] }
  have hZK : ∀ i, ∀ w ∈ Z, opKInv C (lam (Fin.last l)) i w ∈ Z := fun i w hw z y => by
    rw [hsK, ← hK', hw]
  have hZ : Z = ⊤ := by
    refine eq_top_of_vector_mem_of_opF_mem C _ Z h1 fun i w hw z y => ?_
    rw [hsF, map_sub, hZK i w hw, sub_zero, hF, hw]
  refine LinearMap.ext fun z => LinearMap.ext fun z' => ?_
  refine induction_snocTensor C lam (P := fun z' => B z z' = 0) (fun y w => ?_)
    (fun a b ha hb => ?_) z'
  · have hw : w ∈ Z := by rw [hZ]; exact Submodule.mem_top
    exact hw z y
  · rw [map_add, ha, hb, add_zero]

end Unique

end IntegrableModule.RootForm

end QuantumGroup
