/-
The iterated coproduct of the generators `F` and `K⁻¹` of the unrolled quantum group.
-/
import Canon.Agreement.Hopf.Integral
import Canon.Lemmas.QuantumGroup.Unrolled

/-!
# Iterated coproducts in the unrolled quantum group

In the unrolled quantum group of `sl(2)`, where `Δ(F) = K⁻¹ ⊗ F + F ⊗ 1`, the iterated coproduct of
`K⁻¹` is `K⁻¹ ⊗ ⋯ ⊗ K⁻¹`, and that of `F` is the sum over the places `i` of the tensors with `F` in
the place `i`, with `K⁻¹` before it and `1` after it.
-/

open scoped TensorProduct

noncomputable section

namespace Published3.UnrolledSl2

open QuantumGroup QuantumGroup.UnrolledSl2

variable {k : Type*} [Field k] {q : kˣ}

/-- Appending one leg to a pure tensor. -/
theorem mulEquiv_tprod_tmul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}
    (a : Fin n → M) (b : M) :
    TensorPower.mulEquiv ((PiTensorProduct.tprod R a) ⊗ₜ[R]
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0).symm b) =
      PiTensorProduct.tprod R (Fin.snoc a b : Fin (n + 1) → M) := by
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
    TensorPower.tprod_mul_tprod, Fin.append_right_eq_snoc]

/-- The iterated coproduct of `K⁻¹` is `K⁻¹ ⊗ ⋯ ⊗ K⁻¹`. -/
theorem iterComul_Kinv (n : ℕ) :
    RefAgreement.iterComul k (UnrolledSl2 k q) n Kinv =
      PiTensorProduct.tprod k fun _ => Kinv := by
  induction n with
  | zero =>
    rw [RefAgreement.iterComul, LinearMap.comp_apply, counit_Kinv, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_eq, PiTensorProduct.isEmptyEquiv_apply_tprod]
  | succ n ih =>
    rw [RefAgreement.iterComul, LinearMap.comp_apply, LinearMap.comp_apply, comul_Kinv,
      TensorProduct.map_tmul, ih, LinearEquiv.coe_coe, LinearEquiv.coe_coe, mulEquiv_tprod_tmul]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- The iterated coproduct of `F` is the sum over the places `i` of the tensors with `F` in the
place `i`, with `K⁻¹` in the places before `i` and `1` in the places after `i`. -/
theorem iterComul_F (n : ℕ) :
    RefAgreement.iterComul k (UnrolledSl2 k q) n F =
      ∑ i : Fin n, PiTensorProduct.tprod k fun j =>
        if j < i then Kinv else if j = i then F else 1 := by
  induction n with
  | zero =>
    rw [RefAgreement.iterComul, LinearMap.comp_apply, counit_F, map_zero]
    simp
  | succ n ih =>
    rw [RefAgreement.iterComul, LinearMap.comp_apply, LinearMap.comp_apply, comul_F, map_add,
      TensorProduct.map_tmul, TensorProduct.map_tmul, ih, iterComul_Kinv, map_add,
      TensorProduct.sum_tmul, map_sum, Fin.sum_univ_castSucc]
    simp only [LinearEquiv.coe_coe, mulEquiv_tprod_tmul]
    refine (add_comm _ _).trans (congrArg₂ _ ?_ ?_)
    · refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [(Fin.castSucc_lt_last i).not_gt, (Fin.castSucc_lt_last i).ne']
      · simp
    · refine congrArg _ (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.castSucc_lt_last]

end Published3.UnrolledSl2
