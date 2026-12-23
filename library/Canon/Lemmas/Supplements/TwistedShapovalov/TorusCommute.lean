/-
The quasi-R-matrix commutes with the torus of the quantum group.
-/
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.LatticeShapovalov

/-!
# The quasi-R-matrix and the torus

On a tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of integrable highest weight modules for a weight lattice
on `P` the elements `K_h = q ^ h`, `h` in `P*`, of the quantum group act by `K_h ⊗ ⋯ ⊗ K_h`.  The
quasi-R-matrix `Θ^(ℓ)` commutes with these operators (`quasiR_commute_map_lsmul_K`), since it is the
only operator with `Θ F_i = F_i Θ` for the two coproducts that extends `Θ^(ℓ-1)`.
-/

open scoped TensorProduct

namespace Supplements.TwistedShapovalov

open FurtherNotions.TensorBar QuantumGroup QuantumGroup.IntegrableModule
  QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- A factor-wise operator `g` with `g_m F_i = a F_i g_m` that commutes with `K_i` passes `F_i`,
through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, with the factor `a`. -/
theorem map_mul_piTensorFBar
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (a : RatFunc ℚ)
    (i : I) (hF : ∀ m, g m * opF C (lam m) i = a • (opF C (lam m) i * g m))
    (hK : ∀ m, Commute (g m) (opK C (lam m) i)) :
    (PiTensorProduct.map g : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * piTensorFBar C lam i =
      a • (piTensorFBar C lam i * PiTensorProduct.map g) := by
  rw [piTensorFBar, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  set f : ∀ m' : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m')) :=
    fun m' => if m' < m then 1 else if m' = m then opF C (lam m') i else opK C (lam m') i with hf
  have h : (fun m' => g m' * f m') =
      Function.update (fun m' => f m' * g m') m (a • (f m * g m)) := funext fun m' => by
    rcases lt_trichotomy m' m with h | rfl | h
    · rw [Function.update_of_ne h.ne, hf]
      simp only [if_pos h, mul_one, one_mul]
    · rw [Function.update_self, hf]
      simp only [lt_irrefl, if_false, if_true, hF]
    · rw [Function.update_of_ne h.ne', hf]
      simp only [if_neg h.not_gt, if_neg h.ne', (hK m').eq]
  rw [h, PiTensorProduct.map_update_smul, Function.update_eq_self]

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (μ : Λ)

/-- The quasi-R-matrix commutes with `K_μ ⊗ ⋯ ⊗ K_μ`. -/
theorem quasiR_commute_map_opTorus : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (wt : Fin l → Λ →+ ℤ),
    (∀ m i, wt m (R.root i) = (C.d i : ℤ) * lam m i) →
    Commute (Carrier.quasiR C lam)
      (PiTensorProduct.map fun m => opTorus C (lam m) R (wt m) μ)
  | 0, lam, wt, _ => by
    rw [quasiR_eq_one_of_le_one C lam zero_le_one]
    exact Commute.one_left _
  | l + 1, lam, wt, hwt => by
    have hinv : ∀ ν : Λ, (PiTensorProduct.map fun m => opTorus C (lam m) R (wt m) ν) *
        (PiTensorProduct.map fun m => opTorus C (lam m) R (wt m) (-ν)) = 1 := fun ν => by
      rw [← PiTensorProduct.map_mul]
      simp only [← opTorus_add, add_neg_cancel, opTorus_zero]
      exact PiTensorProduct.map_one
    have hcomm : ∀ (ν : Λ) i, Commute (PiTensorProduct.map fun m => opTorus C (lam m) R (wt m) ν)
        (PiTensorProduct.map fun m => opK C (lam m) i) := fun ν i => by
      refine (PiTensorProduct.map_mul ..).symm.trans (Eq.trans ?_ (PiTensorProduct.map_mul ..))
      refine congrArg PiTensorProduct.map (funext fun m => ?_)
      rw [← opTorus_root C (lam m) R (hwt m) i, opTorus_mul_opTorus, opTorus_mul_opTorus, add_comm]
    have key : (PiTensorProduct.map fun m => opTorus C (lam m) R (wt m) (-μ)) *
        Carrier.quasiR C lam * (PiTensorProduct.map fun m => opTorus C (lam m) R (wt m) μ) =
          Carrier.quasiR C lam := by
      refine eq_quasiR_of_mul_piTensorFBar C lam _ (fun i => ?_) (fun i => ?_) fun x => ?_
      · exact ((hcomm _ i).mul_left (quasiR_commute_map_opK C lam i)).mul_left (hcomm _ i)
      · have h1 := map_mul_piTensorFBar C lam (fun m => opTorus C (lam m) R (wt m) μ) _ i
          (fun m => opTorus_opF C (lam m) R (wt m) μ i) fun m => by
            rw [← opTorus_root C (lam m) R (hwt m) i, commute_iff_eq, opTorus_mul_opTorus,
              opTorus_mul_opTorus, add_comm]
        have h2 := map_mul_lowerGen C lam (fun m => opTorus C (lam m) R (wt m) (-μ)) _ i (l + 1)
          (fun m _ => opTorus_opF C (lam m) R (wt m) (-μ) i) fun m _ => by
            rw [← opTorus_neg_root C (lam m) R (hwt m) i, commute_iff_eq, opTorus_mul_opTorus,
              opTorus_mul_opTorus, add_comm]
        rw [lowerGen_eq_piTensorF C lam le_rfl] at h2
        rw [mul_assoc, h1, mul_smul_comm, mul_assoc, ← mul_assoc (Carrier.quasiR C lam),
          quasiR_mul_piTensorFBar, mul_assoc, ← mul_assoc, h2, smul_mul_assoc, smul_smul,
          ← zpow_add₀ RatFunc.X_ne_zero, ← map_add, add_neg_cancel, map_zero, zpow_zero, one_smul,
          mul_assoc, mul_assoc]
      · have ih := LinearMap.congr_fun (quasiR_commute_map_opTorus (fun m : Fin l => lam m.castSucc)
          (fun m => wt m.castSucc) fun m => hwt m.castSucc).eq x
        have hx := LinearMap.congr_fun (hinv (-μ)) (PiTensorProduct.snocTensor
          (fun m => IntegrableModule.RootForm C (lam m))
            (Carrier.quasiR C (fun m => lam m.castSucc) x) (vector C (lam (Fin.last l))))
        rw [neg_neg, Module.End.mul_apply, Module.End.one_apply,
          PiTensorProduct.map_snocTensor] at hx
        rw [Module.End.mul_apply, Module.End.mul_apply] at ih ⊢
        rw [PiTensorProduct.map_snocTensor, opTorus_vector, map_smul, map_smul,
          quasiR_snocTensor_vector, ih, ← map_smul, ← opTorus_vector C (lam (Fin.last l)) R]
        exact hx
    rw [commute_iff_eq]
    conv_rhs => rw [← key, ← mul_assoc, ← mul_assoc, hinv, one_mul]

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The quasi-R-matrix commutes with `K_h ⊗ ⋯ ⊗ K_h`, for every `h` in `P*`. -/
theorem quasiR_commute_map_lsmul_K (h : P →+ ℤ) : Commute (quasiR W lam hlam)
    (PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h)) := by
  have e : (fun m => Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h)) =
      fun m => opTorus C (labels W (lam m)) W.torusDatum (AddMonoidHom.eval (lam m)) h :=
    funext fun m => LinearMap.ext fun x => uq_K_smul_eq_opTorus W (lam m) (hlam m) h x
  rw [e]
  exact quasiR_commute_map_opTorus C W.torusDatum h (fun m => labels W (lam m))
    (fun m => AddMonoidHom.eval (lam m)) fun m i => eval_torus_root W (lam m) (hlam m) i

/-- In the factor-wise form `K_h ⊗ ⋯ ⊗ K_h` moves to the second variable as its inverse. -/
theorem piTensorShapovalov_map_lsmul_K (h : P →+ ℤ)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (PiTensorProduct.map (fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h)) x) y =
      piTensorShapovalov W lam hlam x (PiTensorProduct.map (fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-h))) y) := by
  exact piTensorShapovalovFlip_map C (fun m => labels W (lam m))
    (fun m => Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h))
    (fun m => Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-h)))
    (fun m => shapovalov_uq_K_smul W (lam m) (hlam m) h) y x

end Supplements.TwistedShapovalov
