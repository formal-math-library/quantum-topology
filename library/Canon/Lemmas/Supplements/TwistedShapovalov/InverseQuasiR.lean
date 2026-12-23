/-
The inverse of the quasi-R-matrix on a tensor product of integrable highest weight modules.
-/
import Canon.Lemmas.FurtherNotions.TensorBar.Integrality
import Canon.Lemmas.FurtherNotions.TensorBar.ShapovalovForm
import Canon.Lemmas.QuantumGroup.StandardVector

/-!
# The inverse of the quasi-R-matrix

The quasi-R-matrix `Θ^(ℓ)` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` takes the action of the quantum group through the
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` to the one through `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`,
`E_i ⊗ 1 + K_i ⊗ E_i`.  Its inverse is its bar-conjugate `Θ̄^(ℓ)`, and it takes the standard vectors
formed with the first coproduct to those formed with the second.

## Main results

* `quasiRBar_mul_quasiR`: `Θ̄^(ℓ) Θ^(ℓ) = 1`.
* `quasiR_standardVector`: `Θ^(ℓ)` and the standard vectors.
-/

open scoped TensorProduct

namespace Supplements.TwistedShapovalov

open FurtherNotions.TensorBar QuantumGroup QuantumGroup.IntegrableModule
  QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I)

/-- The bar-conjugate quasi-R-matrix is the inverse of the quasi-R-matrix: `Θ̄^(ℓ) Θ^(ℓ) = 1`. -/
theorem quasiRBar_mul_quasiR : ∀ {l : ℕ} (lam : Fin l → I → ℕ),
    Carrier.quasiRBar C lam * Carrier.quasiR C lam = 1
  | 0, lam => LinearMap.ext fun x => by
    have h := quasiR_apply C lam (piTensorBar C lam x)
    rw [quasiR_eq_one_of_le_one C lam zero_le_one, Module.End.one_apply, piTensorBar_piTensorBar]
      at h
    have h' := congrArg (piTensorBar C lam) h
    rw [piTensorBar_piTensorBar, piTensorBar_piTensorBar] at h'
    rw [quasiR_eq_one_of_le_one C lam zero_le_one, mul_one, Module.End.one_apply, ← h']
  | l + 1, lam => by
    have h : Carrier.quasiR C lam * (Carrier.quasiRBar C lam * Carrier.quasiR C lam) =
        Carrier.quasiR C lam := by
      refine eq_quasiR_of_mul_piTensorFBar C lam _ (fun i => ?_) (fun i => ?_) fun x => ?_
      · exact (quasiR_commute_map_opK C lam i).mul_left
          ((quasiRBar_commute_map_opK C lam i).mul_left (quasiR_commute_map_opK C lam i))
      · rw [mul_assoc, mul_assoc, quasiR_mul_piTensorFBar, ← mul_assoc (Carrier.quasiRBar C lam),
          quasiRBar_mul_piTensorF, mul_assoc (piTensorFBar C lam i), ← mul_assoc,
          quasiR_mul_piTensorFBar, mul_assoc]
      · have ih := LinearMap.congr_fun (quasiRBar_mul_quasiR fun m : Fin l => lam m.castSucc) x
        rw [Module.End.mul_apply, Module.End.one_apply] at ih
        rw [Module.End.mul_apply, Module.End.mul_apply, quasiR_snocTensor_vector,
          quasiRBar_snocTensor_vector, ih, quasiR_snocTensor_vector]
    exact (isUnit_quasiR C lam).mul_left_cancel (h.trans (mul_one _).symm)

/-- The quasi-R-matrix is the inverse of its bar-conjugate: `Θ^(ℓ) Θ̄^(ℓ) = 1`. -/
theorem quasiR_mul_quasiRBar {l : ℕ} (lam : Fin l → I → ℕ) :
    Carrier.quasiR C lam * Carrier.quasiRBar C lam = 1 :=
  (isUnit_quasiR C lam).mul_right_cancel (by rw [mul_assoc, quasiRBar_mul_quasiR, mul_one, one_mul])

/-- The quasi-R-matrix takes the standard vectors formed with the coproduct `F_i ⊗ K_i + 1 ⊗ F_i` to
those formed with `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, for black strands that apply `F_i`. -/
theorem quasiR_piTensorBar_standardFold : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (n : ℕ) (i : Fin n → I)
    (κ : Fin l → ℕ), Monotone κ →
    Carrier.quasiR C lam (piTensorBar C lam (standardFold C lam n i κ)) = standardFold C lam n i κ
  | l, lam, 0, i, κ, _ => by
    rw [standardFold_zero, piTensorBar_tprod_vector]
    exact quasiR_tprod_of_vector C lam _ fun _ _ => rfl
  | l, lam, n + 1, i, κ, hκ => by
    by_cases h : ∀ m, κ m ≤ n
    · have h1 : Finset.card {m : Fin l | κ m ≤ n} = l := by
        rw [Finset.filter_true_of_mem fun m _ => h m, Finset.card_univ, Fintype.card_fin]
      have h2 := LinearMap.congr_fun (quasiR_mul_piTensorFBar C lam (i (Fin.last n)))
        (piTensorBar C lam (standardFold C lam n (fun a => i a.castSucc) κ))
      rw [Module.End.mul_apply, Module.End.mul_apply,
        quasiR_piTensorBar_standardFold lam n (fun a => i a.castSucc) κ hκ] at h2
      rw [standardFold_succ, h1, lowerGen_eq_piTensorF C lam le_rfl, piTensorBar_piTensorF, h2]
    · push Not at h
      obtain ⟨m, hm⟩ := h
      match l, lam, κ, hκ, m, hm with
      | l + 1, lam, κ, hκ, m, hm =>
        rw [standardFold_snoc C lam (n + 1) i κ (hm.trans_le (hκ (Fin.le_last m))),
          piTensorBar_snocTensor, bar_vector, quasiR_snocTensor_vector,
          quasiR_piTensorBar_standardFold (fun m => lam m.castSucc) (n + 1) i
            (fun m => κ m.castSucc) fun a b hab => hκ (Fin.castSucc_le_castSucc_iff.2 hab)]

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The quasi-R-matrix takes the standard vectors formed with the coproduct `F_i ⊗ K_i + 1 ⊗ F_i` to
those formed with `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem quasiR_standardVector {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    quasiR W lam hlam (standardVector W lam hlam s (bar := true)) =
      standardVector W lam hlam s := by
  rw [← tensorBar_standardVector]
  exact quasiR_piTensorBar_standardFold C (fun m => labels W (lam m)) _ s.seq _
    fun a b hab => s.kappa.monotone hab

end Supplements.TwistedShapovalov
