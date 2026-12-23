import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splitting the last factor off a tensor power

The tensor power on `n + 1` factors is the tensor product of the power on the first `n` factors
with the last one. An endomorphism of two factors acts before or across the cut accordingly.

## Main definitions

* `Canon.tensorSnoc`: the equivalence `M^{⊗n} ⊗ M ≃ M^{⊗(n+1)}`.

## Main results

* `Canon.pairMap_tensorSnoc`: two places among the first `n`.
* `Canon.pairMap_tensorSnoc_last`: the last two places.
* `Canon.map_mulSingle_tensorSnoc`, `Canon.map_mulSingle_tensorSnoc_last`: a single place.
-/

open TensorProduct Function

noncomputable section

namespace Canon

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- `M^{⊗n} ⊗ M` is `M^{⊗(n+1)}`, the single factor being the last. -/
def tensorSnoc (n : ℕ) : (⨂[R] _ : Fin n, M) ⊗[R] M ≃ₗ[R] ⨂[R] _ : Fin (n + 1), M :=
  TensorProduct.congr (LinearEquiv.refl R _)
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1) (R := R) (s := fun _ => M)).symm ≪≫ₗ
    PiTensorProduct.tmulEquiv R M ≪≫ₗ PiTensorProduct.reindex R (fun _ => M) finSumFinEquiv

/-- The value of `tensorSnoc` on pure tensors. -/
@[simp]
theorem tensorSnoc_tmul {n : ℕ} (v : Fin n → M) (x : M) :
    tensorSnoc R M n (PiTensorProduct.tprod R v ⊗ₜ x) = PiTensorProduct.tprod R (Fin.snoc v x) := by
  simp only [tensorSnoc, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, PiTensorProduct.subsingletonEquiv_symm_apply,
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
  refine congrArg _ (funext fun j => ?_)
  induction j using Fin.lastCases with
  | last =>
    rw [show finSumFinEquiv.symm (Fin.last n) = Sum.inr (0 : Fin 1) by
      simp]
    simp
  | cast j =>
    rw [show finSumFinEquiv.symm j.castSucc = Sum.inl j by
      simp]
    simp

/-- Linear maps out of `M^{⊗n} ⊗ M` are determined on pure tensors. -/
theorem tensorSnoc_hom_ext {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (⨂[R] _ : Fin n, M) ⊗[R] M →ₗ[R] N}
    (h : ∀ v x, f (PiTensorProduct.tprod R v ⊗ₜ x) = g (PiTensorProduct.tprod R v ⊗ₜ x)) : f = g :=
  TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun v => LinearMap.ext fun x => h v x))

/-- An endomorphism of two places among the first `n` acts on that part alone. -/
theorem pairMap_tensorSnoc (T : Module.End R (M ⊗[R] M)) {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (tensorSnoc R M n).toLinearMap ∘ₗ (pairMap T h).rTensor M =
      pairMap T ((Fin.castSucc_injective n).ne h) ∘ₗ (tensorSnoc R M n).toLinearMap :=
  tensorSnoc_hom_ext fun v x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, pairMap_tprod,
      tensorSnoc_tmul, Fin.snoc_castSucc]
    induction T (v i ⊗ₜ[R] v j) with
    | zero => simp
    | tmul a b => simp [Fin.snoc_update]
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]

/-- An endomorphism of the last two places acts across the last two cuts. -/
theorem pairMap_tensorSnoc_last (T : Module.End R (M ⊗[R] M)) (n : ℕ)
    (h : (Fin.last n).castSucc ≠ Fin.last (n + 1)) :
    (tensorSnoc R M (n + 1)).toLinearMap ∘ₗ (tensorSnoc R M n).toLinearMap.rTensor M ∘ₗ
        ((TensorProduct.assoc R (⨂[R] _ : Fin n, M) M M).symm.toLinearMap ∘ₗ
          T.lTensor (⨂[R] _ : Fin n, M) ∘ₗ
          (TensorProduct.assoc R (⨂[R] _ : Fin n, M) M M).toLinearMap) =
      pairMap T h ∘ₗ (tensorSnoc R M (n + 1)).toLinearMap ∘ₗ
        (tensorSnoc R M n).toLinearMap.rTensor M := by
  refine TensorProduct.ext_threefold fun w x y => ?_
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← TensorProduct.smul_tmul', map_smul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, tensorSnoc_tmul,
      pairMap_tprod, Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    induction T (x ⊗ₜ[R] y) with
    | zero => simp
    | tmul a b => simp [← Fin.snoc_update, Fin.update_snoc_last]
    | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

/-- An endomorphism of one place among the first `n` acts on that part alone. -/
theorem map_mulSingle_tensorSnoc {n : ℕ} (f : Module.End R M) (i : Fin n) :
    (tensorSnoc R M n).toLinearMap ∘ₗ
        (PiTensorProduct.map (Pi.mulSingle i f : Fin n → Module.End R M)).rTensor M =
      PiTensorProduct.map (Pi.mulSingle i.castSucc f : Fin (n + 1) → Module.End R M) ∘ₗ
        (tensorSnoc R M n).toLinearMap :=
  tensorSnoc_hom_ext fun v x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      PiTensorProduct.map_tprod, tensorSnoc_tmul]
    refine congrArg _ (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [Pi.mulSingle_apply, apply_ite (fun φ : Module.End R M => φ (v j))]

/-- An endomorphism of the last place acts on the last factor. -/
theorem map_mulSingle_tensorSnoc_last {n : ℕ} (f : Module.End R M) :
    (tensorSnoc R M n).toLinearMap ∘ₗ f.lTensor (⨂[R] _ : Fin n, M) =
      PiTensorProduct.map (Pi.mulSingle (Fin.last n) f : Fin (n + 1) → Module.End R M) ∘ₗ
        (tensorSnoc R M n).toLinearMap :=
  tensorSnoc_hom_ext fun v x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      PiTensorProduct.map_tprod, tensorSnoc_tmul]
    refine congrArg _ (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

end Canon

end
