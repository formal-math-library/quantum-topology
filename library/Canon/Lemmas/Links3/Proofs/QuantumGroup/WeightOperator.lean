/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Homogeneous
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Published3.QuantumGroup.WeightOperator

/-!
# Functions of two weights on a tensor product of modules of type one

`Canon.LusztigSpecialisation.weightScalar` multiplies the tensors of vectors of the weights `μ` and
`ν` by `f μ ν`, on two modules of type one of the quantum group at a value of the parameter.

## Main results

* `Published3.Links.WeightOperator.isTypeOne_iff_isInternal`: the modules of type one are the direct
  sums of their weight spaces.
* `Published3.Links.WeightOperator.weightScalar_eq`: the operator is the official one.
-/

namespace Published3.Links.WeightOperator

open TensorProduct
open Canon (LusztigSpecialisation)
open Canon.LusztigSpecialisation (IsTypeOne weightSpace weightScalar weightScalar_tmul)

/-- The official operator multiplies tensors of vectors of the weights `μ` and `ν` by `f μ ν`. -/
private theorem weightOperator_tmul {R V W ι κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [DecidableEq ι] [DecidableEq κ] {𝒱 : ι → Submodule R V}
    (hV : DirectSum.IsInternal 𝒱) {𝒲 : κ → Submodule R W} (hW : DirectSum.IsInternal 𝒲)
    (f : ι → κ → R) {μ : ι} {ν : κ} (x : 𝒱 μ) (y : 𝒲 ν) :
    weightOperator hV hW f (x ⊗ₜ y) = f μ ν • (x : V) ⊗ₜ[R] (y : W) := by
  set e := TensorProduct.congr (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm ≪≫ₗ
      TensorProduct.directSum R R (fun μ => 𝒱 μ) fun ν => 𝒲 ν
  have h : e (x ⊗ₜ y) = DirectSum.lof R (ι × κ) (fun p => 𝒱 p.1 ⊗[R] 𝒲 p.2) (μ, ν) (x ⊗ₜ y) := by
    refine Eq.trans (congrArg (TensorProduct.directSum R R (fun μ => 𝒱 μ) fun ν => 𝒲 ν)
      (congrArg₂ (· ⊗ₜ ·) ?_ ?_)) (TensorProduct.directSum_lof_tmul_lof ..) <;>
    exact (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof _ _ _).symm
  refine (LinearEquiv.symm_apply_eq e).2 ?_
  rw [map_smul, h, ← map_smul]
  exact (congrArg _ h).trans (DFinsupp.mapRange_single (hf := fun _ => map_zero _))

variable {I : Type*} {D : Canon.CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  [DecidableEq (I → ℤ)]
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- A module is of type one when it is the direct sum of its weight spaces. -/
theorem isTypeOne_iff_isInternal :
    IsTypeOne D ζ V ↔ DirectSum.IsInternal (weightSpace D ζ V) :=
  ⟨fun h => (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨Canon.LusztigSpecialisation.iSupIndep_weightSpace, h⟩, fun h => h.submodule_iSup_eq_top⟩

/-- The operator of a function of two weights is the official one of the weight spaces. -/
theorem weightScalar_eq (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W) (f : (I → ℤ) → (I → ℤ) → k) :
    weightScalar hV hW f =
      weightOperator (isTypeOne_iff_isInternal.1 hV) (isTypeOne_iff_isInternal.1 hW) f := by
  refine TensorProduct.ext' fun v w => ?_
  have hv := (isTypeOne_iff_isInternal.1 hV).submodule_iSup_eq_top ▸ Submodule.mem_top (x := v)
  have hw := (isTypeOne_iff_isInternal.1 hW).submodule_iSup_eq_top ▸ Submodule.mem_top (x := w)
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv =>
    induction hw using Submodule.iSup_induction' with
    | mem ν w hw =>
      exact (weightScalar_tmul hV hW f hv hw).trans
        (weightOperator_tmul _ _ f ⟨v, hv⟩ ⟨w, hw⟩).symm
    | zero => simp only [tmul_zero, map_zero]
    | add w w' _ _ h h' => simp only [tmul_add, map_add, h, h']
  | zero => simp only [zero_tmul, map_zero]
  | add v v' _ _ h h' => simp only [add_tmul, map_add, h, h']

end Published3.Links.WeightOperator
