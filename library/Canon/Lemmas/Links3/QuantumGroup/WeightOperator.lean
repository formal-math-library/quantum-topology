/-
Values of the diagonal operators on the tensor product of two weight modules.
-/
import Canon.Published3.QuantumGroup.WeightOperator

/-!
# Lemmas on the diagonal operators of a tensor product

* `Published3.weightOperator_tmul`: the value of `Published3.weightOperator` on a tensor of weight
  vectors.
* `Published3.tensor_ext_weight`: linear maps on a tensor product that agree on the tensors of
  weight vectors are equal.
-/

namespace Published3

open TensorProduct

variable {R : Type*} [CommRing R] {ι κ : Type*}
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {𝒱 : ι → Submodule R V} {𝒲 : κ → Submodule R W}

/-- On vectors of the weights `μ` and `ν` the operator is multiplication by `f μ ν`. -/
theorem weightOperator_tmul [DecidableEq ι] [DecidableEq κ] (hV : DirectSum.IsInternal 𝒱)
    (hW : DirectSum.IsInternal 𝒲) (f : ι → κ → R) {μ : ι} {ν : κ} {v : V} (hv : v ∈ 𝒱 μ) {w : W} (hw : w ∈ 𝒲 ν) :
    weightOperator hV hW f (v ⊗ₜ w) = f μ ν • v ⊗ₜ[R] w := by
  let e := TensorProduct.congr (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm ≪≫ₗ
    TensorProduct.directSum R R (fun μ => 𝒱 μ) fun ν => 𝒲 ν
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm v =
      DirectSum.lof R ι (fun μ => 𝒱 μ) μ ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr (DirectSum.coeLinearMap_lof 𝒱 μ ⟨v, hv⟩).symm
  have h2 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm w =
      DirectSum.lof R κ (fun ν => 𝒲 ν) ν ⟨w, hw⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr (DirectSum.coeLinearMap_lof 𝒲 ν ⟨w, hw⟩).symm
  have h3 : e (v ⊗ₜ w) = DirectSum.lof R (ι × κ) (fun p => 𝒱 p.1 ⊗[R] 𝒲 p.2) (μ, ν)
      (⟨v, hv⟩ ⊗ₜ ⟨w, hw⟩) := by
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, h1, h2,
      TensorProduct.directSum_lof_tmul_lof]
  change e.symm (DFinsupp.mapRange.linearMap (fun p => f p.1 p.2 • LinearMap.id) (e (v ⊗ₜ w))) = _
  rw [LinearEquiv.symm_apply_eq, map_smul, h3, ← map_smul]
  exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)

/-- A linear map on `V ⊗ W` is determined by its values on the tensors of weight vectors. -/
theorem tensor_ext_weight (hV : ⨆ μ, 𝒱 μ = ⊤) (hW : ⨆ ν, 𝒲 ν = ⊤) {X : Type*} [AddCommGroup X]
    [Module R X] {g g' : V ⊗[R] W →ₗ[R] X}
    (h : ∀ μ ν, ∀ v ∈ 𝒱 μ, ∀ w ∈ 𝒲 ν, g (v ⊗ₜ w) = g' (v ⊗ₜ w)) : g = g' := by
  have h1 : (⨆ μ, 𝒱 μ) ≤ LinearMap.eqLocus (TensorProduct.mk R V W |>.compr₂ g)
      (TensorProduct.mk R V W |>.compr₂ g') := iSup_le fun μ v hv => by
    have h2 : (⨆ ν, 𝒲 ν) ≤ LinearMap.eqLocus (g ∘ₗ TensorProduct.mk R V W v)
        (g' ∘ₗ TensorProduct.mk R V W v) := iSup_le fun ν w hw => h μ ν v hv w hw
    rw [hW] at h2
    exact LinearMap.ext fun w => h2 Submodule.mem_top
  rw [hV] at h1
  exact TensorProduct.ext (LinearMap.ext fun v => h1 Submodule.mem_top)

end Published3
