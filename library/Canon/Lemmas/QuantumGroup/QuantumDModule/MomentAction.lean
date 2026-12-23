/-
The action of the locally finite part on a tensor product, written out.
-/
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# The action of the locally finite part on a tensor product

## Main results

* `Hopf.RibbonCompletion.eq_momentAction_iff`: the action of `x` on `Z ⊗ M`, for any way to write
  the coproduct of `x`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U M : Type*} [Field k] [Ring U] [HopfAlgebra k U] [AddCommGroup M] [Module k M]

/-- The action `Hopf.RibbonCompletion.momentAction` of the locally finite part `U'` on `Z ⊗ M` is
the only one for which `x` takes `z ⊗ m` to the sum of the `aᵢ z ⊗ bᵢ m`, whenever
`Δ(x) = ∑ aᵢ ⊗ bᵢ` with `bᵢ` in `U'`. -/
theorem eq_momentAction_iff (σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M) (Z : FDRep k U)
    (τ : (locallyFinitePart k U).1 →ₐ[k] Module.End k (Z.V ⊗[k] M)) :
    τ = momentAction σ Z ↔ ∀ (x : (locallyFinitePart k U).1) (n : ℕ) (a : Fin n → U)
      (b : Fin n → (locallyFinitePart k U).1),
      Coalgebra.comul (x : U) = ∑ i, a i ⊗ₜ[k] (b i : U) →
        ∀ (z : Z.V) (m : M), τ x (z ⊗ₜ m) = ∑ i, Z.ρ (a i) z ⊗ₜ[k] σ (b i) m := by
  have hco (x : (locallyFinitePart k U).1) : (locallyFinitePart k U).1.val.toLinearMap.lTensor U
      ((locallyFinitePart k U).2.1.coact x) = Coalgebra.comul (x : U) :=
    FurtherTheory.CoidealSubalgebra.map_coact
      FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite x
  have hval {x : (locallyFinitePart k U).1} {n : ℕ} {a : Fin n → U}
      {b : Fin n → (locallyFinitePart k U).1}
      (h : (locallyFinitePart k U).2.1.coact x = ∑ i, a i ⊗ₜ[k] b i) (z : Z.V) (m : M) :
      momentAction σ Z x (z ⊗ₜ m) = ∑ i, Z.ρ (a i) z ⊗ₜ[k] σ (b i) m := by
    simp [momentAction, h, Module.endTensorEndAlgHom_apply]
  refine ⟨?_, fun h => AlgHom.ext fun x => TensorProduct.ext' fun z m => ?_⟩
  · rintro rfl x n a b h z m
    refine hval (Module.Flat.lTensor_preserves_injective_linearMap (M := U)
      (locallyFinitePart k U).1.val.toLinearMap Subtype.val_injective ?_) z m
    rw [hco, h]
    simp
  · obtain ⟨n, a, b, e⟩ := exists_sum_tmul_eq ((locallyFinitePart k U).2.1.coact x)
    rw [hval e, h x n a b]
    rw [← hco, e]
    simp

end Hopf.RibbonCompletion
