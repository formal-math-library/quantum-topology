/-
The quantum moment map of a ribbon Hopf algebra with L-operators whose Rosso map is a bijection.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.AdjointMap
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart

/-!
# The quantum moment map by L-operators

For a ribbon Hopf algebra with L-operators let Rosso's map be a bijection from `O` to `U'`.  Then
there is a quantum moment map `μ : U' → D_q(U)` that takes every matrix over `U'` with the values
`(ρ_W ⊗ id)(R₂₁ R)` to `ν² B A⁻¹ B⁻¹ A` (`Hopf.RibbonCompletion.exists_momentMap`).
-/

universe u v

open TensorProduct FurtherTheory

namespace Hopf.RibbonCompletion

/-- **The quantum moment map takes `(ρ_W ⊗ id)(R₂₁ R)` to the moment matrix.** -/
theorem exists_momentMap {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {𝓡 : RibbonCompletion k U} [h : 𝓡.LOperators]
    {e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k U).1}
    (he : ∀ V hV ω, (e (𝓡.coefficient V hV ω) : U) = entry U ω (𝓡.monodromy V hV)) :
    ∃ μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble,
      IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
        𝓡.EllipticDouble.2.1 μ ∧
      ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
        (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
          μ.toLinearMap.lTensor _ t =
            𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW) := by
  let v := (locallyFinitePart k U).1.val.toLinearMap
  have hm : ∀ W hW, (v ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) =
      𝓡.monodromy W hW := fun W hW => lid_rTensor_ext fun φ =>
    (lid_rTensor_canonicalElement 𝓡 (v ∘ₗ e.toLinearMap) W hW φ).trans (he W hW φ)
  have hR : 𝓡.IsRossoMap (v ∘ₗ e.toLinearMap) := fun V W hV hW => by
    rw [hm, monodromy, map_mul, ← rMatrixSwap_eq, ← rMatrix_eq]
  obtain ⟨μ, hμ, hf⟩ := EllipticAction.exists_isQuantumMomentMap h.hasEnoughModules hR
    (δ := (locallyFinitePart k U).2.1) (ad := (locallyFinitePart k U).2.2)
    (CoidealSubalgebra.map_coact CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite)
    fun _ _ => rfl
  refine ⟨μ, hμ, fun W hW t ht => ?_⟩
  have hv : Function.Injective (v.lTensor (Module.End k W.V)) :=
    Module.Flat.lTensor_preserves_injective_linearMap v Subtype.val_injective
  have ht' : t = e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW) :=
    hv (ht.trans ((hm W hW).symm.trans (LinearMap.lTensor_comp_apply _ _ _ _)))
  rw [ht', ← LinearMap.lTensor_comp_apply]
  exact (hf μ).1 rfl W hW

end Hopf.RibbonCompletion
