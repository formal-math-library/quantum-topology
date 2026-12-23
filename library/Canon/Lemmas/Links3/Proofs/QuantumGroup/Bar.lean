import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.QuantumGroup.Bar
import Canon.QuantumGroup.UqBar

/-!
# The bar involution of a quantum group

For every root datum the bar involution `Canon.QuantumGroup.bar` corresponds to the official bar
involution `QuantumGroup.Uq.barInvolution` under the isomorphism of the quantum groups that keeps
the generators.

## Main result

* `Published3.Links.RootDatum.quantumGroupEquiv_bar`
-/

namespace Published3.Links.RootDatum

open QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The isomorphism of the quantum groups over `ℚ(q)` carries the bar involution to the official
one. -/
theorem quantumGroupEquiv_bar (x : Canon.QuantumGroup R Canon.qVar) :
    quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.bar x) =
      Uq.barInvolution (latticeDatum R) (quantumGroupEquiv R Canon.qVar x) := by
  let e : Canon.QuantumGroup R Canon.qVar ≃ₐ[RatFunc ℚ]
    Uq (RatFunc ℚ) Udot.indeterminate (latticeDatum R) := quantumGroupEquiv R Canon.qVar
  let ψ : Uq (RatFunc ℚ) Udot.indeterminate (latticeDatum R) →+*
      Uq (RatFunc ℚ) Udot.indeterminate (latticeDatum R) :=
    e.toRingEquiv.toRingHom.comp (Canon.QuantumGroup.bar.comp e.symm.toRingEquiv.toRingHom)
  have hψ : ∀ y, ψ y = e (Canon.QuantumGroup.bar (e.symm y)) := fun _ => rfl
  have hE : ∀ i, e.symm (Uq.E (RatFunc ℚ) Udot.indeterminate (latticeDatum R) i) =
      Canon.QuantumGroup.E i := fun i => e.symm_apply_eq.2 (quantumGroupEquiv_E R _ i).symm
  have hF : ∀ i, e.symm (Uq.F (RatFunc ℚ) Udot.indeterminate (latticeDatum R) i) =
      Canon.QuantumGroup.F i := fun i => e.symm_apply_eq.2 (quantumGroupEquiv_F R _ i).symm
  have hK : ∀ γ, e.symm (Uq.K (RatFunc ℚ) Udot.indeterminate (latticeDatum R) γ) =
      Canon.QuantumGroup.K γ := fun γ => e.symm_apply_eq.2 (quantumGroupEquiv_K R _ γ).symm
  have h : ψ = Uq.barInvolution (latticeDatum R) := by
    refine (Uq.existsUnique_bar (latticeDatum R)).unique ⟨fun y => ?_, fun f y => ?_, fun i => ?_,
      fun i => ?_, fun γ => ?_⟩ (Uq.existsUnique_bar (latticeDatum R)).choose_spec.1
    · rw [hψ, hψ, e.symm_apply_apply, Canon.QuantumGroup.bar_bar, e.apply_symm_apply]
    · rw [hψ, hψ, map_smul, Canon.QuantumGroup.bar_smul, map_smul]
      rfl
    · rw [hψ, hE, Canon.QuantumGroup.bar_E]
      exact quantumGroupEquiv_E R _ i
    · rw [hψ, hF, Canon.QuantumGroup.bar_F]
      exact quantumGroupEquiv_F R _ i
    · rw [hψ, hK, Canon.QuantumGroup.bar_K]
      exact quantumGroupEquiv_K R _ (-γ)
  have h' := DFunLike.congr_fun h (e x)
  rwa [hψ, e.symm_apply_apply] at h'

end Published3.Links.RootDatum
