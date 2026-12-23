/-
The actions of the translations and dilations of the plane on Yangians and quantum loop algebras.
-/
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators
import Canon.Lemmas.QuantumGroup.GTL.Action
import Canon.StatementNotions.ShiftAutomorphism

/-!
# The actions of translations and dilations

The translations of the plane act on the Yangian, and its dilations on the quantum loop algebra.
Each action is the only one with its values on the generators.

## Main results

* `StatementNotions.MeromorphicTensor.exists_yangianShift`: the translations.
* `StatementNotions.MeromorphicTensor.exists_loopRotation`: the dilations.
-/

open Finset

namespace StatementNotions.MeromorphicTensor

open QuantumGroup

/-- **The action of the translations on the Yangian** is the only one for which the translation by
`a` takes `y_r` to `∑ (r choose k) a^(r-k) y_k` for `y` one of `ξ_i`, `x^±_i`. -/
theorem exists_yangianShift {I : Type*} (C : CartanDatum I) (ħ : ℂ) :
    ∃ τ : Multiplicative ℂ →* (Yangian C ħ ≃ₐ[ℂ] Yangian C ħ),
      (∀ a, τ (.ofAdd a) = yangianShift C ħ a) ∧
      ∀ τ' : Multiplicative ℂ →* (Yangian C ħ ≃ₐ[ℂ] Yangian C ħ), τ' = τ ↔ ∀ (a : ℂ) i r,
        τ' (.ofAdd a) (Yangian.xi C ħ i r) =
          ∑ k ∈ range (r + 1), (r.choose k * a ^ (r - k)) • Yangian.xi C ħ i k ∧
        ∀ s, τ' (.ofAdd a) (Yangian.x C ħ s i r) =
          ∑ k ∈ range (r + 1), (r.choose k * a ^ (r - k)) • Yangian.x C ħ s i k := by
  refine ⟨⟨⟨fun a => yangianShift C ħ a.toAdd,
      AlgEquiv.ext fun y => DFunLike.congr_fun shiftHom_zero y⟩,
    fun a b => AlgEquiv.ext fun y => (DFunLike.congr_fun (shiftHom_comp a.toAdd b.toAdd) y).symm⟩,
    fun _ => rfl, fun τ' => ⟨?_, fun h => MonoidHom.ext fun a => AlgEquiv.ext fun y => ?_⟩⟩
  · rintro rfl a i r
    exact ⟨shiftHom_xi a i r, fun s => shiftHom_x a s i r⟩
  · exact DFunLike.congr_fun (yangian_hom_ext (f := (τ' a : Yangian C ħ →ₐ[ℂ] Yangian C ħ))
      (g := shiftHom C ħ a.toAdd)
      (fun s i r => ((h a.toAdd i r).2 s).trans (shiftHom_x _ s i r).symm)
      fun i r => (h a.toAdd i r).1.trans (shiftHom_xi _ i r).symm) y

open QuantumAffine in
/-- **The action of the dilations on the quantum loop algebra** is the only one for which the
dilation by `α` takes `Y_k` to `α^k Y_k` for `Y` one of `Ψ^±_i`, `X^±_i`. -/
theorem exists_loopRotation {I : Type} (C : CartanDatum I) {q : ℂˣ}
    (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) :
    ∃ τ : ℂˣ →* (QuantumLoop C q ≃ₐ[ℂ] QuantumLoop C q), (∀ α, τ α = loopRotation C q α) ∧
      ∀ τ' : ℂˣ →* (QuantumLoop C q ≃ₐ[ℂ] QuantumLoop C q), τ' = τ ↔ ∀ (α : ℂˣ) (s : ℤˣ) i,
        (∀ k : ℤ, τ' α (toLoop C q (x C q s i k)) = (α : ℂ) ^ k • toLoop C q (x C q s i k)) ∧
        ∀ n : ℕ, τ' α (toLoop C q (phi C q s i (s * n))) =
          (α : ℂ) ^ (s * n : ℤ) • toLoop C q (phi C q s i (s * n)) := by
  have h0 (α : ℂˣ) {d : ℤ} {w : FreeAlgebra ℂ (Gen I)} (hw : w ∈ homogeneous C q α d) :
      loopRotation C q α (toLoop C q (mk C q w)) = (α : ℂ) ^ d • toLoop C q (mk C q w) := by
    refine (loopRotationHom_toLoop α _).trans ((congrArg (toLoop C q) (lift_mk _ _ w)).trans ?_)
    rw [mem_homogeneous.1 hw, map_smul, Units.val_zpow_eq_zpow_val]
  refine ⟨⟨⟨fun α => loopRotation C q α,
      AlgEquiv.ext fun y => DFunLike.congr_fun loopRotationHom_one y⟩,
    fun α β => AlgEquiv.ext fun y => (DFunLike.congr_fun (loopRotationHom_comp α β) y).symm⟩,
    fun _ => rfl, fun τ' => ⟨?_, fun h => MonoidHom.ext fun α => AlgEquiv.ext fun y => ?_⟩⟩
  · rintro rfl α s i
    exact ⟨fun k => h0 α (freeX_mem s i k), fun n => h0 α (freePhi_mem s i _)⟩
  · let f : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q := τ' α
    let g : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q := loopRotation C q α
    have h1 : f.comp (toLoop C q) = g.comp (toLoop C q) := GTL.algHom_eq_of_phi hq
      (fun s i k => ((h α s i).1 k).trans (h0 α (freeX_mem s i k)).symm)
      (by rw [AlgHom.comp_apply, AlgHom.comp_apply, Loop.toLoop_cHalf, map_one, map_one])
      fun s i n => ((h α s i).2 n).trans (h0 α (freePhi_mem s i _)).symm
    exact DFunLike.congr_fun (loop_hom_ext (f := f) (g := g) (DFunLike.congr_fun h1)) y

end StatementNotions.MeromorphicTensor
