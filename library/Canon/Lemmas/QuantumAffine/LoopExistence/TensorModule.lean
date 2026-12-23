import Canon.Hopf.Representation
import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# The module of a tensor action

An action of the quantum affine algebra on `V ⊗ W` with the coproduct on the Drinfeld–Jimbo
generators is a tensor product of the type one modules `V` and `W`.

## Main statements

* `QuantumGroup.QuantumAffine.IsTensorAction.exists_isTensorProduct`.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **A tensor action gives a tensor product.** -/
theorem IsTensorAction.exists_isTensorProduct {V W : TypeOneModule C q}
    {ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I} {j : I}
    (H : IsTensorAction C q ρ l j) : ∃ T, IsTensorProduct C q V W T := by
  have hfin : Module.Finite ℂ (RepModule ρ) := inferInstanceAs (Module.Finite ℂ (V ⊗[ℂ] W))
  have hs : ∀ u v w, u • RepModule.of ρ (v ⊗ₜ[ℂ] w) = RepModule.of ρ (ρ u (v ⊗ₜ[ℂ] w)) :=
    fun _ _ _ => rfl
  have hweight : ∀ (y y' : I → ℤ), ∀ v ∈ weightSpace C q V y, ∀ w ∈ weightSpace C q W y',
      RepModule.of ρ (v ⊗ₜ[ℂ] w) ∈ weightSpace C q (RepModule ρ) (y + y') :=
    fun y y' v hv w hw i => by
      rw [hs, H.kk]
      show RepModule.of ρ ((k C q 1 i • v) ⊗ₜ[ℂ] (k C q 1 i • w)) = _
      rw [hv i, hw i, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add, map_smul]
      rfl
  have htype : IsTypeOne C q (RepModule ρ) := by
    refine ⟨fun t => ?_, Submodule.eq_top_iff'.2 fun t => ?_⟩
    · show RepModule.of ρ (ρ (cHalf C q 1) ((RepModule.of ρ).symm t)) = t
      rw [H.central]
      rfl
    obtain ⟨z, rfl⟩ := (RepModule.of ρ).surjective t
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul v w =>
      have hv : v ∈ ⨆ y, weightSpace C q V y := V.typeOne.2 ▸ Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem y v hv =>
        have hw : w ∈ ⨆ y, weightSpace C q W y := W.typeOne.2 ▸ Submodule.mem_top
        induction hw using Submodule.iSup_induction' with
        | mem y' w hw => exact Submodule.mem_iSup_of_mem _ (hweight y y' v hv w hw)
        | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
      | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  refine ⟨⟨RepModule ρ, htype⟩, l, j, H.path, RepModule.of ρ, fun v w => ?_⟩
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩
  · exact (hs _ v w).trans (congrArg (RepModule.of ρ) (LinearMap.congr_fun (H.xPlus i) (v ⊗ₜ w)))
  · exact (hs _ v w).trans (congrArg (RepModule.of ρ) (LinearMap.congr_fun (H.xMinus i) (v ⊗ₜ w)))
  · exact (hs _ v w).trans (congrArg (RepModule.of ρ) (LinearMap.congr_fun (H.kk s i) (v ⊗ₜ w)))
  · exact (hs _ v w).trans (congrArg (RepModule.of ρ) (LinearMap.congr_fun H.eZero (v ⊗ₜ w)))
  · exact (hs _ v w).trans (congrArg (RepModule.of ρ) (LinearMap.congr_fun H.fZero (v ⊗ₜ w)))

end QuantumGroup.QuantumAffine
