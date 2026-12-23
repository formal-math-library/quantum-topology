/-
The braid group acts on `V^{⊗ n} ⊗ M` by the braidings of neighbouring factors.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantOperators

/-!
# The braid group on the tensor powers

* `Hopf.RibbonCompletion.exists_braidGroup_tensorPower`: the braidings of neighbouring factors make
  the braid group act on `V^{⊗ n} ⊗ M`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U M : Type*} [Field k] [Ring U] [HopfAlgebra k U] [AddCommGroup M] [Module k M]

/-- **The braid group acts on `V^{⊗ n} ⊗ M`**, its generators by the braidings of neighbouring
factors. -/
theorem exists_braidGroup_tensorPower (𝓡 : RibbonCompletion k U) (V : FDRep k U)
    (hV : 𝓡.category V) (n : ℕ) :
    ∃ ρ : Braid.BraidGroup n →* ((tensorPower V n).V ⊗[k] M ≃ₗ[k] (tensorPower V n).V ⊗[k] M),
      ∀ i z, ρ (Braid.BraidGroup.σ i) z = 𝓡.braidOperator M V hV n i z := by
  cases n with
  | zero => exact ⟨1, fun i => i.elim0⟩
  | succ m =>
    let c : (Module.End k (V.V ⊗[k] V.V))ˣ :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm (𝓡.braidingEquiv V V hV hV)
    have hc : c.val = 𝓡.braiding V V hV hV := rfl
    let u (i : Fin m) := EllipticTower.braidUnit (P := fun n => (tensorPower V n).V)
      (powerTower V) c m (M := M) i
    have hu (i : Fin m) : (u i).val = 𝓡.braidOperator M V hV (m + 1) i := by
      change LinearMap.rTensor M (EllipticTower.braidSite (P := fun n => (tensorPower V n).V)
        (powerTower V) m i c.val) = _
      rw [hc, braidSite_powerTower]
      rfl
    refine ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv k _).toMonoidHom.comp
      (Braid.BraidGroup.lift (n := m + 1) u (fun i j h => ?_) fun i j h => ?_), fun i z => ?_⟩
    · exact Units.ext ((EllipticTower.commute_braidSite (P := fun n => (tensorPower V n).V)
        (powerTower V) (m := m) h c.val c.val).map (Module.End.rTensorAlgHom k _ M)).eq
    · refine Units.ext ?_
      simpa [u, EllipticTower.braidUnit] using congrArg (Module.End.rTensorAlgHom k _ M)
        (EllipticTower.braid_braidSite (P := fun n => (tensorPower V n).V) (powerTower V) c.val
          (by rw [hc]; exact braiding_yangBaxter V hV) h.symm)
    · rw [← hu]
      simp [Braid.BraidGroup.lift_σ]

end Hopf.RibbonCompletion
