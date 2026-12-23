/-
The action of the Lie algebra on a weight representation of the quantum group at `q = 1`.
-/
import Canon.Lemmas.Published5.ClassicalRep.AtOne
import Canon.QuantumGroup.LusztigRep

/-!
# Weight representations at `q = 1` are modules of the Lie algebra

On an object of `Rep_q(G)` at `q = 1` every `K_μ` is the identity, the `E_i` and `F_i` satisfy the
relations of the Chevalley generators, and with the weights as eigenvalues of the coweights they
give an action of the Lie algebra of `G`.

* `QuantumGroup.LusztigRep.exists_lieHom`: this action.
-/

noncomputable section

namespace QuantumGroup.LusztigRep

attribute [local instance 100] LieRing.ofAssociativeRing

open ReductiveDatum RestrictedUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {D : ReductiveDatum I Λ} (M : LusztigRep D ℂ 1)

/-- At `q = 1` every `K_μ` acts as the identity. -/
theorem K_eq_one (μ : Λ →+ ℤ) : M.ρ (K D.latticeDatum ℂ 1 μ) = 1 :=
  M.linearMap_ext fun x v hv => by
    rw [M.K_apply μ x v hv, one_zpow, Units.val_one, one_smul, Module.End.one_apply]

/-- The coweights act on an object of `Rep_q(G)` through the weights. -/
def coweightAction : (Λ →+ ℤ) →+ Module.End ℂ M.V :=
  AddMonoidHom.mk' (fun μ => M.degreeScale fun x => μ x) fun μ ν => M.linearMap_ext fun x v hv => by
    rw [LinearMap.add_apply, M.degreeScale_of_mem _ hv, M.degreeScale_of_mem _ hv,
      M.degreeScale_of_mem _ hv, AddMonoidHom.add_apply, Int.cast_add, add_smul]

theorem coweightAction_of_mem (μ : Λ →+ ℤ) {x : Λ} {v : M.V} (hv : v ∈ M.weight x) :
    M.coweightAction μ v = (μ x : ℂ) • v :=
  M.degreeScale_of_mem _ hv

/-- An operator that shifts the degree by `a` is an eigenvector for the coweights. -/
theorem lie_coweightAction (μ : Λ →+ ℤ) (a : Λ) (f : Module.End ℂ M.V)
    (hf : ∀ x, ∀ v ∈ M.weight x, f v ∈ M.weight (x + a)) :
    ⁅M.coweightAction μ, f⁆ = (μ a : ℂ) • f :=
  M.linearMap_ext fun x v hv => by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      M.coweightAction_of_mem μ (hf x v hv), M.coweightAction_of_mem μ hv, map_smul, ← sub_smul,
      map_add, Int.cast_add, add_sub_cancel_left, LinearMap.smul_apply]

/-- The action of the Lie algebra on an object of `Rep_q(G)` at `q = 1`. -/
theorem exists_lieHom :
    ∃ σ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M.V,
      (∀ μ, σ (lieAlgebra.h D ℂ μ) = M.coweightAction μ) ∧
      (∀ i, σ (lieAlgebra.e D ℂ i) = M.ρ (E D.latticeDatum ℂ 1 i 1)) ∧
      ∀ i, σ (lieAlgebra.f D ℂ i) = M.ρ (F D.latticeDatum ℂ 1 i 1) := by
  classical
  have C := isChevalleyFamily_one M.K_eq_one
  have hE : ∀ i x, ∀ v ∈ M.weight x, M.ρ (E D.latticeDatum ℂ 1 i 1) v ∈ M.weight (x + D.root i) :=
    fun i x v hv => by simpa using M.E_mem i 1 x v hv
  have hF : ∀ i x, ∀ v ∈ M.weight x, M.ρ (F D.latticeDatum ℂ 1 i 1) v ∈ M.weight (x + -D.root i) :=
    fun i x v hv => by simpa [sub_eq_add_neg] using M.F_mem i 1 x v hv
  refine ⟨lieAlgebra.lift D M.coweightAction (fun i => M.ρ (E D.latticeDatum ℂ 1 i 1))
    (fun i => M.ρ (F D.latticeDatum ℂ 1 i 1)) (fun μ ν => ?_)
    (fun μ i => M.lie_coweightAction μ _ _ (hE i)) (fun μ i => ?_) (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_), fun μ => lieAlgebra.lift_h ..,
    fun i => lieAlgebra.lift_e .., fun i => lieAlgebra.lift_f ..⟩
  · rw [M.lie_coweightAction μ 0 _ fun x v hv => ?_, map_zero, Int.cast_zero, zero_smul]
    rw [add_zero, M.coweightAction_of_mem ν hv]
    exact Submodule.smul_mem _ _ hv
  · rw [M.lie_coweightAction μ _ _ (hF i), map_neg, Int.cast_neg, neg_smul]
  · rw [Ring.lie_def, C.e_mul_f]
    refine M.linearMap_ext fun x v hv => ?_
    rw [M.coweightAction_of_mem _ hv, M.kBinomial_apply i 0 1 x v hv, one_pow, add_zero,
      qBinomialInt_one_unit_one]
  · rw [Ring.lie_def, C.e_mul_f_of_ne i j hij, sub_self]
  · rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right, ← C.serre_e i j hij,
      Classical.qSerre_one_eq_ad_pow]
    rfl
  · rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right, ← C.serre_f i j hij,
      Classical.qSerre_one_eq_ad_pow]
    rfl

end QuantumGroup.LusztigRep

end
