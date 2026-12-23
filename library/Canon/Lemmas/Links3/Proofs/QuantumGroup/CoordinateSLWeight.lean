import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateSLComodules
import Canon.Other.Proofs.QuantumGroup.CoordinateSL.Weight
import Canon.Published3.QuantumGroup.OqSLWeight
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# Weights of comodules of the quantum `SL(n)`: two versions that agree

Under the isomorphism of the two presentations of the quantum coordinate algebra of `SL(n)` the two
restrictions to the torus agree, and so do the projections of a comodule to its weight spaces, its
weights and its highest weight.

## Main results

* `torusRestriction_equiv`: the restrictions to the torus agree.
* `weightProjection_eq`: the projections to the weight spaces agree.
* `isWeight_iff`, `hasHighestWeight_iff`: the weights and the highest weights agree.
-/

noncomputable section

open QuantumGroup
open scoped TensorProduct

universe u

namespace Published3.Links.CoordinateSLWeight

open CoordinateSL (equiv toFDComod)

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ}

/-- **The restrictions to the torus agree**, in the two presentations of the coordinate algebra. -/
theorem torusRestriction_equiv (x : Canon.CoordinateSL n q) :
    Published3.OqSL.torusRestriction q n (equiv n q x) =
      Canon.CoordinateSL.torusCharacter n q x := by
  refine DFunLike.congr_fun (f := (AlgHomClass.toAlgHom (Published3.OqSL.torusRestriction q n)).comp
    (CoordinateSL.toOqSL n q)) (g := Canon.CoordinateSL.torusCharacter n q)
    (Canon.CoordinateSL.algHom_ext fun i j => ?_) x
  rw [AlgHom.comp_apply, CoordinateSL.toOqSL_gen, Canon.CoordinateSL.torusCharacter_gen]
  exact OqSL.lift_x _ _ i j

/-- **The projections to the weight spaces agree.** -/
theorem weightProjection_eq (V : Canon.QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) :
    Published3.OqSL.weightProjection ((toFDComod n q).obj V) μ =
      Canon.CoordinateSL.weightProjection V μ := by
  let c : AddMonoidAlgebra k (Fin (n - 1) → ℤ) →ₗ[k] k :=
    Finsupp.lapply μ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let f := (Published3.OqSL.torusRestriction q n).toCoalgHom.toLinearMap
  let e := (CoordinateSL.bialgHom n q).toCoalgHom.toLinearMap
  have h : c ∘ₗ (Canon.CoordinateSL.torusCharacter n q).toLinearMap = (c ∘ₗ f) ∘ₗ e :=
    LinearMap.ext fun x => congrArg c (torusRestriction_equiv x).symm
  refine LinearMap.ext fun v => congrArg (TensorProduct.rid k V) ?_
  change c.lTensor V (f.lTensor V (e.lTensor V (V.coact v))) =
    (c ∘ₗ (Canon.CoordinateSL.torusCharacter n q).toLinearMap).lTensor V (V.coact v)
  rw [h, LinearMap.lTensor_comp_apply V (c ∘ₗ f) e, LinearMap.lTensor_comp_apply V c f]

/-- **The weights agree.** -/
theorem isWeight_iff (V : Canon.QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) :
    Published3.OqSL.IsWeight ((toFDComod n q).obj V) μ ↔ Canon.CoordinateSL.IsWeight V μ := by
  classical
  rw [Canon.CoordinateSL.IsWeight, ← weightProjection_eq, Published3.OqSL.IsWeight, Ne,
    not_iff_not, Submodule.eq_bot_iff]
  let M := Published3.OqSL.restrictTorus ((toFDComod n q).obj V)
  refine ⟨fun h => LinearMap.ext fun v => h _ (FDComod.act_weightFunctional_mem _ M μ v),
    fun h v hv => ?_⟩
  have h1 := (FDComod.act_weightFunctional_eq _ M hv μ).trans (if_pos rfl)
  exact h1.symm.trans (LinearMap.congr_fun h v)

/-- **The highest weights agree.** -/
theorem hasHighestWeight_iff (V : Canon.QuantumSLComodule n q) (l : Fin (n - 1) → ℤ) :
    Published3.OqSL.HasHighestWeight ((toFDComod n q).obj V) l ↔
      Canon.CoordinateSL.HasHighestWeight V l := by
  refine and_congr (isWeight_iff V l) (forall_congr' fun μ => imp_congr (isWeight_iff V μ) ?_)
  exact AddSubmonoid.mem_closure_range_iff_of_fintype

end Published3.Links.CoordinateSLWeight
