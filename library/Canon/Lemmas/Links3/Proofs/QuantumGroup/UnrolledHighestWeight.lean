import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightAdditive
import Canon.Published3.QuantumGroup.UnrolledHighestWeight

/-!
# Highest weight vectors of the unrolled quantum group: two versions that agree

`Canon.UnrolledWeightModule.IsHighest` is about weight modules over the quotient of the unrolled
quantum group of `sl(2)` by `E ^ r` and `F ^ r`, and `Published3.UnrolledSl2.IsHighestWeightVector`
about modules over the group itself.  The bijection `CGP.Bridge.moduleEquiv r` between the two kinds
of weight modules keeps the vector space, and the highest weight vectors with their weights.

## Main result

* `Published3.Links.UnrolledModules.isHighest_moduleEquiv_iff`.
-/

open QuantumGroup UnrolledSl2 CGP.Bridge

namespace Published3.Links.UnrolledModules

/-- **Highest weight vectors.** A vector of a weight module is a highest weight vector of weight `μ`
exactly when it is one in the module over the quotient algebra. -/
theorem isHighest_moduleEquiv_iff {r : ℕ} [r.AtLeastTwo] (X : WeightModuleB r) (μ : ℂ)
    (v : X.obj.V) :
    Canon.UnrolledWeightModule.IsHighest (moduleEquiv r X) μ v ↔
      UnrolledSl2.IsHighestWeightVector X.obj μ v := by
  have hH : restrictedAction X Canon.UnrolledQuantumGroup.H = X.obj.ρ H := by
    rw [← restrictedMap_H, restrictedAction_restrictedMap]
  have hE : restrictedAction X Canon.UnrolledQuantumGroup.E = X.obj.ρ E := by
    rw [← restrictedMap_E, restrictedAction_restrictedMap]
  have hw : v ∈ Canon.UnrolledQuantumGroup.weightSpace (moduleEquiv r X).obj μ ↔ X.obj.ρ H v = μ • v := by
    rw [← hH]
    exact Canon.UnrolledQuantumGroup.mem_weightSpace (X := (moduleEquiv r X).obj)
  exact (and_congr hw (and_congr Iff.rfl (by rw [← hE]; rfl))).trans and_left_comm

end Published3.Links.UnrolledModules
