import Canon.Bridge.Proofs.CGP.Colours
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Doublet
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestVectors
import Canon.Published3.QuantumGroup.UnrolledIntegralWeight
import Canon.QuantumGroup.UnrolledSimple

/-!
# Weights of modules of the unrolled quantum group

Some proofs work with modules over the quotient of the unrolled quantum group of `sl(2)` by `E ^ r`
and `F ^ r`, and with explicit matrices of its two-dimensional module.

## Main results

* `Published3.Links.UnrolledWeights.noIntegralWeight_iff`: a module over the quotient has no
  integral weight exactly when it officially has none as a module over the unrolled quantum group.
* `Published3.Links.UnrolledWeights.standardModule_one_E`, `standardModule_one_H`: the matrices are
  those of the official standard module `S_1`.
-/

noncomputable section

open CGP.Bridge
open QuantumGroup QuantumGroup.UnrolledSl2
open Canon.UnrolledQuantumGroup (NoIntegralWeight doubletE doubletWeight)

namespace Published3.Links.UnrolledWeights

variable {r : ℕ} [r.AtLeastTwo]

/-- **Modules without integral weights.** A module over the quotient algebra has no integral weight
exactly when, as a module over the unrolled quantum group, it officially has no integral weight. -/
theorem noIntegralWeight_iff (X : Canon.FinDimModule ℂ (Canon.UnrolledQuantumGroup.Carrier r)) :
    NoIntegralWeight X ↔
      UnrolledSl2.HasNoIntegralWeight (r := r)
        ⟨X.toFGModuleCat, X.action.comp (restrictedMap r)⟩ := by
  refine forall_congr' fun n => Iff.trans ?_ not_ne_iff.symm
  change _ ↔ Module.End.eigenspace (X.action (restrictedMap r UnrolledSl2.H)) (n : ℂ) = ⊥
  rw [restrictedMap_H]

/-- **The raising operator.** On the official standard module `S_1` the element `E` acts as the
matrix `doubletE`, which takes the second vector of the basis to the first. -/
theorem standardModule_one_E :
    (standardModule r ⟨1, Nat.AtLeastTwo.prop⟩).obj.ρ UnrolledSl2.E = doubletE := by
  have h : CGP.qBrace r 1 ≠ 0 := Canon.qBracket_one_ne_zero
  refine (highestWeightRep_E _).trans (LinearMap.ext fun v => funext fun i => ?_)
  fin_cases i <;> simp [hwE, hwCoeff, Matrix.mulVec, dotProduct, doubletE, sq, h]

/-- **The weights.** On the official standard module `S_1` the vectors of the basis have the weights
`doubletWeight`, which are `1` and `-1`. -/
theorem standardModule_one_H (i : Fin 2) :
    (standardModule r ⟨1, Nat.AtLeastTwo.prop⟩).obj.ρ UnrolledSl2.H (Pi.single i 1) =
      doubletWeight i • Pi.single i 1 := by
  have h : (1 : ℂ) - 2 = -1 := by norm_num
  refine (LinearMap.congr_fun (highestWeightRep_H _) _).trans (funext fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp [hwH, Matrix.mulVec, dotProduct, doubletWeight, h]

end Published3.Links.UnrolledWeights
