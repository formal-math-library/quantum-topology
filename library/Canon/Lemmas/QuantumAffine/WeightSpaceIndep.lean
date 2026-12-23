/-
The weight spaces of a module over a quantum affine algebra are independent.
-/
import Canon.QuantumGroup.QuantumAffineModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Independence of the weight spaces

The `k_i` commute, so their joint eigenspaces for different eigenvalues are independent.

## Main statements

* `QuantumGroup.QuantumAffine.iSupIndep_weightSpace`: the weight spaces are independent when no
  `q_i` is a root of unity.
-/

open Module

namespace QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    iSupIndep (weightSpace C q V) := by
  set f : I → End ℂ V := fun i => Algebra.lsmul ℂ ℂ V (k C q 1 i) with hf
  have hcomm : ∀ i j, Commute (f i) (f j) := fun i j =>
    (show Commute (k C q 1 i) (k C q 1 j) from k_mul_k_comm i j).map _
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j φ =>
    End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ
  refine (hind.comp (f := fun y i => ((qPow C q i ^ y i : ℂˣ) : ℂ)) ?_).mono fun y v hv => ?_
  · exact fun y z h => funext fun i =>
      injective_zpow_iff_not_isOfFinOrder.2 (hq i) (Units.ext (congrFun h i))
  · exact (Submodule.mem_iInf _).2 fun i =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hv i))

end QuantumGroup.QuantumAffine
