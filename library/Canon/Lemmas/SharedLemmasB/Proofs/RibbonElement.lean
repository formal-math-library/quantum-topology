import Canon.Bridge.Proofs.Hopf.Ribbon

/-!
# The two definitions of a ribbon element agree

The lemmas on quantum invariants use the condition `Canon.IsRibbonElement`, the library otherwise
`Hopf.IsRibbonElement`. They differ in the bracketing of the triple tensor power, in the side on
which the coproduct is multiplied, and in that the second asks for an invertible element. They have
the same members.

## Main results

* `SharedLemmasB.isUniversalRMatrix_iff`: the two definitions of a universal R-matrix agree.
* `SharedLemmasB.isRibbonElement_iff`: the two definitions of a ribbon element agree.
-/

open scoped TensorProduct
open Coalgebra Hopf

namespace SharedLemmasB

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The two definitions of a universal R-matrix have the same members. -/
theorem isUniversalRMatrix_iff : Canon.IsUniversalRMatrix R ↔ IsUniversalRMatrix k R := by
  refine ⟨fun h => ⟨h.isUnit, fun x => (h.flip_comul_mul x).symm, ?_, ?_⟩, fun h => h.toOther⟩
  · refine (Algebra.TensorProduct.assoc k k k A A A).injective (h.comul_rTensor.trans ?_)
    rw [map_mul, assoc_leg13_eq_tensorLeg13, assoc_leg23_eq_tensorLeg23]
  · refine (LinearEquiv.symm_apply_eq _).mpr (h.comul_lTensor.trans ?_)
    refine Eq.symm ((map_mul (Algebra.TensorProduct.assoc k k k A A A) _ _).trans ?_)
    rw [assoc_leg13_eq_tensorLeg13, assoc_leg12_eq_tensorLeg12]

/-- The two definitions of a ribbon element have the same members. -/
theorem isRibbonElement_iff {v : A} : Canon.IsRibbonElement R v ↔ IsRibbonElement k R v := by
  refine ⟨fun h => ?_, fun h => h.toOther⟩
  have hR := isUniversalRMatrix_iff.mp h.isUniversalRMatrix
  exact
    { toIsUniversalRMatrix := hR
      isUnit_ribbon := h.isUnit
      central := h.mem_center
      sq := by rw [drinfeldElement_eq_other]; exact h.mul_self
      antipode_eq := h.antipode_eq
      counit_eq := h.counit_eq
      comul_mul := (hR.commute_monodromy_comul v).eq.symm.trans h.monodromy_mul_comul }

end SharedLemmasB
