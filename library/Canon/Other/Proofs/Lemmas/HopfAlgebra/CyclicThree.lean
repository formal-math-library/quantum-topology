import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.HopfAlgebra.CyclicThree.Basic

/-!
# A group algebra with a ribbon element that is not its own inverse

The Drinfeld element of the R-matrix on the group algebra of the group of order three over
`ℤ/7` is a ribbon element, and its balanced element is `1`.
-/

noncomputable section

namespace Canon.CyclicThree

lemma isRibbonElement : IsRibbonElement rMatrix ribbon where
  isUniversalRMatrix := isUniversalRMatrix
  mem_center _ := mul_comm _ _
  mul_self := ribbon_mul_self
  antipode_eq := antipode_ribbon
  counit_eq := counit_ribbon
  monodromy_mul_comul := monodromy_mul_comul_ribbon

lemma balancedElement_eq (hv : IsRibbonElement rMatrix ribbon) : balancedElement hv = 1 := by
  rw [balancedElement, drinfeldElement_rMatrix]
  exact hv.isUnit.mul_val_inv

end Canon.CyclicThree

end
