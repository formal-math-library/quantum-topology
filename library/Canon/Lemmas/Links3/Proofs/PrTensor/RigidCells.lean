import Canon.Lemmas.Links3.Proofs.TensorCat.RigidBrTens

/-!
# The cells of the Morita theory of cp-rigid braided tensor categories

The predicates `PrTensorLemmas.IsRigidOneCell` and `PrTensorLemmas.IsRigidTwoCell` single out
central algebras and centered bimodule categories between cp-rigid braided tensor categories.
They are the 1-cells and the 2-cells of every sub-4-category with the official property
`PrTensor.SubBrTens.IsRigidBrTens`.

## Main results

* `Published3.Links.RigidCells.one_iff`: the 1-cells.
* `Published3.Links.RigidCells.two_iff`: the 2-cells.
-/

open PrTensor PrTensorLemmas

namespace Published3.Links.RigidCells

universe u

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- **The 1-cells of `RigidBrTens`.**  A central algebra belongs to `RigidBrTens` exactly when it
is a rigid 1-cell. -/
theorem one_iff (hS : S.IsRigidBrTens) {A B : BrTensCat k} (C : CentralAlg A B) :
    S.one C ↔ IsRigidOneCell C := by
  obtain rfl := (isRigidBrTens_iff_eq_rigidBrTens S).1 hS
  exact Iff.rfl

/-- **The 2-cells of `RigidBrTens`.**  A centered bimodule category belongs to `RigidBrTens`
exactly when it is a rigid 2-cell. -/
theorem two_iff (hS : S.IsRigidBrTens) {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) : S.two M ↔ IsRigidTwoCell M := by
  obtain rfl := (isRigidBrTens_iff_eq_rigidBrTens S).1 hS
  exact Iff.rfl

end Published3.Links.RigidCells
