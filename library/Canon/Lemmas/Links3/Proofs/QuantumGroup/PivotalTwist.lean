/-
The twist of modules over Lusztig's form of the quantum group.
-/
import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer

/-!
# The twist of the pivotal element and the R-matrix

Take a class of finite-dimensional modules of type one over Lusztig's form of a quantum group,
closed under tensor products and duals and braided by the R-matrix. The pivotal structure of
`K_{2ρ}` and this braiding determine a twist of each module of the class. It is the action of the
inverse of the ribbon element, which the official twist writes with the operators of the R-matrix.

## Main result

* `Published3.Links.PivotalTwist.pivotalTwist_eq`
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Published3.Links.PivotalTwist

open Canon (LusztigSpecialisation FinDimModule IsClosedUnderRightDuals)
open Canon.LusztigSpecialisation (IsTypeOne IsRMatrixCommutor subMap pivotalTwist)

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k] [CharZero k]
  [Algebra ℚ k] {s : kˣ} {w : List I}

/-- **The twist.** The balancing of the pivotal element `K_{2ρ}`, for the braiding by the R-matrix,
is the twist of the representation of the quantum group. -/
theorem pivotalTwist_eq (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    (P : ObjectProperty (FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))))
    [P.IsMonoidal] [IsClosedUnderRightDuals P] [BraidedCategory P.FullSubcategory]
    (hP : ∀ X, P X → IsTypeOne C.toOther (s ^ C.index) X)
    (hβ : ∀ X Y : P.FullSubcategory, IsRMatrixCommutor C.toOther (s ^ C.index)
      (s ^ (C.index / C.toOther.weightDenominator)) w X.obj Y.obj (subMap (β_ X Y).hom))
    (X : P.FullSubcategory) :
    subMap (pivotalTwist P (C.isFiniteType_toOther hw.isFiniteType) X).hom =
      RestrictedUq.twist C s (RestrictedUq.otherRep C (s ^ C.index) X.obj) w :=
  (RestrictedUq.isInverseRibbonAction_iff_eq_twist hd hw X.obj (hP _ X.property)).1
    (Canon.LusztigSpecialisation.isInverseRibbonAction_pivotalTwist P
      (C.isFiniteType_toOther hw.isFiniteType) (C.isLongestWord_toOther hw) hP hβ
      (RestrictedUq.zpow_index_div_pow_weightDenominator C s hw.isFiniteType hd) X)

end Published3.Links.PivotalTwist
