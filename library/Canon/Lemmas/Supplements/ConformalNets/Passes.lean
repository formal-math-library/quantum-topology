/-
The passes of the chosen cells.
-/
import Canon.Lemmas.Supplements.ConformalNets.RightMoves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs

/-!
# The chosen passes

The chosen passes use twists that the implementers of the two conversions move from those of the
chosen identity sectors, so they are the passes through the quasi-identities of the latter.

## Main definitions

* `Supplements.ConformalNets.leftMoves`, `Supplements.ConformalNets.rightMoves`: the chosen
  twists, moved by the implementers.

## Main results

* `Supplements.ConformalNets.isUnitFunctor_twisting`: the functors of the chosen twists.
* `Supplements.ConformalNets.isIdentityPass_passIso`: the chosen passes are the passes.
-/

open ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (C : Choices)

/-- The chosen left twists, moved by the implementer of the left conversion. -/
def leftMoves : LeftMoves C fun _ _ D => C.leftVacuumTwist D where
  K := C.leftConversion.K
  neg_one_lt := C.leftConversion.neg_one_lt
  hi_lt_zero := C.leftConversion.hi_lt_zero
  element A := star (C.leftImplementer A)
  twist D := C.leftPassTwist D
  isLeftTwist := C.isLeftPassTwist
  twist_eq D z := (C.leftPassTwist_eq D _ (fun _ => rfl) z).trans
    (congrArg (C.leftTwist D) ((C.op.vacuumIso D).symm_apply_apply _).symm)

/-- The chosen right twists, moved by the implementer of the right conversion. -/
def rightMoves : RightMoves C fun _ _ D => C.rightVacuumTwist D where
  K := C.rightConversion.mirrorInterval
  zero_lt_lo := neg_pos.2 C.rightConversion.hi_lt_zero
  hi_lt_one := neg_lt.1 C.rightConversion.neg_one_lt
  element B := star (C.rightImplementer B)
  twist D := C.rightPassTwist D
  isRightTwist := C.isRightPassTwist
  twist_eq D z := (C.rightPassTwist_eq D _ (fun _ => rfl) z).trans
    (congrArg (C.rightTwist D) ((C.op.vacuumIso D).symm_apply_apply _).symm)

/-- **The chosen twists have functors** of left and of right identity sectors. -/
theorem isUnitFunctor_twisting :
    IsLeftUnitFunctor C.op C.gap.left (fun _ _ D => C.leftVacuumTwist D)
        (C.op.leftTwisting C.isLeftTwist).functor ∧
      IsRightUnitFunctor C.op (fun s => -C.gap.left (-s)) (fun _ _ D => C.rightVacuumTwist D)
        (C.op.rightTwisting C.isRightTwist).functor :=
  ⟨C.op.isLeftUnitFunctor C.gap.isLeftCollapse C.isLeftTwist,
    (congrArg (IsRightUnitFunctor C.op · _ _) C.gap.reflection_left).mpr
      (C.op.isRightUnitFunctor C.gap.isRightCollapse C.isRightTwist)⟩

/-- **The chosen passes are the passes** of the chosen twists. -/
theorem isIdentityPass_passIso {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) :
    IsIdentityPass C.op C.gap.left (fun _ _ D => C.leftVacuumTwist D)
      (fun _ _ D => C.rightVacuumTwist D) (C.op.leftTwisting C.isLeftTwist).functor
      (C.op.rightTwisting C.isRightTwist).functor H (C.leftPassIso H) (C.rightPassIso H) :=
  ⟨isUnitFunctor_twisting C, (leftMoves C).isPassAlong C.gap.isLeftCollapse
      C.isLeftTwist_leftVacuumTwist (C.leftPassIso_spec H),
    (congrArg (fun Φ => ∃ q, IsRightQuasiIdentity C.op Φ H q ∧ IsPassAlong C.op _ _ q _)
      C.gap.reflection_left).mpr ((rightMoves C).isPassAlong C.gap.isRightCollapse
        C.isRightTwist_rightVacuumTwist (C.rightPassIso_spec H))⟩

end Supplements.ConformalNets

end
