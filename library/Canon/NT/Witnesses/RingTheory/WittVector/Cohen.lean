import Canon.RingTheory.WittVector.Cohen
import Canon.RingTheory.WittVector.Cohen.Sanity
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

namespace NT.Witnesses.RingTheory.WittVector.Cohen

attribute [local instance] instAlgebraWittVectorSelf instAlgebraWittVectorMap
  instAlgebraWittVectorField instTowerWittVector instTowerField

/-- `F_9/F_3` is a quadratic extension. -/
theorem finrank_galoisField_three_two : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
  GaloisField.finrank 3 (by norm_num)

/-- `W(F_9) = Z_9` is the Cohen ring lift of the quadratic extension `F_9/F_3` over
`W(F_3) = Z_3` (the unramified quadratic extension of `Z_3`). -/
theorem wittVector_galoisField_isCohenRingLift :
    IsCohenRingLift 3 (WittVector 3 (ZMod 3)) (ZMod 3) (WittVector 3 (GaloisField 3 2))
      (GaloisField 3 2) :=
  wittVector_isCohenRingLift 3 (ZMod 3) (GaloisField 3 2)

/-- The Witt vector Frobenius of `W(F_9) = Z_9` (the Frobenius of the unramified quadratic
extension of `Z_3`) lies over the Witt vector Frobenius of `W(F_3) = Z_3` and induces
`λ ↦ λ ^ 3` on `F_9`. -/
theorem wittVector_galoisField_frobenius_isFrobeniusLiftOver :
    RingHom.IsFrobeniusLiftOver 3 (GaloisField 3 2)
      (WittVector.frobenius : WittVector 3 (ZMod 3) →+* WittVector 3 (ZMod 3))
      (WittVector.frobenius : WittVector 3 (GaloisField 3 2) →+* WittVector 3 (GaloisField 3 2)) :=
  wittVector_frobenius_isFrobeniusLiftOver 3 (ZMod 3) (GaloisField 3 2)

end NT.Witnesses.RingTheory.WittVector.Cohen

end
