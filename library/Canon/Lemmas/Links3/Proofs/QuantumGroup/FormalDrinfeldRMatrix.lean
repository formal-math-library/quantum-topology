import Canon.Lemmas.SharedLemmasB.DrinfeldRMatrixFlip
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalUniversalRMatrix

/-!
# Drinfeld's universal R-matrix in the quantum group over formal power series

`Canon.FormalQuantumGroup.rMatrixSeries` is a series over the tensor square of a free algebra.  Its
class in the completed tensor square of the quantum group is, with the two tensor factors exchanged,
Drinfeld's universal R-matrix in the official sense `QuantumGroup.UhB.IsDrinfeldRMatrix`.  The
factors are exchanged because the official coproduct of Drinfeld's R-matrix is the opposite one.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k]
  {C : CartanDatum I} {d : I → kˣ}

/-- The series `D Θ⁻¹` is the universal R-matrix of the word. -/
theorem rMatrixSeries_eq {w : List I} (h : IsStandardData C.toOther d w) :
    rMatrixSeries C.toOther d w h = universalRMatrix C.toOther.a d w := by
  have hu := constantCoeff_quasiRMatrix C.toOther.a d w
  refine congrArg (cartanFactor (gramMatrix C.toOther.a d)⁻¹ * ·) (Eq.symm ?_)
  exact Hopf.ringInverse_eq_of_mul_eq_one (PowerSeries.mul_invOfUnit _ _ (by simpa using hu))
    (PowerSeries.invOfUnit_mul _ _ (by simpa using hu))

/-- **Drinfeld's R-matrix.**  An element of the official completed tensor square is Drinfeld's
universal R-matrix exactly when, after an exchange of the two tensor factors, it is the class of the
series `rMatrixSeries`. -/
theorem isDrinfeldRMatrix_iff (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w})
    (h : IsStandardData C.toOther d w)
    (R : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) :
    UhB.IsDrinfeldRMatrix k C (halfParameter k) hC R ↔
      uhSquare h.coe_scaling (Hadic.completedTensorComm k _ _ R) =
        tensorMk C.toOther.a d (rMatrixSeries C.toOther d w h) := by
  rw [SharedLemmasB.DrinfeldRMatrixFlip.isDrinfeldRMatrix_iff_eq_comm_universalRMatrix k C hC w,
    rMatrixSeries_eq, ← uhSquare_universalRMatrix h.coe_scaling hC w, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro rfl
    exact Hadic.completedTensorComm_completedTensorComm k _
  · rintro h
    rw [← h]
    exact (Hadic.completedTensorComm_completedTensorComm k _).symm

end Published3.Links.FormalQuantumGroup
