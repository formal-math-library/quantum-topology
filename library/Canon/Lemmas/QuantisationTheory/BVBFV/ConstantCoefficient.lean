/-
Constants in the ring of states.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# Constants in the ring of states
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- Constants multiply. -/
theorem constantCoefficient_mul (a b : ℂ) (e f : ℤ) :
    constantCoefficient a e * constantCoefficient b f = constantCoefficient (a * b) (e + f) := by
  simp [constantCoefficient, ← map_mul, hbarMonomial_mul]

end QuantisationTheory.BVBFV
