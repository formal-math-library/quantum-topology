/-
The twist scalar at a simple root.
-/
import Canon.ColoredJones.RossoJones
import Mathlib.Tactic.LinearCombination

/-!
# The twist scalar at a simple root

In fundamental-weight coordinates the simple root `α i` is the column `i` of the Cartan matrix,
and `(α i, y) = d i * y i` for every weight `y`.  So `(α i, α i + 2ρ) = 4 * d i`, and the twist
scalar at `α i` is `s ^ (4 * d i * D)`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The pairing of a simple root with a weight `y` is `D` times `d i * y i`. -/
theorem scaledWeightForm_simpleRoot (i : I) (y : I → ℤ) :
    C.scaledWeightForm (fun j => C.cartan j i) y = (C.d i : ℤ) * y i * C.index := by
  have h : Matrix.vecMul (fun j => C.cartan j i) (Matrix.diagonal fun j => (C.d j : ℤ)) =
      (C.d i : ℤ) • C.cartan i := by
    funext j
    simp only [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul]
    linear_combination C.symm j i
  rw [scaledWeightForm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul,
    show C.cartan i = Matrix.vecMul (Pi.single i 1) C.cartan from
      (Matrix.single_one_vecMul i C.cartan).symm,
    Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    smul_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, smul_eq_mul, index]
  ring

/-- The twist scalar at the simple root `α i` is `s ^ (4 * d i * D)`, as
`(α i, α i + 2ρ) = 4 * d i`. -/
theorem twistScalar_simpleRoot {K : Type*} [CommRing K] (s : Kˣ) (i : I) :
    C.twistScalar s (fun j => C.cartan j i) = s ^ (4 * (C.d i : ℤ) * C.index) := by
  rw [twistScalar, scaledWeightForm_simpleRoot]
  congr 1
  simp only [Pi.add_apply, C.cartan_diag i, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, rho]
  push_cast
  ring

end CartanDatum

end QuantumGroup
