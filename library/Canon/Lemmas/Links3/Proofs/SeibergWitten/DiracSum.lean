import Canon.Lemmas.SeibergWitten.SolidTorus.Equations
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# The Dirac operator as a sum of Clifford multiplications

`SeibergWitten.SolidTorus.diracSum` gives the Dirac operator in terms of the covariant derivatives
of a spinor along three orthonormal fields, in coordinates. It is the sum of the official Clifford
multiplications by the three fields.
-/

namespace Published3.Links.DiracSum

open SeibergWitten Quaternion

/-- The Dirac operator is the sum of the Clifford multiplications of the derivatives by the vectors
of the basis. -/
theorem diracSum_eq_sum_clifford (A : Fin 3 → ℍ[ℝ]) :
    SolidTorus.diracSum A = ∑ i, clifford (Pi.single i 1) (A i) := by
  rw [Fin.sum_univ_three]
  ext <;> simp [SolidTorus.diracSum, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

end Published3.Links.DiracSum
