/-
The R-matrix with one leg in the quantum group satisfies its laws.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixExchange
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrixAction

/-!
# The laws of the R-matrix with one leg in the quantum group

The laws of the quasi-R-matrix with one leg in the quantum group give all laws of the R-matrix.

## Main results

* `HalfRMatrix.IsQuasi.isRMatrixLeg`: the R-matrix with a leg in the quantum group as a Hopf
  algebra that acts on the objects.
* `HalfRMatrix.IsQuasi.isRMatrix`: the laws of the matrices of `R` and `R₂₁`.
-/

open QuantumGroup ChainFactorization

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}

/-- **The R-matrix with one leg in the quantum group**, which acts on the objects. -/
theorem HalfRMatrix.IsQuasi.isRMatrixLeg (hP : P.IsQuasi) (D : RibbonDatum G ℂ q) :
    IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix where
  isRMatrixOn := hP.isRMatrixOn D
  act_lower := hP.act_lowerMatrix D
  act_upper := hP.act_upperMatrix D

/-- **The laws of the R-matrix** from those of the quasi-R-matrix. -/
theorem HalfRMatrix.IsQuasi.isRMatrix (hP : P.IsQuasi) : P.IsRMatrix where
  lower_unit := hP.lowerMatrix_unit
  upper_unit := hP.upperMatrix_unit
  lower_tensor := hP.lowerMatrix_tensor
  upper_tensor := hP.upperMatrix_tensor
  exchange D := (hP.isRMatrixLeg D).exchange

end StatementNotions.GenusOne
