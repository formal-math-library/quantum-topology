/-
The matrix units from the Young idempotents and those of the seminormal matrices.
-/
import Canon.Lemmas.Published5.PathIdempotent
import Canon.Lemmas.Published5.WordSummand

/-!
# Two versions of the matrix units of the Hecke algebra

`Published5.matrixUnit` is the matrix unit of two standard Young tableaux of one shape that is built
from the Young idempotents. The proofs on Hecke towers use the matrix units
`HeckeAlgebraB.ContentRep.matUnit` of the seminormal matrices, for standard tableaux recorded by the
sequence of their cells.

The path idempotents, the matrix units of a tableau with itself, are equal by
`Published5.matrixUnit_self_eq`. The two forms differ by the scaling of the others:

* `Links5.Hecke.exists_matrixUnit_eq_smul`: the matrix units of two tableaux of one shape agree up
  to a nonzero scalar.
-/

namespace Links5.Hecke

open HeckeAlgebraB.Seminormal Published5

variable {k : Type*} [Field k] {m : ℕ} {μ : YoungDiagram} {t : kˣ}
  (ht : HeckeAlgebraB.ContentRep.Admissible t) (hq : IsGeneric (t : k))

/-- **The matrix units agree up to a nonzero scalar.** -/
theorem exists_matrixUnit_eq_smul (hμ : μ.card = m) (S T : StandardYoungTableau μ) :
    ∃ c : k, c ≠ 0 ∧
      matrixUnit hq.isUnit hμ S T = c • HeckeAlgebraB.ContentRep.matUnit ht (Tableau.cellSeq hμ S)
        (Tableau.cellSeq hμ T) := by
  have h1 : matrixUnit hq.isUnit hμ S S * matrixUnit hq.isUnit hμ S T *
      matrixUnit hq.isUnit hμ T T = matrixUnit hq.isUnit hμ S T := by
    rw [matrixUnit_mul_matrixUnit hq, matrixUnit_mul_matrixUnit hq]
  rw [matrixUnit_self_eq ht _ hμ S, matrixUnit_self_eq ht _ hμ T, matUnit_mul_mul_matUnit ht
    ((Tableau.shape_cellSeq hμ S).trans (Tableau.shape_cellSeq hμ T).symm)] at h1
  refine ⟨_, fun h0 => ?_, h1.symm⟩
  rw [h0, zero_smul] at h1
  refine pathIdempotent_ne_zero hq (Tableau.cellSeq hμ S) ?_
  rw [pathIdempotent_cellSeq, ← matrixUnit_mul_matrixUnit hq hμ S T S, ← h1, zero_mul]

end Links5.Hecke
