/-
The grading of the spinor bundle and the spinor bundle twisted by its dual.
-/
import Canon.Lemmas.Clifford.DimensionFour.SpinModel
import Canon.Lemmas.Manifold.DiracBundle.Twist
import Canon.Lemmas.Manifold.SpincFour.SpinorBundle

/-!
# Graded and twisted spinor bundles

The chirality `1 ⊕ -1` grades the spinor bundle `S⁺ ⊕ S⁻`, hence also `S ⊗ S*`, whose sections
are the fields of endomorphisms of the spinors.

## Main definitions and results

* `DeterminantConnection.twistedSpinorBundle`: the Dirac bundle `S ⊗ S*`.
* `DeterminantConnection.isGrading_spinorBundle`, `isGrading_twistedSpinorBundle`.
-/

open Bundle Matrix
open scoped Manifold ContDiff Matrix Kronecker

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- The chirality grades the spinor bundle. -/
theorem isGrading_spinorBundle : A.spinorBundle.IsGrading CliffordFour.grading where
  conjTranspose_eq := by simp [CliffordFour.grading, fromBlocks_conjTranspose]
  mul_self := by simp [CliffordFour.grading, fromBlocks_multiply, fromBlocks_one]
  commute_coord i j x _ := by
    show CliffordFour.grading * S.spinorCoord i j x = S.spinorCoord i j x * CliffordFour.grading
    simp [CliffordFour.grading, spinorCoord, fromBlocks_multiply]
  commute_form i x _ v := by
    show CliffordFour.grading * A.spinorForm i x v = A.spinorForm i x v * CliffordFour.grading
    simp [CliffordFour.grading, spinorForm, fromBlocks_multiply]
  anticommute_clifford i x _ v := by
    show CliffordFour.grading * spinorClifford i x v = -(spinorClifford i x v * CliffordFour.grading)
    simp [CliffordFour.grading, spinorClifford, cliffordBlock, fromBlocks_multiply,
      fromBlocks_neg]

/-- The spinor bundle twisted by its dual. -/
def twistedSpinorBundle :
    DiracBundle g S.frameCover ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :=
  A.spinorBundle.twist A.spinorBundle.dual

/-- The chirality of the first factor grades the twisted spinor bundle. -/
theorem isGrading_twistedSpinorBundle :
    A.twistedSpinorBundle.IsGrading (CliffordFour.grading ⊗ₖ 1) :=
  A.isGrading_spinorBundle.twist _

end Manifold.SpincStructureFour.DeterminantConnection
