/-
The rows of a change of frame.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Triangular
import Canon.Lemmas.Manifold3.KKT.Anomaly.TriangularSplit

/-!
# Rows and endomorphisms

An endomorphism of three-space is the same as its three rows, and its determinant is the triple
determinant of the rows.  The rows of a change of frame give the endomorphism with the rows of
their Gram–Schmidt frame, the rotation factor.

## Main definitions

* `Manifold3.KKT.rowEnd`: the endomorphism with given rows.
* `Manifold3.KKT.endRows`: the rows of an endomorphism.
* `Manifold3.KKT.turningFactor`: the rotation factor of a change given by rows.

This file contains lemmas and auxiliary definitions only.
-/

open Set Manifold Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

/-- The endomorphism with the rows `h`. -/
def rowEnd : (Fin 3 → R3) →L[ℝ] EndThree :=
  ∑ i : Fin 3, (((ContinuousLinearMap.smulRightL ℝ R3 R3).flip (EuclideanSpace.single i 1)).comp
    (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i)

/-- The rows of an endomorphism. -/
def endRows : EndThree →L[ℝ] (Fin 3 → R3) :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin 3,
    (((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ R3 (EuclideanSpace.single j 1))).smulRight
        (EuclideanSpace.single j (1 : ℝ)))

/-- The coordinates of the image by the endomorphism with the rows `h`. -/
theorem rowEnd_apply (h : Fin 3 → R3) (w : R3) (i : Fin 3) : rowEnd h w i = ⟪h i, w⟫ := by
  simp [rowEnd, innerSL_apply_apply, PiLp.single_apply, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- The coordinates of the rows. -/
theorem endRows_apply (A : EndThree) (i j : Fin 3) :
    endRows A i j = A (EuclideanSpace.single j 1) i := by
  simp [endRows, PiLp.single_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

/-- An endomorphism is the one with its rows. -/
theorem rowEnd_endRows (A : EndThree) : rowEnd (endRows A) = A := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext i
  rw [rowEnd_apply]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp [PiLp.inner_apply, endRows_apply, Fin.sum_univ_three]

/-- The triple determinant of the rows is the determinant. -/
theorem tripleDet_endRows (A : EndThree) :
    tripleDet (endRows A 0) (endRows A 1) (endRows A 2) = A.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, tripleDet, endRows_apply]
  ring

/-- The rows of one are the standard ones. -/
theorem endRows_one : endRows (1 : EndThree) = fun i => EuclideanSpace.single i 1 := by
  funext i
  ext j
  simp [endRows_apply, PiLp.single_apply, eq_comm]

/-- The determinant of the endomorphism with given rows. -/
theorem det_rowEnd (h : Fin 3 → R3) : (rowEnd h).det = tripleDet (h 0) (h 1) (h 2) := by
  have e : endRows (rowEnd h) = h := by
    funext i
    ext j
    simp [endRows_apply, rowEnd_apply, PiLp.inner_apply, PiLp.single_apply]
  rw [← tripleDet_endRows, e]

/-- The rotation factor of the change with the rows `r`. -/
def turningFactor {M : Type*} (r : M → Fin 3 → R3) (x : M) : EndThree :=
  rowEnd (rowFrame (r x))

variable {M : Type*} {r : M → Fin 3 → R3} {x : M}

/-- The rotation factor has determinant one. -/
theorem det_turningFactor (hdet : 0 < tripleDet (r x 0) (r x 1) (r x 2)) :
    (turningFactor r x).det = 1 := by
  rw [turningFactor, det_rowEnd, (isFrame_rowFrame hdet).2]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The rotation factor of smooth rows is smooth. -/
theorem contMDiff_turningFactor (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (turningFactor r) := fun x =>
  (rowEnd.contDiff.contDiffAt.comp (r x)
    ((contDiffAt_rowFrame_segmentPreimage (x := r x) (ρ := fun ρ => ρ) (t := fun _ => (0 : ℝ))
      (D := fun _ => EuclideanSpace.single 0 1) contDiffAt_id contDiffAt_const contDiffAt_const
      (hdet x) ⟨le_rfl, zero_le_one⟩).1)).comp_contMDiffAt (hr x)

end Manifold3.KKT

end
