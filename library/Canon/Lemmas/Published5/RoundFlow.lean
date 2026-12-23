/-
The Ricci flow of the round three-sphere.
-/
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published5.RicciSurgery.ScalarCurvature

/-!
# The shrinking round three-sphere

* `Published5.isRicciFlowOn_roundSphere`: the multiple `c - 4 t` of the metric of the round unit
  three-sphere is a Ricci flow.
* `Published5.scalarCurvature_roundSphere`: the scalar curvature of the multiple `s` is `6 / s`.
-/

open scoped Manifold ContDiff
open Metric Riemannian Set

namespace Published5

variable {a b c s : ℝ} (x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)

/-- A round three-sphere shrinks in the Ricci flow. -/
theorem isRicciFlowOn_roundSphere (hab : a < b) (hb : 4 * b < c) :
    IsRicciFlowOn (fun t => scaleMetric (sphereRoundMetric 3) (c - 4 * t)) (Icc a b) := by
  have h := (isRicciFlowOn_homotheticFlow (hasConstantCurvature_sphereRoundMetric 3)
    (I := Icc (a - (c - 1) / 4) (b - (c - 1) / 4)) ordConnected_Icc
      ⟨_, left_mem_Icc.2 (by linarith), _, right_mem_Icc.2 (by linarith), by linarith⟩
      fun t ht => by norm_num; linarith [ht.2]).comp_sub ((c - 1) / 4)
  rw [preimage_sub_const_Icc, sub_add_cancel, sub_add_cancel] at h
  convert h using 2 with t
  rw [homotheticFlow]
  congr 1
  norm_num
  ring

/-- The scalar curvature of a round three-sphere. -/
theorem scalarCurvature_roundSphere (hs : 0 < s) :
    RicciSurgery.scalarCurvature (scaleMetric (sphereRoundMetric 3) s) x = 6 / s := by
  rw [RicciSurgery.scalarCurvature, sum_inv_gram_mul_ricciTensor,
    scal_of_hasConstantCurvature ((hasConstantCurvature_sphereRoundMetric 3).scaleMetric hs)]
  norm_num
  ring

end Published5
