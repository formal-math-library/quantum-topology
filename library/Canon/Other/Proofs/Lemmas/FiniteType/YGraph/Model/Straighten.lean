import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Fingers
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# The lines of a Y-graph made vertical

An explicit orientation-preserving diffeomorphism of space carries the three lines left out of
the handlebody to the vertical lines over `(1, 0)`, `(2, 0)`, `(3, 0)`, the height being
`(x + y - z) / 5`. It carries the finger at the end of the sliding to the graph of a loop.

## Main definitions

* `Canon.YGraphModel.straightenDiffeo`: the diffeomorphism.
* `Canon.YGraphModel.loopPoint`: the loop, as a function of the parameter and the finger's depth.
-/

noncomputable section

open Set Function Real Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.YGraphModel

open UnknotTube (V contDiff_coord)

/-- One near the second line and zero near the others, in the transverse coordinate. -/
def shiftWeight (Q : ℝ) : ℝ := smoothTransition (2 - 9 / 7 * Q)

theorem contDiff_shiftWeight : ContDiff ℝ ∞ shiftWeight :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem shiftWeight_eq_one {Q : ℝ} (h : Q ≤ 7 / 9) : shiftWeight Q = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem shiftWeight_eq_zero {Q : ℝ} (h : 14 / 9 ≤ Q) : shiftWeight Q = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem shiftWeight_mem (Q : ℝ) : shiftWeight Q ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Zero near the middle position and one away from it. -/
def flatten (X : ℝ) : ℝ := 1 - bump (3 * (X - 2))

theorem contDiff_flatten : ContDiff ℝ ∞ flatten :=
  contDiff_const.sub (contDiff_bump.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem flatten_eq_one {X : ℝ} (h : 1 / 2 ≤ |X - 2|) : flatten X = 1 := by
  rw [flatten, bump_eq_zero (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith)]
  ring

theorem flatten_two : flatten 2 = 0 := by
  rw [flatten, sub_self, mul_zero, bump_eq_one (b := 0) (by norm_num)]
  ring

/-- The transverse coordinate of a point. -/
def transverse (p : V) : ℝ :=
  (1 - turnRatio (p 2)) * p 0 + turnRatio (p 2) * (7 / 3 - p 1)

/-- The position along the row of the three lines. -/
def rowCoord (p : V) : ℝ :=
  1 + shiftWeight (transverse p) +
    6 / 7 * (p 2 + shiftWeight (transverse p) * (p 0 + p 1 - p 2 - 7 / 3))

/-- The coordinates in which the three lines are vertical. -/
def straightenMap (p : V) : V :=
  !₂[rowCoord p, transverse p - 7 / 3 * flatten (rowCoord p), (p 0 + p 1 - p 2) / 5]

/-- The way back from those coordinates. -/
def straightenInv (q : V) : V :=
  let Q := q 1 + 7 / 3 * flatten (q 0)
  let z := 7 / 6 * (q 0 - 1 - shiftWeight Q) - shiftWeight Q * (5 * q 2 - 7 / 3)
  let x := Q - 7 / 3 * turnRatio z + turnRatio z * (5 * q 2 + z)
  !₂[x, 5 * q 2 + z - x, z]

theorem straightenInv_straightenMap (p : V) : straightenInv (straightenMap p) = p := by
  have hQ : straightenMap p 1 + 7 / 3 * flatten (straightenMap p 0) = transverse p := by
    simp [straightenMap]
  have hX : straightenMap p 0 = rowCoord p := by simp [straightenMap]
  have hT : 5 * straightenMap p 2 = p 0 + p 1 - p 2 := by simp [straightenMap]; ring
  have hz : 7 / 6 * (straightenMap p 0 - 1 - shiftWeight (transverse p)) -
      shiftWeight (transverse p) * (5 * straightenMap p 2 - 7 / 3) = p 2 := by
    rw [hX, hT, rowCoord]; ring
  simp only [straightenInv, hQ, hz]
  ext i
  fin_cases i <;> simp [hT, transverse] <;> ring

theorem straightenMap_straightenInv (q : V) : straightenMap (straightenInv q) = q := by
  set Q := q 1 + 7 / 3 * flatten (q 0) with hQ
  set z := 7 / 6 * (q 0 - 1 - shiftWeight Q) - shiftWeight Q * (5 * q 2 - 7 / 3) with hz
  have h2 : straightenInv q 2 = z := by simp [straightenInv, hz, hQ]
  have hs : straightenInv q 0 + straightenInv q 1 - straightenInv q 2 = 5 * q 2 := by
    simp [straightenInv]
  have ht : transverse (straightenInv q) = Q := by
    simp [transverse, straightenInv, ← hQ, ← hz]; ring
  have hr : rowCoord (straightenInv q) = q 0 := by
    rw [rowCoord, ht, h2]
    have : straightenInv q 0 + straightenInv q 1 - z = 5 * q 2 := h2 ▸ hs
    rw [this, hz]
    ring
  ext i
  fin_cases i <;> simp [straightenMap, hr, ht, hs, hQ]

theorem contDiff_transverse : ContDiff ℝ ∞ transverse :=
  ((contDiff_const.sub (contDiff_turnRatio.comp (contDiff_coord 2))).mul (contDiff_coord 0)).add
    ((contDiff_turnRatio.comp (contDiff_coord 2)).mul (contDiff_const.sub (contDiff_coord 1)))

theorem contDiff_rowCoord : ContDiff ℝ ∞ rowCoord :=
  (contDiff_const.add (contDiff_shiftWeight.comp contDiff_transverse)).add
    (contDiff_const.mul ((contDiff_coord 2).add ((contDiff_shiftWeight.comp contDiff_transverse).mul
      ((((contDiff_coord 0).add (contDiff_coord 1)).sub (contDiff_coord 2)).sub contDiff_const))))

theorem contDiff_straightenMap : ContDiff ℝ ∞ straightenMap := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [straightenMap] <;> simp
  · exact contDiff_rowCoord
  · exact contDiff_transverse.sub (contDiff_const.mul (contDiff_flatten.comp contDiff_rowCoord))
  · exact (((contDiff_coord 0).add (contDiff_coord 1)).sub (contDiff_coord 2)).div_const _

theorem contDiff_straightenInv : ContDiff ℝ ∞ straightenInv := by
  have hQ : ContDiff ℝ ∞ fun q : V => q 1 + 7 / 3 * flatten (q 0) :=
    (contDiff_coord 1).add (contDiff_const.mul (contDiff_flatten.comp (contDiff_coord 0)))
  have hw := contDiff_shiftWeight.comp hQ
  have hT : ContDiff ℝ ∞ fun q : V => 5 * q 2 := contDiff_const.mul (contDiff_coord 2)
  have hz := (contDiff_const (c := (7 / 6 : ℝ))).mul
    (((contDiff_coord 0).sub (contDiff_const (c := (1 : ℝ)))).sub hw) |>.sub
    (hw.mul (hT.sub (contDiff_const (c := (7 / 3 : ℝ)))))
  have ha := contDiff_turnRatio.comp hz
  have hx := (hQ.sub ((contDiff_const (c := (7 / 3 : ℝ))).mul ha)).add (ha.mul (hT.add hz))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [straightenInv] <;> simp
  · exact hx
  · exact (hT.add hz).sub hx
  · exact hz

/-- The diffeomorphism that makes the lines vertical. -/
def straightenDiffeo : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun := straightenMap
  invFun := straightenInv
  left_inv := straightenInv_straightenMap
  right_inv := straightenMap_straightenInv
  contMDiff_toFun := contDiff_straightenMap.contMDiff
  contMDiff_invFun := contDiff_straightenInv.contMDiff

/-- Near `(5, 0, 0)` the map is affine with positive determinant. -/
theorem det_fderiv_straightenMap_pos (p : V) : 0 < (fderiv ℝ straightenMap p).toLinearMap.det := by
  set b : V := !₂[5, 0, 0]
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[6 / 7 * v 2, v 0, (v 0 + v 1 - v 2) / 5]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have hL : HasFDerivAt straightenMap L b := by
    have hat : HasFDerivAt (fun q : V => (!₂[1, -(7 / 3), 0] : V) + L q) L b :=
      L.hasFDerivAt.const_add _
    refine hat.congr_of_eventuallyEq ?_
    have hU : ∀ᶠ q : V in 𝓝 b, |q 2| < 1 / 4 ∧ 4 < q 0 :=
      (((contDiff_coord 2).continuous.abs.continuousAt.eventually
        (gt_mem_nhds (show |b 2| < 1 / 4 by simp [b]))).and
        ((contDiff_coord 0).continuous.continuousAt.eventually
          (lt_mem_nhds (show 4 < b 0 by simp [b]; norm_num))))
    filter_upwards [hU] with q ⟨h2, h0⟩
    have ht : transverse q = q 0 := by
      rw [transverse, turnRatio_eq_zero (by linarith [le_abs_self (q 2)])]; ring
    have hw : shiftWeight (transverse q) = 0 := shiftWeight_eq_zero (by rw [ht]; linarith)
    have hr : rowCoord q = 1 + 6 / 7 * q 2 := by rw [rowCoord, hw]; ring
    have hm : flatten (1 + 6 / 7 * q 2) = 1 := flatten_eq_one (by
      rw [abs_of_neg (by linarith [le_abs_self (q 2)])]; linarith [le_abs_self (q 2)])
    ext i
    fin_cases i <;> simp [straightenMap, hr, ht, hm, L]
    ring
  have hdet : 0 < L.toLinearMap.det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]
  have hc : Continuous fun x => (fderiv ℝ straightenMap x).toLinearMap.det :=
    ContinuousLinearMap.continuous_det.comp
      (contDiff_straightenMap.continuous_fderiv (by simp))
  have hne : ∀ x, (fderiv ℝ straightenMap x).toLinearMap.det ≠ 0 := fun x => by
    have h1 : ((fderiv ℝ straightenInv (straightenMap x)).comp (fderiv ℝ straightenMap x)) =
        ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp x (contDiff_straightenInv.differentiable (by simp) _)
        (contDiff_straightenMap.differentiable (by simp) _),
        show straightenInv ∘ straightenMap = id from funext straightenInv_straightenMap, fderiv_id]
    intro h0
    have := congrArg (fun A : V →L[ℝ] V => A.toLinearMap.det) h1
    simp [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0] at this
  by_contra hneg
  obtain ⟨x, hx⟩ := intermediate_value_univ p b hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hneg, (hL.fderiv ▸ hdet).le⟩)
  exact hne x hx

theorem straighten_line_zero (b : ℝ) : straightenMap (line 0 b) = !₂[1, 0, (7 / 3 + b) / 5] := by
  have ht : transverse (line 0 b) = 7 / 3 := by
    simp [transverse, line, planar, turnRatio_eq_zero]
  have hr : rowCoord (line 0 b) = 1 := by
    rw [rowCoord, ht, shiftWeight_eq_zero (by norm_num)]; simp [line, planar]
  ext i
  fin_cases i <;> simp [straightenMap, hr, ht, flatten_eq_one (X := 1) (by norm_num)]
  simp [line, planar]

theorem straighten_line_one (b : ℝ) : straightenMap (line 1 b) = !₂[2, 0, (7 / 3 - b) / 5] := by
  have ht : transverse (line 1 b) = 0 := by simp [transverse, line, planar]
  have hr : rowCoord (line 1 b) = 2 := by
    rw [rowCoord, ht, shiftWeight_eq_one (by norm_num)]; simp [line, planar]; ring
  ext i
  fin_cases i <;> simp [straightenMap, hr, ht, flatten_two]
  simp [line, planar]

theorem straighten_line_two (b : ℝ) : straightenMap (line 2 b) = !₂[3, 0, (b - 7 / 3) / 5] := by
  have ht : transverse (line 2 b) = 7 / 3 := by
    simp [transverse, line, planar, turnRatio_eq_one (z := 7 / 3) (by norm_num)]
  have hr : rowCoord (line 2 b) = 3 := by
    rw [rowCoord, ht, shiftWeight_eq_zero (by norm_num)]; simp [line, planar]; norm_num
  ext i
  fin_cases i <;> simp [straightenMap, hr, ht, flatten_eq_one (X := 3) (by norm_num)]
  simp [line, planar]

/-- The height of the lifted finger, its parameter and depth given. -/
def loopHeight (z Y : ℝ) : ℝ := z + 16 / 3 * bump (2 * Y)

/-- The transverse coordinate of the slid finger, its parameter and depth given. -/
def loopDepth (z Y : ℝ) : ℝ :=
  (1 - turnRatio (loopHeight z Y)) * (16 / 3 * bump Y * bump (3 * loopHeight z Y)) +
    turnRatio (loopHeight z Y) * (7 / 3 - Y)

/-- The position along the row of the slid finger. -/
def loopRow (z Y : ℝ) : ℝ :=
  1 + shiftWeight (loopDepth z Y) +
    6 / 7 * (loopHeight z Y - shiftWeight (loopDepth z Y) * z)

/-- The loop drawn by the slid finger. -/
def loopPoint (z Y : ℝ) : ℝ × ℝ :=
  (loopRow z Y, loopDepth z Y - 7 / 3 * flatten (loopRow z Y))

theorem straighten_finalCurve (z : ℝ) :
    straightenMap (finalCurve z) =
      !₂[(loopPoint z (standardFinger z)).1, (loopPoint z (standardFinger z)).2,
        (7 / 3 - z) / 5] := by
  have hη := finalCurve_height z
  have hZ : liftedHeight 1 z = loopHeight z (standardFinger z) := by
    simp [liftedHeight, loopHeight]
  obtain ⟨a, b, c⟩ := coords_apply
    (pushOut z + 1 * slideTime z * turnRatio (liftedHeight 1 z))
    (standardFinger z + 1 * slideTime z * (1 - turnRatio (liftedHeight 1 z))) (liftedHeight 1 z)
  have ht : transverse (finalCurve z) = loopDepth z (standardFinger z) := by
    rw [transverse, finalCurve, slideCurve, a, b, c, loopDepth, pushOut, hZ]
    ring
  have hr : rowCoord (finalCurve z) = loopRow z (standardFinger z) := by
    rw [rowCoord, ht, hη, finalCurve, slideCurve, c, hZ, loopRow]
    ring
  ext i
  fin_cases i <;> simp [straightenMap, loopPoint, hr, ht, hη]

end Canon.YGraphModel
