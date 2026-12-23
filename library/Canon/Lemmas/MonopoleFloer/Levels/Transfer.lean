/-
Pairs at different times of a path of data.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Pairs at different times

The frames of a path of data change with the time.  A pair of a one-form and a spinor is carried to
another time by keeping the one-form; its components change.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.transfer_transfer`: three times.
* `FurtherProofs.MonopoleKnot.DataPath.direction_datum`: the direction of the field does not
  depend on the time.
* `FurtherProofs.MonopoleKnot.DataPath.transfer_gaugeField`: gauge transforms.
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {P : DataPath Y V} {r s t : V} {x : MonopoleFloer.Field Y}

theorem coeff_frame (P : DataPath Y V) (t : V) (y : Y) (j k : Fin 3) :
    (P.isLocalFrameOn t).coeff j y (P.frame t k y) = if k = j then 1 else 0 := by
  have h := congrArg (fun v => ((P.isLocalFrameOn t).toBasisAt (mem_univ y)).repr v j)
    ((P.isLocalFrameOn t).toBasisAt_coe (mem_univ y) k)
  rw [(P.isLocalFrameOn t).coeff_apply_of_mem (mem_univ y)]
  exact h.symm.trans (by rw [Module.Basis.repr_self, Finsupp.single_apply])

/-- The matrices between the frames form a cocycle. -/
theorem frameMatrix_mul (P : DataPath Y V) (r s t : V) (y : Y) :
    frameMatrix (P.isLocalFrameOn s) (P.frame t) y *
      frameMatrix (P.isLocalFrameOn r) (P.frame s) y =
        frameMatrix (P.isLocalFrameOn r) (P.frame t) y := by
  ext i j
  have h := congrArg ((P.isLocalFrameOn r).coeff j y)
    (sum_frameMatrix_smul (P.isLocalFrameOn s) (P.frame t) i y)
  rw [map_sum] at h
  simpa [Matrix.mul_apply, frameMatrix] using h

@[simp]
theorem transfer_self : P.transfer t t x = x := by
  have h (y : Y) : frameMatrix (P.isLocalFrameOn t) (P.frame t) y = 1 := by
    ext i j
    rw [frameMatrix, Matrix.of_apply, coeff_frame, Matrix.one_apply]
  simp [transfer, h]

/-- Pairs are carried to a third time directly. -/
@[simp]
theorem transfer_transfer : P.transfer s t (P.transfer r s x) = P.transfer r t x := by
  simp only [transfer, Matrix.mulVec_mulVec, frameMatrix_mul]

theorem isSmoothField_transfer (hx : IsSmoothField x) : IsSmoothField (P.transfer s t x) :=
  ⟨contMDiff_pi_space.2 fun i => contMDiff_finsetSum (t := Finset.univ)
    (f := fun j y => frameMatrix (P.isLocalFrameOn s) (P.frame t) y i j * x.1 y j) fun j _ =>
      (contMDiff_frameMatrix (P.isLocalFrameOn s) (P.isLocalFrameOn t) i j).mul
        (contMDiff_pi_space.1 hx.1 j), hx.2⟩

variable [ConnectedSpace Y]

/-- The direction of the field of the spin-c structure does not depend on the time. -/
theorem direction_datum (t : V) (y : Y) :
    SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field y =
      (√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y := by
  have h (j : Fin 3) : (P.isLocalFrameOn t).coeff j y (∑ k, P.direction y k • P.frame t k y) =
      P.direction y j := by
    simp only [map_sum, map_smul, coeff_frame]
    simp
  exact congrArg (fun v : Fin 3 → ℝ => (√(∑ j, v j ^ 2))⁻¹ • v) (funext h)

/-- **Gauge transforms** are carried to gauge transforms. -/
theorem transfer_gaugeField (g : Y → ℂ) :
    P.transfer s t (gaugeField (P.isLocalFrameOn s) (P.datum s).field g x) =
      gaugeField (P.isLocalFrameOn t) (P.datum t).field g (P.transfer s t x) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h := frameDeriv_eq_sum_frameMatrix_smul (P.isLocalFrameOn s) (P.frame t) k g y
    simp only [transfer, gaugeField, Matrix.mulVec, dotProduct, h, Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, mul_left_comm ((g y)⁻¹), Complex.im_ofReal_mul]
    exact mul_left_comm _ _ _
  · simp only [transfer, gaugeField, direction_datum]

end FurtherProofs.MonopoleKnot.DataPath
