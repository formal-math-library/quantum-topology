/-
A loop of frames along the round circle whose second vector turns once around the circle.
-/
import Canon.Lemmas.Skein.ThickenedPlaneFrames
import Canon.Lemmas.FundamentalGroup.TorusDiagonal

/-!
# Turning the framing once around the round circle

Along the round circle of the thickened Euclidean plane, the frame loop of the vertical framing
has the velocity, the upward vector and the outward radial vector.  Turning the last two vectors
in their plane, by the angle of the point of the circle, gives a second loop of frames with the
same first vectors: the frame loop of a framing with one more full twist.  The two loops are the
side and the diagonal of a torus of frames whose other side is a rotation loop, so every spin
structure takes opposite values on them: the value `1` on the twisted loop.

## Main definitions and results

* `Skein.ThickenedPlane.twistFrames`: the torus of frames.
* `Skein.ThickenedPlane.twistFrameLoop`: its diagonal, the loop of frames along the circle with
  the framing turned once.
* `Skein.ThickenedPlane.spinStructure_twistFrameLoop`: every spin structure of the thickened
  plane takes the value `1` on it.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

namespace ThickenedPlane

open Manifold FundamentalGroup

/-- The three vectors of the torus of frames along the circle: the velocity of the circle at
`z`, and the upward and the outward radial vectors turned in their plane by the angle of `w`. -/
def twistVectors (z w : Circle) : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![circleVectors z 0, (w : ℂ).re • circleVectors z 1 + (w : ℂ).im • circleVectors z 2,
    -(w : ℂ).im • circleVectors z 1 + (w : ℂ).re • circleVectors z 2]

/-- At the angle zero the vectors are those of the frame loop of the circle. -/
theorem twistVectors_one (z : Circle) : twistVectors z 1 = circleVectors z := by
  funext j
  fin_cases j <;> simp [twistVectors]

/-- The three vectors have positive determinant. -/
theorem det_twistVectors_pos (z w : Circle) : 0 < euclideanLineBasis.det (twistVectors z w) := by
  rw [euclideanLineBasis_det]
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have h1 := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe] at h1
    exact h1.symm
  have hw : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    have h1 := Complex.normSq_apply (w : ℂ)
    rw [Circle.normSq_coe] at h1
    exact h1.symm
  have hpi := Real.pi_pos
  have key : 9 * Real.pi ^ 2 * (((w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im) *
      ((z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im)) = 9 * Real.pi ^ 2 := by
    rw [hz, hw]
    ring
  have hpos : 0 < 9 * Real.pi ^ 2 := by positivity
  simp [twistVectors, circleVectors, Surface.quarterTurn, planeCircle]
  nlinarith [key, hpos]

/-- The three vectors depend continuously on the two points of the circle. -/
theorem continuous_twistVectors :
    Continuous fun x : Circle × Circle => twistVectors x.1 x.2 := by
  have hc : ∀ j, Continuous fun x : Circle × Circle => circleVectors x.1 j := fun j =>
    (continuous_apply j).comp (continuous_circleVectors.comp continuous_fst)
  have hre : Continuous fun x : Circle × Circle => ((x.2 : Circle) : ℂ).re := by fun_prop
  have him : Continuous fun x : Circle × Circle => ((x.2 : Circle) : ℂ).im := by fun_prop
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact hc 0
  · exact (hre.smul (hc 1)).add (him.smul (hc 2))
  · exact (him.neg.smul (hc 1)).add (hre.smul (hc 2))

/-- The torus of frames along the circle of radius `3/2`: at the point of the circle given by
`z`, the frame of the vertical framing with its last two vectors turned in their plane by the
angle of `w`. -/
def twistFrames : C(Circle × Circle, OrientedFrameBundle orientation) :=
  frame.comp ⟨fun x => ⟨((((1 : unitInterval) : ℝ) • planeCircle x.1, 0),
    twistVectors x.1 x.2), det_twistVectors_pos x.1 x.2⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_twistVectors) _
      have h1 : Continuous fun x : Circle × Circle => planeCircle x.1 :=
        continuous_planeCircle.comp continuous_fst
      exact (h1.const_smul ((1 : unitInterval) : ℝ)).prodMk continuous_const⟩

/-- The side `w = 1` of the torus of frames is the frame loop of the circle. -/
theorem twistFrames_comp_left :
    twistFrames.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩ = circleFrameLoop := by
  ext1 z
  exact congrArg frame (Subtype.ext (Prod.ext rfl (twistVectors_one z)))

/-- The side `z = 1` of the torus of frames is a rotation loop: it turns the plane of the second
and the third vector of the frame of the circle at `z = 1`. -/
theorem twistFrames_comp_right :
    twistFrames.comp ⟨fun w : Circle => ((1 : Circle), w), by fun_prop⟩ =
      OrientedFrameBundle.rotationLoop (circleFrameLoop 1) (Fin.cast finrank_eq 1)
        (Fin.cast finrank_eq 2) (by simp) := by
  ext1 w
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl (fun m => ?_)
  obtain ⟨m, rfl⟩ : ∃ m' : Fin 3, m = Fin.cast finrank_eq m' :=
    ⟨Fin.cast finrank_eq.symm m, by simp⟩
  change vec (twistFrames ((1 : Circle), w)) m = vec (OrientedFrameBundle.rotationLoop
    (circleFrameLoop 1) (Fin.cast finrank_eq 1) (Fin.cast finrank_eq 2) (by simp) w) m
  rw [vec_rotationLoop]
  change twistVectors 1 w m = if m = 1 then (w : ℂ).re • circleVectors 1 1 +
    (w : ℂ).im • circleVectors 1 2 else if m = 2 then -(w : ℂ).im • circleVectors 1 1 +
    (w : ℂ).re • circleVectors 1 2 else circleVectors 1 m
  fin_cases m <;> simp [twistVectors]

/-- The loop of frames along the circle of radius `3/2` with the velocity of the circle as first
vector and the vertical framing turned once around the circle. -/
def twistFrameLoop : C(Circle, OrientedFrameBundle orientation) :=
  twistFrames.comp ⟨fun z : Circle => (z, z), by fun_prop⟩

/-- The twisted loop of frames has the first vectors of the frame loop of the circle. -/
theorem twistFrameLoop_snd_zero (z : Circle) :
    (twistFrameLoop z).1.2 (Fin.cast finrank_eq 0) =
      (circleFrameLoop z).1.2 (Fin.cast finrank_eq 0) :=
  rfl

variable {p₀ : OrientedFrameBundle orientation}

/-- Every spin structure of the thickened plane takes the value `1` on the loop of frames along
the circle with the framing turned once: the lift of this loop closes up, while that of the
frame loop of the vertical framing does not. -/
theorem spinStructure_twistFrameLoop (σ : SpinStructureB orientation p₀)
    {g : FundamentalGroup (OrientedFrameBundle orientation) p₀}
    (hg : RepresentsLoop g twistFrameLoop) : σ.1 g = 1 := by
  have := pathConnectedSpace_orientedFrameBundle p₀
  obtain ⟨g₁, hg₁⟩ := exists_representsLoop p₀ circleFrameLoop
  obtain ⟨g₂, hg₂⟩ := exists_representsLoop p₀ (OrientedFrameBundle.rotationLoop
    (circleFrameLoop 1) (Fin.cast finrank_eq 1) (Fin.cast finrank_eq 2) (by simp))
  have h1 : σ.1 g₁ = -1 := spinStructure_circleFrameLoop σ hg₁
  have h2 : σ.1 g₂ = -1 := σ.2 _ _ _ _ g₂ hg₂
  rw [← twistFrames_comp_left] at hg₁
  rw [← twistFrames_comp_right] at hg₂
  rw [RepresentsLoop.map_torus_diagonal σ.1 twistFrames hg₁ hg₂ hg, h1, h2]
  rfl

end ThickenedPlane

end Skein
