/-
Rotations of a plane of the frames, continuous in the frame and the angle.
-/
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.SpinReverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Rotating the planes of frames

The rotation loop of a frame depends continuously on the frame, so rotating by the angles from `0`
to `π` is a homotopy from the identity of the frame bundle to the half turn, which negates the
two vectors of the plane.

## Main definitions

* `Manifold.OrientedFrameBundle.rotateMap`: the rotations, as a map of the frame and the angle.

## Main results

* `Manifold.OrientedFrameBundle.rotationLoop_halfTurn_halfTurn`
-/

open scoped Manifold
open Module

noncomputable section

theorem Circle.exp_pi_eq_neg_one : Circle.exp Real.pi = -1 :=
  Subtype.ext (by simp [Complex.exp_pi_mul_I])

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The frame with the plane of two of its vectors turned, as a map of the frame and the point of
the circle. -/
def rotateMap (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    C(OrientedFrameBundle o × Circle, OrientedFrameBundle o) where
  toFun z := rotationLoop z.1 i j h z.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hb : Continuous fun z : OrientedFrameBundle o × Circle => z.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hv : ∀ l, Continuous fun z : OrientedFrameBundle o × Circle =>
        (⟨z.1.1.1, vec z.1 l⟩ : TangentBundle I M) := fun l => by
      simp only [totalSpaceMk_vec]
      exact (continuous_apply l).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have hre : Continuous fun z : OrientedFrameBundle o × Circle => (z.2 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have him : Continuous fun z : OrientedFrameBundle o × Circle => (z.2 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    refine hb.prodMk (continuous_pi fun k => ?_)
    show Continuous fun z : OrientedFrameBundle o × Circle =>
      (⟨z.1.1.1, rotatedVec z.1 i j z.2 k⟩ : TangentBundle I M)
    unfold rotatedVec
    split_ifs
    · exact Bundle.continuous_totalSpace_smul_add_smul (F := E)
        (E := (TangentSpace I : M → Type _)) hb hre him (hv i) (hv j)
    · exact Bundle.continuous_totalSpace_smul_add_smul (F := E)
        (E := (TangentSpace I : M → Type _)) hb him.neg hre (hv i) (hv j)
    · exact hv k

@[simp]
theorem rotateMap_apply (i j : Fin (finrank ℝ E)) (h : i ≠ j) (p : OrientedFrameBundle o)
    (z : Circle) : rotateMap i j h (p, z) = rotationLoop p i j h z :=
  rfl

/-- A half turn negates the first vector of the plane. -/
theorem vec_rotationLoop_neg_one_left (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : vec (rotationLoop p i j h (-1)) i = -vec p i := by
  rw [vec_rotationLoop, rotatedVec_left]
  simp
  rfl

/-- A half turn negates the second vector of the plane. -/
theorem vec_rotationLoop_neg_one_right (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : vec (rotationLoop p i j h (-1)) j = -vec p j := by
  rw [vec_rotationLoop, rotatedVec_right _ h]
  simp
  rfl

/-- A half turn keeps the other vectors. -/
theorem vec_rotationLoop_neg_one_of_ne (p : OrientedFrameBundle o) {i j k : Fin (finrank ℝ E)}
    (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) : vec (rotationLoop p i j h (-1)) k = vec p k :=
  rotatedVec_of_ne p hi hj _

/-- Two half turns of one plane give the frame back. -/
theorem rotationLoop_halfTurn_halfTurn (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : rotationLoop (rotationLoop p i j h (-1)) i j h (-1) = p := by
  refine ext_vec rfl fun m => ?_
  by_cases hi : m = i
  · subst hi
    rw [vec_rotationLoop_neg_one_left, vec_rotationLoop_neg_one_left]
    exact neg_neg (show E from vec p m)
  by_cases hj : m = j
  · subst hj
    rw [vec_rotationLoop_neg_one_right, vec_rotationLoop_neg_one_right]
    exact neg_neg (show E from vec p m)
  rw [vec_rotationLoop_neg_one_of_ne _ h hi hj, vec_rotationLoop_neg_one_of_ne _ h hi hj]

end Manifold.OrientedFrameBundle

end
