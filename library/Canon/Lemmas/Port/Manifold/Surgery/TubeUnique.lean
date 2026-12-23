import Canon.Lemmas.Port.Knot.FramingHomotopy
import Canon.Lemmas.Port.Knot.TubularNeighbourhood
import Canon.Lemmas.Port.Knot.FramingNumber
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Port.Knot.Isotopies
import Canon.Lemmas.Port.Knot.IsotopyExtension
import Canon.Lemmas.Port.Knot.Move
import Canon.Lemmas.Port.Knot.SphereChart
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.Sphere.ChartOrientation

/-!
# Uniqueness of tubes with given framings

Tubes around one link with the same framings agree near the cores after an isotopy with compact
support at its end and, possibly, conjugation of the discs of some of them.

## Main results

* `Port.Link.HasTubeFramings.framingNumber_eq`
* `Port.Link.HasTubeFramings.exists_hasTubeGerm`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Port.Link

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link} {τ τ' : Fin L.numComponents → ℝ × ℂ → E}

/-- The determinant of three vectors of space. -/
def frameDet (a b c : E) : ℝ := Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp])

/-- The determinant is linear in its last vector. -/
lemma frameDet_add_smul (a b c c' : E) (x y : ℝ) :
    frameDet a b (x • c + y • c') = x * frameDet a b c + y * frameDet a b c' := by
  simp [frameDet, Matrix.det_fin_three]
  ring

/-- With the normal vector of the first two the determinant is positive. -/
lemma frameDet_normalVector_pos {a b : E} (ha : a ≠ 0) (hb : ∀ c : ℝ, b ≠ c • a) :
    0 < frameDet a b (normalVector a b) := by
  have hn : normalVector a b ≠ 0 := fun h =>
    one_ne_zero (frame_independent ha hb (a := 0) (b := 0) (c := 1) (by simp [h])).2.2
  have : frameDet a b (normalVector a b) = normalVector a b 0 ^ 2 + normalVector a b 1 ^ 2 +
      normalVector a b 2 ^ 2 := by
    simp [frameDet, normalVector, Matrix.det_fin_three, cross_apply]
    ring
  rw [this]
  by_contra h
  refine hn ?_
  ext i
  have h0 := sq_nonneg (normalVector a b 0)
  have h1 := sq_nonneg (normalVector a b 1)
  have h2 := sq_nonneg (normalVector a b 2)
  fin_cases i <;> refine (pow_eq_zero_iff two_ne_zero).1 ?_ <;> simp <;> nlinarith

/-- The linear map of `ℝ × ℂ` sending the coordinate vectors to three given vectors. -/
def frameMap (a b c : E) : ℝ × ℂ →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E (ContinuousLinearMap.fst ℝ ℝ ℂ) a +
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) b +
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) c

/-- The map of the solid torus that is affine on each disc, with the two given fields. -/
def frameTube (γ V W : ℝ → E) (p : ℝ × ℂ) : E := γ p.1 + p.2.re • V p.1 + p.2.im • W p.1

/-- The image of the first unit normal vector under the derivative of tubes along the cores. -/
def normalField (τ : Fin L.numComponents → ℝ × ℂ → E) (z : ℂ) (i : Fin L.numComponents)
    (t : ℝ) : E := fderiv ℝ (τ i) (t, 0) (0, z)

end Port.Link

end
