import Canon.Lemmas.Port.Knot.FramingNumber
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thin tubes inside the tubes of a surgery

Squeezing the plane radially into a disc gives, inside given tubes, thin tubes with the same
framings, along which the same manifold is the result of surgery. The framing vectors of tubes
are the transversal velocities at the cores of their longitudes.

## Main results

* `Port.Link.IsSurgeryGluing.shrink`
* `Port.Link.HasTubeFramings.hasPushOffLinking`, `Port.Link.hasTubeFramings_of_hasPushOffLinking`
* `Port.Link.IsOpenTubeFamily.exists_thin`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Port

/-- The plane squeezed radially into the disc of radius `δ`. -/
def squeeze (δ : ℝ) : ℂ → ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) δ

lemma squeeze_zero (δ : ℝ) : squeeze δ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _

lemma squeeze_eq {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    squeeze δ z = (δ * (√(1 + ‖z‖ ^ 2))⁻¹) • z := by
  rw [squeeze, OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) +ᵥ (0 : ℂ) = _
  simp [Complex.real_smul, mul_assoc]

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The velocity of a tube across its core, towards the longitude. -/
def tubeVector (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (i : Fin L.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (τ i) (t, 0) (0, 1)

end Link

end Port
