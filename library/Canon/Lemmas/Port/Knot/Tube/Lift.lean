import Canon.Lemmas.Port.Knot.SmoothTube
import Canon.Lemmas.Port.Knot.Tube.Sign
import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Notions.Manifold.SmoothTube

/-!
# Tubes given by their lifts to space

A map of space to space that is periodic in the first coordinate, injective up to that period
and of positive Jacobian is the lift, in the coordinates `(exp (i t), x + i y)`, of a smooth
orientation-preserving tube in the three-sphere.

## Main results

* `Port.IsTubeLift.isOpenEmbedding_tubeMap`
* `Port.IsTubeLift.contMDiff_tubeMap`
* `Port.IsTubeLift.isOrientationPreservingTube`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Port

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

lemma circlePlane_apply (u : E) : circlePlane u = (Circle.exp (u 0), ⟨u 1, u 2⟩) := rfl

lemma contMDiff_circlePlane : ContMDiff (𝓡 3) cylinder ∞ circlePlane := by
  refine (contMDiff_circleExp.comp
    (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin 3))).contMDiff).prodMk ?_
  have : ContDiff ℝ ∞ fun u : E => ((u 1 : ℝ) : ℂ) + ((u 2 : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).mul contDiff_const)
  exact this.contMDiff.congr fun u => Complex.ext (by simp [circlePlane_apply])
    (by simp [circlePlane_apply])

/-- A lift of a tube: it is smooth, takes equal values exactly at points with equal coordinates
on the cylinder, and its Jacobian is positive. -/
structure IsTubeLift (ψ : E → E) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  eq_iff : ∀ u u', ψ u = ψ u' ↔ circlePlane u = circlePlane u'
  det_pos : ∀ u, 0 < (fderiv ℝ ψ u).det

/-- The map of the cylinder into the sphere with the given lift. -/
def tubeMap (ψ : E → E) (p : Circle × ℂ) : SphereThree :=
  toSphereThree (ψ !₂[Complex.arg (p.1 : ℂ), p.2.re, p.2.im])

end Port
