/-
Zero-framed tubes of knots of the 3-sphere as Seifert-framed tubes on the circle.
-/
import Canon.Lemmas.Port.Compare.CircleTube
import Canon.Lemmas.Port.Compare.SphereOrientation

/-!
# Zero-framed tubes of knots of the 3-sphere

A tube of a knot that preserves the standard orientation of the 3-sphere and is zero-framed, read
on `S¹ × ℂ`, is a Seifert-framed oriented tube of the carrier of the knot.

## Main results

* `Knot.Tube.isSeifertFramedTube_sphere'`
-/

open Set Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A zero-framed orientation preserving tube of a knot is a Seifert-framed oriented tube. -/
theorem isSeifertFramedTube_sphere' (T : Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Port.IsSeifertFramedTube (Port.ManifoldOrientation.sphere 3) K.carrier
      (T.circleTube' 0) := by
  have h : range (K 0) = K.carrier := by
    ext x
    simp [Link.carrier, Fin.exists_fin_one]
  rw [← Manifold.toPort_sphereOrientation, ← h]
  exact T.isSeifertFramedTube_circleTube' hT h0 0

end Knot.Tube
