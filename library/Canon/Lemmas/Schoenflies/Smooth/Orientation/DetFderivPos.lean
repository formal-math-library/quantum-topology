/-
The Jacobian has one sign.
-/
import Canon.Lemmas.Schoenflies.Smooth.Orientation
import Canon.Lemmas.Schoenflies.Smooth.Sphere

/-!
# The Jacobian has one sign

## Main results

* `Schoenflies.det_fderiv_pos_of_pos`: the determinant is positive off the origin as soon as it
  is positive at one point.
* `Schoenflies.det_fderiv_pos_of_shell`: the same when the homeomorphism agrees near the unit
  sphere with a map of positive determinant.
* `Schoenflies.det_fderiv_unitInversion_neg`: the inversion reverses the orientation.
* `Schoenflies.exists_reflection`: a linear isometry of determinant `-1`.
* `Schoenflies.exists_homeomorph_det_pos_of_inversion`: the corrected homeomorphism.
-/
