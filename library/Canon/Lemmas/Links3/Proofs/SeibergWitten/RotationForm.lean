/-
The form of a rotation of the spinor frame on the flat torus is its right Maurer–Cartan form.
-/
import Canon.Lemmas.Links3.Proofs.SeibergWitten.RightInvariantDerivative
import Canon.Lemmas.SeibergWitten.SpinRotation

/-!
# The form of a rotation of the spinor frame

A map from the flat three-torus to the unit quaternions rotates the frame of the spinor bundle. The
vectors by which the connection changes, one for each coordinate field, are the values of the
one-form `dg g⁻¹`.

## Main results

* `Published3.Links.RotationForm.imQ_rotationForm`
-/

open Quaternion SeibergWitten Manifold.FlatTorus
open scoped Manifold ContDiff

namespace Published3.Links.RotationForm

/-- **The form of a rotation of the spinor frame.** For a smooth map from the flat torus to the unit
quaternions the vector `rotationForm g i`, as an imaginary quaternion, is the value of `dg g⁻¹` on
the `i`-th coordinate field. -/
theorem imQ_rotationForm {g : Manifold.FlatTorus 3 → ℍ[ℝ]ˣ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ q, normSq (g q : ℍ[ℝ]) = 1) (i : Fin 3) (q : Manifold.FlatTorus 3) :
    imQ (rotationForm (fun y => (g y : ℍ[ℝ])) i q) =
      pullbackRightMaurerCartan (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g q ![torusFrame i q] :=
  imQ_mulFrameVec hg hg1 i q

end Published3.Links.RotationForm
