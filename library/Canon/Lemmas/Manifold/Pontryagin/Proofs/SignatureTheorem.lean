/-
The signature theorem for closed oriented four-manifolds, for the Pontryagin forms of tangent data.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom
import Canon.Lemmas.Manifold.SignatureFormula.SignatureTheorem

/-!
# The signature theorem in dimension four

The signature theorem for a manifold and for its class in the bordism group.

## Main results

* `Manifold.integral_form_eq_three_mul_signature`: the integral over one manifold.
* `Manifold.integral_form_eq_three_mul_signatureHom`: in terms of the class of the manifold.
-/

open scoped Manifold ContDiff
open BordismB BordismPresentation.Signature

noncomputable section

namespace Manifold

/-- **The signature theorem**: the Pontryagin integral of a closed oriented four-manifold is three
times its signature. -/
theorem integral_form_eq_three_mul_signature {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (V : BordismB.ClosedOrientedManifold 4)
    (D : TangentData (𝓡 4) V.carrier F) :
    integral (𝓡 4) V.orientation D.form = 3 * (BordismPresentation.Signature.signature V : ℝ) :=
  Supplements.integral_form_eq_three_mul_signature V.orientation D

/-- The signature theorem in terms of the class of the manifold. -/
theorem integral_form_eq_three_mul_signatureHom {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (V : BordismB.ClosedOrientedManifold 4)
    (D : TangentData (𝓡 4) V.carrier F) :
    integral (𝓡 4) V.orientation D.form = 3 * (signatureHom (BordismGroup.mk V) : ℝ) := by
  rw [integral_form_eq_three_mul_signature V D, signatureHom_mk]

end Manifold

end
