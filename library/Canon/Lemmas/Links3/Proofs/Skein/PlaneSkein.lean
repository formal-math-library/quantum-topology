import Canon.Bridge.Proofs.Export.Invariant.SphereFour.CircleStabiliser
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Published3.Skein.PuncturedPlane

/-!
# The skein algebra of the plane without three points

The proofs about the sphere with four holes use the skein algebra of the plane without the points
`-1`, `0` and `1`, of links given by curves with vector fields. It is isomorphic to the official
skein algebra of this punctured plane, and the skein of a curve goes to the class of the curve.

## Main statement

* `Published3.Links.PlaneSkein.exists_algEquiv_puncturedPlaneSkein`
-/

open scoped Manifold
open Canon.FourPuncturedSphere Canon.QuantumRep

namespace Published3.Links.PlaneSkein

/-- **The skein algebras of the plane without three points** are isomorphic, by an isomorphism that
takes the skein of every simple closed curve to its class. -/
theorem exists_algEquiv_puncturedPlaneSkein (A : ℂˣ) :
    ∃ Φ : Export.SphereFour.PlaneSkein A ≃ₐ[ℂ] PuncturedPlaneSkein points ℂ A,
      ∀ γ : Canon.SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points),
        Φ (γ.skein _ ℂ A) = Skein.curveClass
          (planeOrientation.restrictOpens (puncturedPlane points)) ℂ A γ.range := by
  have key : ∀ o : Canon.ManifoldOrientation 𝓘(ℝ, ℂ) (puncturedOpens points),
      (planeOrientation.restrictOpens (puncturedPlane points)).toOther = o →
      ∃ Φ : Canon.SkeinAlgebra o ℂ A ≃ₐ[ℂ] PuncturedPlaneSkein points ℂ A,
        ∀ γ : Canon.SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points),
          Φ (γ.skein o ℂ A) = Skein.curveClass
            (planeOrientation.restrictOpens (puncturedPlane points)) ℂ A γ.range := by
    rintro _ rfl
    exact ⟨Skein.OtherBridge.skeinAlgebraEquiv ℂ A _ Complex.finrank_real_complex, fun γ =>
      Skein.OtherBridge.algEquivOfThickens_skein _ _ _ γ⟩
  exact key _ (Manifold.Orientation.toOther_restrictOpens planeOrientation (puncturedPlane points))

end Published3.Links.PlaneSkein
