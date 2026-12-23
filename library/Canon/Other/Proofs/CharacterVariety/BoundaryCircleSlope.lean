import Canon.Other.Proofs.CharacterVariety.BoundaryClass
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Other.Proofs.Manifold.Tube

/-!
# The slope of the boundary circles of a surface in a knot exterior

The boundary slope of a properly embedded surface in the exterior of a knot in the 3-sphere, read
off the classes of its boundary circles in the canonical meridian and longitude, without asking
that the surface be essential.
-/

noncomputable section

namespace Canon.CharacterVariety

/-- The boundary slope of the surface `S` in the exterior of a knot in the 3-sphere is `p / q`,
for coprime `p` and `q`: the tube about the knot, orientation preserving and Seifert framed, gives
the canonical meridian `μ` and longitude `λ`, the surface is properly embedded and meets the boundary torus, and each of its boundary
circles, the components of its trace there, has up to sign the class of the curve `p μ + q λ`.


-/
structure HasBoundaryCircleSlope {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hor : IsOrientationPreservingTube τ) (hfr : IsSeifertFramed τ)
    (S : Set (knotExterior τ)) (p q : ℤ) : Prop where
  isProperlyEmbeddedSurface : IsProperlyEmbeddedSurface S
  isCoprime : IsCoprime p q
  meets_torus : (hτ.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty
  hasClass : ∀ x ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' S,
    HasClassUpToSign (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' S) x)
      (torusBaseClass p q)

end Canon.CharacterVariety
