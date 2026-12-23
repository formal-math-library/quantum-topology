import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialSurface

/-!
# Boundary slopes of knots

A boundary slope of a knot is the slope of the boundary circles of an essential surface in its
exterior.
-/

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The surface `S` has boundary slope `s` on the torus boundary of the exterior of a tube: it is
essential and locally flat, it meets that torus, and each of the circles in which it meets it is a
simple closed curve in the isotopy class `s`.

-/
structure HasBoundarySlope {τ : SolidTorus → X} (hτ : IsTube τ) (S : Set (knotExterior τ))
    (s : Slope) : Prop where
  isEssentialSurface : IsEssentialSurface S
  meets_torus : (hτ.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty
  isRepresentedBy : ∀ x ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' S,
    s.IsRepresentedBy (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' S) x)
  isLocallyFlat : ∀ p ∈ S, ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
    p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0

/-- The `r = p / q` whose slope `± (p μ + q λ)` has a property in the exterior of some
orientation-preserving Seifert-framed tube about `K`, for its meridian `μ` and longitude `λ`. -/
def slopesInPreferredTubes (K : Set SphereThree)
    (P : ∀ {τ : SolidTorus → SphereThree}, IsTube τ → Slope → Prop) : Set (OnePoint ℚ) :=
  {r | ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ),
    IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ tubeCore τ = K ∧ P hτ (Slope.ofRat r)}

/-- The boundary slopes of a knot in the 3-sphere: the `p / q` such that some essential surface
in the exterior has all boundary circles in the class `± (p μ + q λ)`, for the meridian `μ` and
the preferred longitude `λ`.

-/
def boundarySlopes (K : Set SphereThree) : Set (OnePoint ℚ) :=
  slopesInPreferredTubes K fun hτ s => ∃ S, HasBoundarySlope hτ S s

/-- The surface is of the kind whose slopes are the orientable ones: it is connected, two-sided
and boundary π₁-injective. -/
def IsOrientableSlopeSurface (S : Set X) : Prop :=
  IsConnected S ∧ IsTwoSided S ∧ IsBoundaryPi1Injective S

/-- The slopes of boundary circles of connected, orientable, incompressible and
boundary-incompressible surfaces with non-empty boundary in the exterior of a knot in the
3-sphere, read by the meridian and the preferred longitude.

-/
def orientableBoundarySlopes (K : Set SphereThree) : Set (OnePoint ℚ) :=
  slopesInPreferredTubes K fun hτ s => ∃ S, IsOrientableSlopeSurface S ∧ HasBoundarySlope hτ S s

end Canon
