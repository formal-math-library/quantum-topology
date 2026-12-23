import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# The Euler characteristic of a surface per unit of its boundary

For an essential surface `S` in a knot exterior with boundary slope `a / b` the strong slope
conjecture compares the ratio `χ(S) / (|∂S| b)` with the linear term of the degree of the coloured
Jones polynomial.
-/

noncomputable section

namespace Canon

/-- The number `|∂S|` of circles in which a surface in the exterior of a tube meets the boundary
torus: the connected components of the trace of the surface on the torus.


-/
def numBoundaryCircles {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : IsTube τ)
    (S : Set (knotExterior τ)) : ℕ :=
  Nat.card (ConnectedComponents (hτ.isTubeFamily.boundaryTorus () ⁻¹' S))

/-- The number `χ(S) / (|∂S| b)` for a surface in the exterior of a tube and a slope with
denominator `b`.


-/
def surfaceRatio {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (S : Set (knotExterior τ))
    (r : ℚ) : ℚ :=
  (eulerCharacteristic S : ℚ) / ((numBoundaryCircles hτ S : ℚ) * (r.den : ℚ))

/-- In the exterior of the knot `K` there is an essential surface `S` all of whose boundary circles
have slope `r = a / b`, in lowest terms with `b > 0`, and with `χ(S) / (|∂S| b) = x`. The slope is
read in an orientation-preserving Seifert-framed tube about `K`; the surface may be one-sided or
disconnected, and its boundary is not empty. -/
def HasSurfaceOfSlopeAndRatio (K : Set SphereThree) (r x : ℚ) : Prop :=
  (r : OnePoint ℚ) ∈ slopesInPreferredTubes K fun hτ s =>
    ∃ S, HasBoundarySlope hτ S s ∧ surfaceRatio hτ S r = x

end Canon

end
