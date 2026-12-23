/-
Stabilisation of smooth Heegaard splittings.
-/
import Canon.Manifold3.HeegaardSplitting
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Stabilisation of Heegaard splittings

A boundary-parallel arc in the second handlebody of a splitting, together with a disc that it
cuts off, lies in a coordinate chart `ℝ³ → M` in which the first handlebody is the lower
half-space, the arc is the upper half of the circle `x² + z² = 1`, `y = 0`, and the disc is the
upper half of the disc it bounds.  The tube `(x² + z² - 1)² + y² ≤ 1/16`, `0 ≤ z` is a tubular
neighbourhood of that arc.  Stabilisation adds the tube to the first handlebody and rounds the
two corner circles.

## Main definitions

* `Manifold3.stabilisationModel χ`: the lower half-space with the tube added and the corners
  rounded by the profile `χ`.
* `Manifold3.IsStabilisation H₁ H₂ K₁ K₂`: the splitting `(K₁, K₂)` is obtained from `(H₁, H₂)`
  by adding such a handle to the first piece.
* `Manifold3.IsSurfaceStabilisation S T`: the surface `T` is obtained from the Heegaard surface
  `S` by one stabilisation, on either side.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The function `(x² + z² - 1)² + y² - 1/16`, negative exactly inside the standard tube about
the unit circle of the plane `y = 0`. -/
def stabilisationTube (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 0 ^ 2 + q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 - 1 / 16

/-- The lower half-space of `ℝ³` with the tube about the upper half circle added, rounded along
the two corner circles by the profile `χ`.  With `u = z` and `v` the tube function it consists of
the points with `u ≤ 0`, or `v ≤ 0`, or `u v ≤ χ (u + v)`.  For a nonincreasing smooth `χ` which
is positive at `0` and zero from `1/16` on, the boundary is a smooth surface, and the region
differs from the union of half-space and tube only where both `u` and `v` are below `1/16`. -/
def stabilisationModel (χ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 ≤ 0 ∨ stabilisationTube q ≤ 0 ∨
    q 2 * stabilisationTube q ≤ χ (q 2 + stabilisationTube q)}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The pair `(K₁, K₂)` is a stabilisation of the pair `(H₁, H₂)`: some diffeomorphism `φ` of
`ℝ³` onto an open subset of `M` reads `H₁` and `H₂` as the closed lower and upper half-spaces,
`K₁` is `H₁` with the image of the rounded half-space with a tube added, for some profile `χ` of
the rounding (smooth, nonincreasing, positive at `0`, zero from `1/16` on), and `K₂` is the closure
of the complement of `K₁`.  In this chart the arc `y = 0`, `x² + z² = 1`, `0 ≤ z` of `H₂` is
parallel to the boundary through the half disc below it, the tube is a closed tubular
neighbourhood of the arc, and the new first piece is the old one and the tube with corners
smoothed.

See more: abouzaid-manolescu-sheaf-theoretic-model p.32
Convention: stabilisation of splittings, as submanifolds; the drilled solid torus is unknotted: in a chart adapted to the disc, it is the round tube about a boundary-parallel arc; any admissible rounding of corners; no splitting hypothesis on `(H₁, H₂)`, a default outside the source's domain. -/
def IsStabilisation [IsManifold (𝓡 3) ∞ M] [T2Space M] (H₁ H₂ K₁ K₂ : Set M) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (χ : ℝ → ℝ),
    ContDiff ℝ ∞ χ ∧ Antitone χ ∧ 0 < χ 0 ∧ (∀ s, 1 / 16 ≤ s → χ s = 0) ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
      φ ⁻¹' H₁ = {q | q 2 ≤ 0} ∧ φ ⁻¹' H₂ = {q | 0 ≤ q 2} ∧
      K₁ = H₁ ∪ φ '' stabilisationModel χ ∧ K₂ = closure K₁ᶜ

/-- The surface `T` is a stabilisation of the Heegaard surface `S`: for some smooth splitting
with surface `S`, with its pieces taken in either order, `T` is the common boundary of the two
pieces of a stabilisation.

See more: abouzaid-manolescu-sheaf-theoretic-model p.32
Convention: stabilisation of Heegaard surfaces, as submanifolds, not of diagrams with curves: surfaces do not label their sides, so the solid torus may be drilled from either handlebody; it is unknotted, the tube about a boundary-parallel arc, so that both new pieces are again handlebodies. -/
def IsSurfaceStabilisation [IsManifold (𝓡 3) ∞ M] [T2Space M] (S T : Set M) : Prop :=
  ∃ (g : ℕ) (H₁ H₂ K₁ K₂ : Set M), IsSmoothHeegaardSplitting g H₁ H₂ ∧ H₁ ∩ H₂ = S ∧
    IsStabilisation H₁ H₂ K₁ K₂ ∧ K₁ ∩ K₂ = T

end Manifold3
