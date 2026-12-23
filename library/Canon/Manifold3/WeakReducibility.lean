/-
Smooth discs in the pieces of Heegaard splittings, reducibility, weak reducibility, and closed
incompressible surfaces.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.HeegaardSplitting
import Canon.Manifold3.Irreducible
import Canon.Surface.Basic
import Canon.Surface.Curve
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Complex.Basic

/-!
# Reducible and weakly reducible splittings, closed incompressible surfaces

Everything is smooth and lives in a three-manifold `M` charted on `ℝ³`.  A disc is recorded by
its image and its boundary circle, both subsets of `M`.  A piece `H` of a splitting is a subset of
`M` whose boundary is its frontier, as in `Manifold3.IsSmoothHeegaardSplitting`.  A manifold with
boundary enters through its interior: there a compression body is taken without its inner boundary,
and its frontier is its outer boundary.

## Main definitions

* `Manifold3.IsSmoothDisc D C`: `D` is a smoothly embedded closed disc with boundary circle `C`.
* `Manifold3.IsEssentialDiscIn H D`: `D` is an essential disc of the piece `H`.
* `Manifold3.IsReducibleSplitting H₁ H₂`: essential discs of the two pieces have one boundary.
* `Manifold3.IsWeaklyReducibleSplitting H₁ H₂`: essential discs of the two pieces have disjoint
  boundaries.
* `Manifold3.IsCompressingDisc S D`: `D` compresses the surface `S`.
* `Manifold3.IsSmoothSurface S`: `S` is a smooth surface without boundary in `M`.
* `Manifold3.IsClosedIncompressibleSurface S`: `S` is a closed connected orientable surface of
  positive genus, smooth in `M`, with no compressing disc.
* `Manifold3.IsClosedHaken M`: `M` is compact, connected, orientable, irreducible and contains
  such a surface.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The subset `D` of the smooth three-manifold `M` is a smoothly embedded closed disc with
boundary circle `C`: some map `f : ℂ → M`, smooth near the closed unit disc, injective on it and
with injective differential at each of its points, carries the closed unit disc onto `D` and the
unit circle onto `C`.

See more: standard textbooks
Convention: the embedding of the closed disc is given with a smooth extension to a neighbourhood in the plane, which a smooth map of a manifold with boundary into one without boundary always has; only the values of `f` near the closed disc matter. -/
def IsSmoothDisc (D C : Set M) : Prop :=
  ∃ f : ℂ → M,
    (∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) ∧
    InjOn f (closedBall (0 : ℂ) 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) ∧
    f '' closedBall (0 : ℂ) 1 = D ∧ f '' sphere (0 : ℂ) 1 = C

/-- The subset `D` is an essential disc of the piece `H`: a smoothly embedded disc contained in
`H`, meeting the boundary of `H` exactly in its boundary circle, which bounds no disc in the
boundary of `H`.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.6
Convention: the boundary of `H` is its frontier in `M`; a properly embedded disc is one whose boundary circle is its intersection with that boundary, no transversality asked, as it isotopes rel boundary to be transverse; a disc bounded in the surface is topologically embedded, which on a surface is the same. -/
def IsEssentialDiscIn (H D : Set M) : Prop :=
  IsSmoothDisc D (D ∩ frontier H) ∧ D ⊆ H ∧
    ¬ Surface.BoundsDisk (X := ↥(frontier H)) (Subtype.val ⁻¹' D)

/-- The splitting `(H₁, H₂)` is reducible: an essential disc of `H₁` and an essential disc of
`H₂` have the same boundary circle.  A splitting which is not reducible is irreducible.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.6
Convention: stated for any ordered pair of subsets and used together with `IsSmoothHeegaardSplitting`, so that both boundary circles lie on the common surface. -/
def IsReducibleSplitting (H₁ H₂ : Set M) : Prop :=
  ∃ D E : Set M, IsEssentialDiscIn H₁ D ∧ IsEssentialDiscIn H₂ E ∧
    D ∩ frontier H₁ = E ∩ frontier H₂

/-- The splitting `(H₁, H₂)` is weakly reducible: an essential disc of `H₁` and an essential disc
of `H₂` have disjoint boundary circles.  A splitting which is not weakly reducible is strongly
irreducible.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.6; moriah-boundary-primitive-manifolds p.1
Convention: stated for any pair of subsets; in a closed manifold used together with `IsSmoothHeegaardSplitting`; a manifold with boundary is given by its interior, each compression body less its inner boundary, so that its frontier is its outer boundary and its meridian discs are the same. -/
def IsWeaklyReducibleSplitting (H₁ H₂ : Set M) : Prop :=
  ∃ D E : Set M, IsEssentialDiscIn H₁ D ∧ IsEssentialDiscIn H₂ E ∧
    Disjoint (D ∩ frontier H₁) (E ∩ frontier H₂)

/-- The subset `D` is a compressing disc of the surface `S`: a smoothly embedded disc of `M`
meeting `S` exactly in its boundary circle, which bounds no disc in `S`.

See more: standard textbooks
Convention: a disc bounded in the surface is a topologically embedded one, which on a surface is the same; no transversality is asked along the boundary circle. -/
def IsCompressingDisc (S D : Set M) : Prop :=
  IsSmoothDisc D (D ∩ S) ∧ ¬ Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' D)

/-- The subset `S` is a smoothly embedded surface without boundary in `M`: each of its points has
a smooth chart of `M` in which `S` is the plane of the first two coordinates.

See more: standard textbooks
Convention: smoothness of the surface in `M` alone: closedness, connectedness and compactness are separate, and the empty set is one. -/
def IsSmoothSurface (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞,
    x ∈ Φ.source ∧ Φ '' (Φ.source ∩ S) = Φ.target ∩ TopManifold.coordPlane 3 2

/-- The subset `S` is a closed incompressible surface in `M`: a smoothly embedded closed,
connected, orientable surface of genus at least `1` with no compressing disc.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.6; moriah-boundary-primitive-manifolds p.1
Convention: an incompressible (or essential) surface of positive genus is taken connected, closed and orientable; the loop condition is by smooth discs, not by injectivity of π₁, and spheres are excluded by the genus. -/
def IsClosedIncompressibleSurface (S : Set M) : Prop :=
  IsSmoothSurface S ∧ (∃ g : ℕ, 1 ≤ g ∧ Surface.IsOfType ↥S g 0 0) ∧
    ∀ D : Set M, ¬ IsCompressingDisc S D

/-- The three-manifold `M` is irreducible and contains a closed connected orientable incompressible
surface of genus at least `1`: the two conditions that set Haken manifolds apart among the closed
connected orientable ones. -/
def IsIrreducibleWithSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop :=
  IsIrreducible M ∧ ∃ S : Set M, IsClosedIncompressibleSurface S

/-- The smooth Hausdorff three-manifold `M` is Haken, in the sense used for closed orientable
manifolds: it is compact, connected and orientable, it is irreducible, so every embedded sphere bounds a ball,
and it contains a closed connected orientable incompressible surface of genus at least `1`.

See more: standard textbooks
Convention: for closed manifolds only, the charts on ℝ³ leave no boundary; for manifolds with boundary see `Manifold3.IsHaken`, where surfaces with boundary are allowed. -/
def IsClosedHaken (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ Manifold.IsOrientableB (𝓡 3) M ∧ IsIrreducibleWithSurface M

end Manifold3
