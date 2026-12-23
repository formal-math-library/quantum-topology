/-
Chains of crushings and subdivisions that end in a gluing that closes.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Basic
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Basic
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Gluing
import Canon.TopManifold.Closed

/-!
# Chains that certify a sphere

A chain of `k` steps goes from a gluing, by crushings along extreme crushing spheres and by
subdivisions of one tetrahedron, to a gluing that closes.  Every gluing that is crushed, and the
last one, is a closed manifold; a crushed one has signs and exact small cocycles.

## Main definition

* `NormalSurfaces.HasSphereChain`: a chain of a given number of steps.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing

namespace NormalSurfaces

/-- A chain of `k` steps from the gluing to one that closes. -/
inductive HasSphereChain : ℕ → ∀ {n : ℕ}, TetrahedralGluing (Fin n) → Prop
  /-- The gluing closes. -/
  | closes {n : ℕ} {g : TetrahedralGluing (Fin n)} :
      TopManifold.IsClosedManifold 3 g.space → Closes g → HasSphereChain 0 g
  /-- One tetrahedron is cut into eight. -/
  | subdivide {k n : ℕ} {g : TetrahedralGluing (Fin n)} (t : Fin n) (π : Equiv.Perm (Fin 4)) :
      HasSphereChain k (octagonSubdivision g t π) → HasSphereChain (k + 1) g
  /-- The gluing is crushed along an extreme crushing sphere. -/
  | crush {k n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ} :
      TopManifold.IsClosedManifold 3 g.space → HasSigns g → HasExactSmallCocycles g →
      IsExtremeSolution g.matchingEquations x → IsCrushingSphere g x →
      HasSphereChain k (crushed g x) → HasSphereChain (k + 1) g

end NormalSurfaces
