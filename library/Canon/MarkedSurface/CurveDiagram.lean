/-
Curve diagrams on marked surfaces: diagrams, ambient isotopy, crossings and their resolutions.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Basic

/-!
# Curve diagrams on marked surfaces

A marked surface is a surface `S` with a set `M` of marked points.  A curve diagram on it is a
finite collection of immersed loops and of immersed arcs ending at marked points, with only
transverse double points.  This file works with the image of such a collection, which is what
ambient isotopy, crossings, resolutions and the skein relations see: a diagram is a compact
subset `K` of `S` which near each of its points looks like a straight line, like two crossing
lines, or, at a marked point, like finitely many rays.  "Looks like" refers to topological
charts with values in the plane `ℂ` or in the closed upper half-plane; no parametrisation and
no smooth structure is part of the data.

Everything is stated for subsets of an arbitrary topological space `S` and an arbitrary set `M`
of marked points, of which a diagram contains only finitely many; that `S` is a surface and `M`
is finite are hypotheses for the users.

## Main definitions

* `MarkedSurface.IsCurveDiagram M K`: the subset `K` is a curve diagram.
* `MarkedSurface.AmbientIsotopic M K K'`: an isotopy of `S` that fixes the marked points
  carries `K` to `K'`.
* `MarkedSurface.IsCrossing M K p`: the point `p` is a crossing of `K`.
* `MarkedSurface.IsResolution M K p K₁ K₂`: `K₁` and `K₂` are the two resolutions of `K` at the
  crossing `p`.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The closed upper half-plane of `ℂ`, the local model of a surface at a boundary point. -/
def halfPlane : Set ℂ := {z | 0 ≤ z.im}

/-- The union of the two coordinate axes of `ℂ`, the local model of a transverse crossing. -/
def cross : Set ℂ := {z | z.re = 0 ∨ z.im = 0}

/-- The union of the closed rays that leave the origin of `ℂ` in the directions of the finite
set `dirs`. -/
def star (dirs : Finset ℂ) : Set ℂ := {z | ∃ u ∈ dirs, ∃ t : ℝ, 0 ≤ t ∧ z = t * u}

/-- Near the point `p` the subset `K` of `S` looks like the subset `A` of the plane: a
homeomorphism `e` from an open neighbourhood of `p` onto an open subset of `ℂ` sends `p` to `0`
and the part of `K` in the neighbourhood onto the part of `A` in the image. -/
def PlanarAt (K : Set S) (p : S) (A : Set ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧ e '' (K ∩ e.source) = A ∩ e.target

/-- Near the point `p` the subset `K` of `S` looks like the subset `A` of the closed upper
half-plane: a homeomorphism `e` from an open neighbourhood of `p` onto an open subset of the
half-plane sends `p` to `0` and the part of `K` in the neighbourhood onto the part of `A` in the
image.  Such a `p` lies on the boundary of the surface. -/
def HalfPlanarAt (K : Set S) (p : S) (A : Set ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph S halfPlane, p ∈ e.source ∧ (e p : ℂ) = 0 ∧
    e '' (K ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' A ∩ e.target

/-- The subset `K` of `S` is a *curve diagram* on the marked surface `(S, M)`: `K` is compact;
near a point of `K` that is not marked, `K` is a line or two crossing lines in a planar chart;
near a marked point of `K`, at least one and finitely many strands of `K` end there, which in a
planar chart (a puncture) or in a half-planar chart (a marked point on the boundary, the strands
pointing inwards) are rays from the origin; and only finitely many marked points lie on `K`, so
that finitely many strands end at marked points.

This is the local shape of the image of an immersed compact `1`-manifold whose boundary points
go to marked points, whose interior avoids the marked points and the boundary of `S`, and whose
only multiple points are transverse double points; the immersion is not part of the data.  The
empty set is a curve diagram, and components are not ordered or oriented.

See more: thurston-positive-basis-skein p.2
Convention: a diagram is recorded by its image, given by topological charts; the compact immersed 1-manifold (finitely many loops and arcs) is not part of the data; `M` is any set, finite in the source, and finitely many marked points lie on a diagram; strands at a marked point leave it in distinct directions. -/
structure IsCurveDiagram (M K : Set S) : Prop where
  /-- The diagram is compact. -/
  isCompact : IsCompact K
  /-- Away from the marked points the diagram is locally a line or a transverse crossing. -/
  unmarked : ∀ p ∈ K, p ∉ M → PlanarAt K p {z | z.im = 0} ∨ PlanarAt K p cross
  /-- At a marked point the diagram is locally a nonempty finite union of rays. -/
  marked : ∀ p ∈ K, p ∈ M → ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
    (PlanarAt K p (star dirs) ∨ ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt K p (star dirs)))
  /-- Only finitely many marked points lie on the diagram. -/
  finite_marked : (K ∩ M).Finite

/-- Two subsets `K`, `K'` of the marked surface `(S, M)` are *ambient isotopic*: there are
homeomorphisms `h t` of `S`, for `0 ≤ t ≤ 1`, depending continuously on `t`, each fixing every
marked point, with `h 0` the identity and `h 1` mapping `K` onto `K'`.

See more: thurston-positive-basis-skein p.2
Convention: an isotopy of the marked surface is a continuous family of homeomorphisms of `S`, starting at the identity, each of which fixes every marked point; for a finite `M` these are the isotopies of `S` that map `M` to itself. -/
def AmbientIsotopic (M K K' : Set S) : Prop :=
  ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
    h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 '' K = K'

/-- The point `p` is a *crossing* of the diagram `K` on the marked surface `(S, M)`: it lies on
`K`, is not marked, and `K` is two crossing lines in a planar chart at `p`.

See more: thurston-positive-basis-skein p.3 -/
def IsCrossing (M K : Set S) (p : S) : Prop :=
  p ∈ K ∧ p ∉ M ∧ PlanarAt K p cross

/-- A smoothing of the cross: the two axes outside the open square `|re z| + |im z| < 1`,
together with two opposite sides of that square, those in the quadrants where `ε * (re z * im z)`
is nonnegative.  For `ε = 1` these are the sides that join `1` to `i` and `-1` to `-i`; for
`ε = -1` those that join `1` to `-i` and `-1` to `i`. -/
def smoothing (ε : ℝ) : Set ℂ :=
  {z | (1 ≤ |z.re| + |z.im| ∧ z ∈ cross) ∨ (|z.re| + |z.im| = 1 ∧ 0 ≤ ε * (z.re * z.im))}

/-- The subsets `K₁` and `K₂` are the two *resolutions* of the diagram `K` at its crossing `p`:
in a planar chart at `p` whose image contains the closed square `|re z| + |im z| ≤ 1`, on which
no marked point lies, `K` is the cross and `K₁`, `K₂` are its two smoothings, and outside the
chart the three sets agree.  A single resolution of `K` at `p` is a set `K₁` for which some `K₂`
makes the relation hold.

See more: thurston-positive-basis-skein p.3
Convention: the relation holds of the two resolutions of a crossing together, as relation (C) uses them, and a resolution is a member of such a pair; each replaces the cross in a square around the crossing by two opposite sides of the square, and exchanging the two gives the same relation. -/
def IsResolution (M K : Set S) (p : S) (K₁ K₂ : Set S) : Prop :=
  ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
    {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target ∧
    (∀ x ∈ e.source ∩ M, 1 < |(e x).re| + |(e x).im|) ∧
    e '' (K ∩ e.source) = cross ∩ e.target ∧
    e '' (K₁ ∩ e.source) = smoothing 1 ∩ e.target ∧
    e '' (K₂ ∩ e.source) = smoothing (-1) ∩ e.target ∧
    K₁ \ e.source = K \ e.source ∧ K₂ \ e.source = K \ e.source

end MarkedSurface
