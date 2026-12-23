/-
Tests for boundary-incompressible subsets.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.BoundaryCompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Lemmas.Manifold3.DiscWithCore
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Manifold3.SpanningDisc

/-!
# Tests for `Manifold3.IsBoundaryIncompressible`

The notion speaks of the simple arcs of the subset with end points on its boundary: the
topological embeddings of the interval whose two end points are boundary points of the subset.
It asks that such an arc, if it can be moved into the boundary of the ambient space by a homotopy
during which its end points stay in that boundary, can be moved into the boundary of the subset,
inside the subset, by a homotopy during which its end points stay in the boundary of the subset.
A homotopy of this kind exists exactly when the arc is homotopic, with fixed end points, to a
path of the boundary, which gives the form of the notion with paths.  For a properly embedded
surface the boundary of the surface is its part on the boundary of the manifold, and the relative
form `Manifold3.IsBoundaryIncompressibleRel B S`, which tests all paths, implies the notion when
`B` is the boundary of the ambient space.

Examples: the spanning disc of the solid torus `D² × S¹`, the vertical annulus
`{1} × S¹ × [0, 1]` of the thickened torus `T² × [0, 1]`, and two closed surfaces in the solid
torus: the torus of radius `1 / 2`, and a torus that touches the boundary torus along a
longitude.  The second is not properly embedded, and for it the relative form with the boundary
of the solid torus fails.

Non-examples: the annulus `{(z, w) | re z = 0}` of the solid torus, which is parallel to the
boundary: the arc across it is embedded and can be pushed into the boundary torus, but not inside
the annulus into its boundary, because its end points lie on different boundary circles; the
annulus is nevertheless π₁-injective.  The compact Möbius band of the solid torus: its boundary
is a single circle, so the end points of the arc across it are joined in the boundary, but the
arc cannot be moved in the band into the boundary.

Only the simple arcs are tested: the spanning disc of the solid torus with the core circle
attached at its centre, which is not a surface, is boundary-incompressible, because an embedded
arc between two points of the boundary circle cannot run round the core circle; the loop that
does so can be pushed into the boundary torus, but not, inside the subset, into the boundary
circle, so the condition would fail if it were asked of all paths.

Properties: a subset that misses the boundary of the ambient space, or has no boundary of its
own, is boundary-incompressible, and so is every subset when the ambient boundary is empty; so is
a subset for which the condition holds for all paths between its boundary points, such as a
simply connected subset with path-connected boundary, and a properly embedded retract of the
ambient space under a retraction that preserves the boundary; in a Hausdorff space the arcs are
the injective paths; the condition holds in particular for the properly embedded arcs, whose
interior misses the boundary; for properly embedded surfaces the condition can be stated with
the part of the surface on the boundary of the manifold, or with singular boundary-compressing
discs; it is invariant under homeomorphisms.
-/

namespace Manifold3

namespace BoundaryIncompressibleSanity

open Topology unitInterval

section Properties

variable {M : Type*} [TopologicalSpace M]

/-- The form with paths and fixed end points: a subset `S` is boundary-incompressible exactly
when every embedded path of `S` between two boundary points of `S` that is homotopic in the
ambient space, with fixed end points, to a path of the boundary of that space is homotopic in
`S`, with fixed end points, to a path of the boundary of `S`.  The tracks of the end points under
a homotopy that moves them in the boundary are added to the final path. -/
theorem isBoundaryIncompressible_iff_forall_path_homotopic {S : Set M} :
    IsBoundaryIncompressible S ↔
      ∀ (x y : S) (α : Path x y), IsEmbedding α → x ∈ TopManifold.boundary 2 S →
        y ∈ TopManifold.boundary 2 S →
        (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
          (α.map continuous_subtype_val).Homotopic β) →
        ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' :=
  isBoundaryIncompressible_iff_forall_path

/-- If the boundary of the ambient space is the set `B` and the boundary of the subset `S` is its
part in `B`, then `S` is boundary-incompressible as soon as it is incompressible relative to `B`:
the relative form tests every path with end points in `B`, the notion the simple arcs. -/
theorem isBoundaryIncompressible_of_rel {B S : Set M} (hB : TopManifold.boundary 3 M = B)
    (hS : TopManifold.boundary 2 S = Subtype.val ⁻¹' B) (h : IsBoundaryIncompressibleRel B S) :
    IsBoundaryIncompressible S :=
  h.isBoundaryIncompressible hB hS

/-- A subset is boundary-incompressible as soon as every path in it between two of its boundary
points, embedded or not, that is homotopic in the ambient space into the boundary of that space
is homotopic in the subset into its boundary. -/
theorem isBoundaryIncompressible_of_forall_path' {S : Set M}
    (h : ∀ (x y : S) (α : Path x y), x ∈ TopManifold.boundary 2 S →
      y ∈ TopManifold.boundary 2 S →
      (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
        (α.map continuous_subtype_val).Homotopic β) →
      ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β') :
    IsBoundaryIncompressible S :=
  isBoundaryIncompressible_of_forall_path h

/-- For a properly embedded surface, the case of the sources, the boundary of the surface is its
part on the boundary of the ambient manifold: the surface is boundary-incompressible exactly when
every arc embedded in it with its two end points on the boundary of the manifold, and homotopic
in the manifold into that boundary, is homotopic in the surface into the part of the surface on
that boundary. -/
theorem isBoundaryIncompressible_iff_of_isProperSubmanifold' {S : Set M}
    (h : TopManifold.IsProperSubmanifold 3 2 S) :
    IsBoundaryIncompressible S ↔
      ∀ (x y : S) (α : Path x y), IsEmbedding α → (x : M) ∈ TopManifold.boundary 3 M →
        (y : M) ∈ TopManifold.boundary 3 M →
        (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
          (α.map continuous_subtype_val).Homotopic β) →
        ∃ β' : Path x y, (∀ t, (β' t : M) ∈ TopManifold.boundary 3 M) ∧ α.Homotopic β' :=
  isBoundaryIncompressible_iff_forall_arc rfl h.boundary_subtype

/-- In a Hausdorff space the arcs of the notion are the injective paths: a boundary-incompressible
subset satisfies the condition for every injective path between two of its boundary points. -/
theorem exists_homotopic_of_isBoundaryIncompressible_of_injective [T2Space M] {S : Set M}
    (h : IsBoundaryIncompressible S) {x y : S} (α : Path x y) (hinj : Function.Injective α)
    (hx : x ∈ TopManifold.boundary 2 S) (hy : y ∈ TopManifold.boundary 2 S)
    (hβ : ∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
      (α.map continuous_subtype_val).Homotopic β) :
    ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' :=
  h.exists_homotopic_of_injective α hinj hx hy hβ

/-- The condition for properly embedded arcs, in the contrapositive form: in a
boundary-incompressible subset, an embedded arc that meets the boundary of the subset exactly in
its two end points, and is not homotopic in the subset, with fixed end points, to a path of that
boundary, is not homotopic in the ambient space, with fixed end points, to a path of the boundary
of that space. -/
theorem not_homotopic_of_isBoundaryIncompressible_of_properArc {S : Set M}
    (h : IsBoundaryIncompressible S) {x y : S} (α : Path x y) (hemb : IsEmbedding α)
    (hα : ∀ t, α t ∈ TopManifold.boundary 2 S ↔ t = 0 ∨ t = 1)
    (hS : ¬ ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β') :
    ¬ ∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
      (α.map continuous_subtype_val).Homotopic β := fun hβ =>
  hS (isBoundaryIncompressible_iff_forall_path.1 h x y α hemb
    (α.source ▸ (hα 0).2 (Or.inl rfl)) (α.target ▸ (hα 1).2 (Or.inr rfl)) hβ)

/-- A subset that misses the boundary of the ambient space, such as a surface in the interior, is
boundary-incompressible: none of its arcs can be pushed into that boundary with fixed end
points. -/
theorem isBoundaryIncompressible_of_disjoint_boundary {S : Set M}
    (h : Disjoint S (TopManifold.boundary 3 M)) : IsBoundaryIncompressible S :=
  isBoundaryIncompressible_of_disjoint h

/-- In a space with empty boundary, such as a closed 3-manifold, every subset is
boundary-incompressible. -/
theorem isBoundaryIncompressible_of_boundary_eq_empty' (hM : TopManifold.boundary 3 M = ∅)
    (S : Set M) : IsBoundaryIncompressible S :=
  isBoundaryIncompressible_of_boundary_eq_empty hM S

/-- A subset without boundary points of its own, such as a closed surface, is
boundary-incompressible: it has no arc with end points on its boundary. -/
theorem isBoundaryIncompressible_of_boundary_subtype_eq_empty' {S : Set M}
    (h : TopManifold.boundary 2 S = ∅) : IsBoundaryIncompressible S :=
  isBoundaryIncompressible_of_boundary_subtype_eq_empty h

/-- A simply connected subset with path-connected boundary, such as a disc, is
boundary-incompressible. -/
theorem isBoundaryIncompressible_of_simplyConnectedSpace {S : Set M} [SimplyConnectedSpace S]
    (h : IsPathConnected (TopManifold.boundary 2 S)) : IsBoundaryIncompressible S := by
  refine isBoundaryIncompressible_of_forall_path fun x y α hx hy _ => ?_
  have hj := h.joinedIn x hx y hy
  exact ⟨hj.somePath, hj.somePath_mem, SimplyConnectedSpace.paths_homotopic _ _⟩

/-- A properly embedded surface that is a retract of the ambient manifold is
boundary-incompressible if the retraction maps the boundary of the manifold into itself: the
retraction pushes a homotopy into the surface. -/
theorem isBoundaryIncompressible_of_retraction {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (r : M → M) (hr : Continuous r)
    (hrS : ∀ x, r x ∈ S) (hfix : ∀ x ∈ S, r x = x)
    (hrB : ∀ x ∈ TopManifold.boundary 3 M, r x ∈ TopManifold.boundary 3 M) :
    IsBoundaryIncompressible S :=
  (isBoundaryIncompressibleRel_of_retraction r hr hrS hfix
    hrB).isBoundaryIncompressible_of_isProperSubmanifold hS rfl

/-- The form with discs, for a properly embedded surface `S`: it is boundary-incompressible
exactly when, for every embedded arc `α` of `S` and every continuous map `g` of the closed disc (a
singular boundary-compressing disc) that restricts on the upper half of the unit circle to `α`
and maps the lower half into the boundary of the manifold, the arc `α` is homotopic in `S`, with
fixed end points, to an arc of `S` on that boundary. -/
theorem isBoundaryIncompressible_iff_forall_disc {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    IsBoundaryIncompressible S ↔
      ∀ (x y : S) (α : Path x y), IsEmbedding α →
        ∀ g : C(Metric.closedBall (0 : ℂ) 1, M),
        (∀ t : I, g ⟨(Circle.exp (Real.pi * t) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ = α t) →
        (∀ t : I, g ⟨(Circle.exp (-(Real.pi * t)) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ ∈ TopManifold.boundary 3 M) →
        ∃ β' : Path x y, (∀ t, (β' t : M) ∈ TopManifold.boundary 3 M) ∧ α.Homotopic β' :=
  isBoundaryIncompressible_iff_forall_arc_disc rfl hS.boundary_subtype

/-- Boundary-incompressibility is invariant under homeomorphisms. -/
theorem isBoundaryIncompressible_image_homeomorph_iff {N : Type*} [TopologicalSpace N]
    (e : M ≃ₜ N) {S : Set M} :
    IsBoundaryIncompressible (e '' S) ↔ IsBoundaryIncompressible S :=
  isBoundaryIncompressible_image_iff e

end Properties

section Examples

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹`. -/
def spanningDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1}

/-- The annulus `{(z, w) | re z = 0}` of the solid torus `D² × S¹`: the vertical diameter of the
disc times the circle.  It is parallel to either half of the boundary torus. -/
def diameterAnnulus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | (p.1 : ℂ).re = 0}

/-- The vertical annulus `{1} × S¹ × [0, 1]` of the thickened torus `T² × [0, 1]`. -/
def verticalAnnulus : Set ((Circle × Circle) × unitInterval) := {p | p.1.1 = 1}

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹`, a closed surface in the interior,
parallel to the boundary torus. -/
def halfTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ)‖ = 1 / 2}

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus `D² × S¹`, a closed surface
that touches the boundary torus along the longitude `{1} × S¹`. -/
def tangentTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ) - 1 / 2‖ = 1 / 2}

/-- The compact Möbius band of the solid torus `D² × S¹`: the points `(r u, u²)` for a real number
`r` and a point `u` of the circle.  Its boundary is the circle of the points `(u, u²)`. -/
def moebiusBand : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2}

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹` together with the core circle
`{0} × S¹`, which meets the disc in its centre `(0, 1)`.  It is not a surface. -/
def discWithCore : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1 ∨ (p.1 : ℂ) = 0}

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹`, the exterior of the unknot, is
boundary-incompressible. -/
theorem solidTorus_spanningDisc_isBoundaryIncompressible :
    IsBoundaryIncompressible spanningDisc :=
  SolidTorus.isBoundaryIncompressibleRel_spanningDisc.isBoundaryIncompressible_of_isProperSubmanifold
    (isProperSubmanifold_meridianDisc 1) TopManifold.boundary_solidTorus

/-- The vertical annulus `{1} × S¹ × [0, 1]` of the thickened torus `T² × [0, 1]` is
boundary-incompressible: the thickened torus retracts onto it, each end into itself, and its two
boundary circles are its parts on the two ends. -/
theorem thickTorus_verticalAnnulus_isBoundaryIncompressible :
    IsBoundaryIncompressible verticalAnnulus :=
  (isBoundaryIncompressibleRel_of_retraction (fun p => ((1, p.1.2), p.2)) (by fun_prop)
    (fun _ => rfl) (fun p hp => Prod.ext (Prod.ext (Eq.symm hp) rfl) rfl)
    (fun _ hp => hp)).isBoundaryIncompressible TopManifold.boundary_torus_prod_unitInterval
    boundary_verticalAnnulus

/-- A closed surface in the interior is boundary-incompressible: the torus of radius `1 / 2` in
the solid torus `D² × S¹`, which is parallel to the boundary torus, does not meet that boundary,
so none of its arcs can be pushed into it with fixed end points. -/
theorem solidTorus_halfTorus_isBoundaryIncompressible : IsBoundaryIncompressible halfTorus := by
  refine isBoundaryIncompressible_of_disjoint (Set.disjoint_left.2 fun p hp hb => ?_)
  rw [TopManifold.boundary_solidTorus] at hb
  have h1 : ‖(p.1 : ℂ)‖ = 1 / 2 := hp
  have h2 : ‖(p.1 : ℂ)‖ = 1 := hb
  rw [h1] at h2
  norm_num at h2

/-- A closed surface that touches the boundary of the manifold is boundary-incompressible as
well: the torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus `D² × S¹` meets the boundary
torus along the longitude `{1} × S¹`, but it has no boundary points of its own, so the condition
asks nothing of its arcs. -/
theorem solidTorus_tangentTorus_isBoundaryIncompressible :
    IsBoundaryIncompressible tangentTorus :=
  BoundaryArcs.isBoundaryIncompressible_tangentTorus

/-- The boundary of a surface is its part on the boundary of the manifold only if the surface is
properly embedded: the torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` is boundary-incompressible, but it
is not incompressible relative to the boundary of the solid torus, because its meridian through
`(1, 1)` bounds a disc in the solid torus and is not homotopic in the torus to a path of the
longitude. -/
theorem solidTorus_tangentTorus_isBoundaryIncompressible_not_rel :
    IsBoundaryIncompressible tangentTorus ∧
      ¬ IsBoundaryIncompressibleRel
        (TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle)) tangentTorus := by
  refine ⟨solidTorus_tangentTorus_isBoundaryIncompressible, ?_⟩
  rw [TopManifold.boundary_solidTorus]
  exact BoundaryArcs.not_isBoundaryIncompressibleRel_tangentTorus

/-- The annulus `{(z, w) | re z = 0}` of the solid torus `D² × S¹`, which is parallel to the
boundary, is not boundary-incompressible: the arc `t ↦ (i (1 - 2 t), 1)` across it is embedded
and homotopic in the solid torus to an arc of the boundary torus, but its end points lie on
different boundary circles of the annulus. -/
theorem solidTorus_diameterAnnulus_not_isBoundaryIncompressible :
    ¬ IsBoundaryIncompressible diameterAnnulus :=
  BoundaryArcs.not_isBoundaryIncompressible_diameterAnnulus

/-- A connected boundary does not suffice: the boundary of the compact Möbius band of the solid
torus is one circle, so the two end points of the arc `t ↦ (2 t - 1, 1)` across the band are
joined by a path of that circle; the arc is embedded and can be pushed into the boundary torus,
but it is not homotopic in the band to a path of the boundary circle.  The band is not
boundary-incompressible. -/
theorem solidTorus_moebiusBand_not_isBoundaryIncompressible :
    ¬ IsBoundaryIncompressible moebiusBand := by
  have h : moebiusBand = moebiusBandIn (Metric.closedBall (0 : ℂ) 1) :=
    (moebiusBandIn_eq _).symm
  rw [h]
  exact not_isBoundaryIncompressible_moebiusBandIn_closedBall

/-- Boundary-incompressibility is a further condition: the same annulus is a retract of the solid
torus, hence π₁-injective, and still fails it. -/
theorem solidTorus_diameterAnnulus_isPi1Injective_not_isBoundaryIncompressible :
    IsPi1Injective diameterAnnulus ∧ ¬ IsBoundaryIncompressible diameterAnnulus := by
  refine ⟨fun x => ?_, solidTorus_diameterAnnulus_not_isBoundaryIncompressible⟩
  have hmem : ∀ p : Metric.closedBall (0 : ℂ) 1 × Circle,
      (((p.1 : ℂ).im : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 p.1.2)
  have hr : ∀ p : Metric.closedBall (0 : ℂ) 1 × Circle,
      ((⟨((p.1 : ℂ).im : ℂ) * Complex.I, hmem p⟩, p.2) :
        Metric.closedBall (0 : ℂ) 1 × Circle) ∈ diameterAnnulus := fun p => by
    simp [diameterAnnulus]
  let r : C(Metric.closedBall (0 : ℂ) 1 × Circle, diameterAnnulus) :=
    ⟨fun p => ⟨(⟨((p.1 : ℂ).im : ℂ) * Complex.I, hmem p⟩, p.2), hr p⟩,
      Continuous.subtype_mk (by fun_prop) hr⟩
  refine FundamentalGroup.map_injective_of_leftInverse _ r (fun s => Subtype.ext ?_) x
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) rfl
  · have hs : ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := s.2
    simp [r, hs]
  · simp [r]

/-- Only the simple arcs are tested.  The spanning disc of the solid torus with the core circle
attached at its centre is boundary-incompressible: an embedded arc between two points of the
boundary circle cannot run round the core circle, which it could only enter and leave through the
centre, so it stays in the disc and is homotopic there to an arc of the boundary circle. -/
theorem solidTorus_discWithCore_isBoundaryIncompressible :
    IsBoundaryIncompressible discWithCore :=
  isBoundaryIncompressible_iff_forall_path.2 fun _ _ α hα hx hy _ =>
    DiscWithCore.exists_path_boundary_of_injective α hα.injective hx hy

/-- The condition would fail for paths that are not embedded.  In the spanning disc with the core
circle attached, the loop at `(1, 1)` that runs along a radius to the centre, once round the core
circle and back is homotopic in the solid torus, with fixed end points, to a loop of the boundary
torus, but in the subset it is not homotopic to a path of the boundary circle.  So this subset is
boundary-incompressible, and it is not incompressible relative to the boundary torus, a
condition on all paths. -/
theorem solidTorus_discWithCore_isBoundaryIncompressible_not_rel :
    IsBoundaryIncompressible discWithCore ∧
      ¬ IsBoundaryIncompressibleRel
        (TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle)) discWithCore := by
  refine ⟨solidTorus_discWithCore_isBoundaryIncompressible, fun h' => ?_⟩
  have h : IsBoundaryIncompressibleRel
      (TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle))
      DiscWithCore.discWithCore := h'
  have hb : ((DiscWithCore.rimPoint : DiscWithCore.discWithCore) :
      Metric.closedBall (0 : ℂ) 1 × Circle) ∈
      TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle) := by
    rw [TopManifold.boundary_solidTorus]
    simp [DiscWithCore.rimPoint]
  obtain ⟨β', hβ', hαβ'⟩ := h DiscWithCore.rimPoint DiscWithCore.rimPoint DiscWithCore.coreLoop
    hb hb DiscWithCore.exists_homotopic_boundary_coreLoop
  refine DiscWithCore.not_homotopic_coreLoop β' (fun t => (β' t).2.resolve_right fun h0 => ?_)
    hαβ'
  have ht := hβ' t
  rw [TopManifold.boundary_solidTorus] at ht
  have h1 : ‖((β' t : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := ht
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

end Examples

end BoundaryIncompressibleSanity

end Manifold3
