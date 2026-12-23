/-
Tests for essential surfaces in 3-manifolds.
-/
import Canon.Lemmas.Knot.UnknotEssentialSurface
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Manifold3.BoundaryCompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressiblePath
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.ComponentIncompressible
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Lemmas.Manifold3.DiameterParallel
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.MoebiusDoubleAnnulus
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.Manifold3.MoebiusRetract
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.ProjectiveLineTorus
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TubularBoundaryFlow
import Canon.Lemmas.Manifold3.TubularBoundaryUnique
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Slope.SpanningDiscBoundary
import Canon.Lemmas.Slope.TrefoilAnnulus
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Manifold3.EssentialSurface
import Canon.Manifold3.Witnesses.MoebiusDouble

/-!
# Tests for `Manifold3.IsEssentialSurface`

Examples:

* the spanning disc of the unknot is an essential surface of the exterior of the unknot in the
  3-sphere; in the model `D² × S¹` of this exterior it is the meridian disc, which is two-sided,
  incompressible and boundary-incompressible, and which is not parallel into the boundary;
* the cabling annulus of the trefoil, the part of the Clifford torus in the exterior of the
  trefoil, is an essential surface;
* the Möbius band in the open solid torus is a one-sided essential surface: the boundary of a
  tubular neighbourhood of it is an open annulus which is incompressible;
* two tori, one in each of two copies of the 3-torus, form an essential surface which is not
  connected; so do a torus of the 3-torus and the sphere `S² × {1}` of `S² × S¹`: spheres are not
  excluded.

Non-examples:

* the standard torus of the open solid torus is properly embedded, two-sided and
  boundary-incompressible, but a meridian disc compresses it;
* the annulus `{re z = 0}` of the solid torus is properly embedded, two-sided, incompressible and
  injective on fundamental groups, but it is parallel into the boundary torus and an arc across
  it can be pushed into the boundary torus: it is not boundary-incompressible.  This is the surface
  on which the two descriptions of the source differ;
* the compact Möbius band of the closed solid torus is properly embedded, one-sided and injective
  on fundamental groups, but the boundary of a tubular neighbourhood of it is never
  boundary-incompressible: the condition on one-sided surfaces excludes it;
* a line of the projective plane times the circle is a one-sided torus in the product of the
  projective plane with the circle.  It satisfies the loop condition itself, but the boundary of a
  tubular neighbourhood of it is compressed by a disc of the projective plane: it is the boundary of
  the neighbourhood that is tested.  The fundamental group of the torus does not inject either;
* the torus `(S¹ × S¹) × {1}` in the disjoint union of the 3-torus and a point satisfies every
  condition but one: the disjoint union is not a 3-manifold.  In the 3-torus the same torus is
  essential;
* the empty set and a point.

A property: in the exterior of the unknot, every boundary circle of an essential surface,
two-sided or one-sided, is a longitude.

General facts: an essential surface is closed and not empty, and it lies in a 3-manifold; for a
two-sided surface of a 3-manifold the definition reads incompressible and
boundary-incompressible, where incompressible is the loop condition, and agrees with
`Manifold3.IsIncompressible` for a connected surface, unless the surface is a 2-sphere, a
projective plane or a disc parallel into the boundary; a two-sided surface which is
injective on fundamental groups and boundary-incompressible is essential when null-homotopic
simple closed curves bound discs on it, as they do on a surface, and a two-sided surface that
misses the boundary needs no boundary-incompressibility; essential surfaces are carried to
essential surfaces by homeomorphisms.  For a one-sided surface it does not matter which tubular
neighbourhood is taken: the boundaries of any two are carried to each other by a homeomorphism of
the 3-manifold.

Boundary-incompressibility is a condition on the simple arcs of the surface.  It is also read on
discs: for a two-sided properly embedded surface of a 3-manifold which satisfies the loop
condition, essential means that no disc of the 3-manifold, with one half of its boundary circle on
an arc of the surface and the other on the boundary of the 3-manifold, compresses the surface: the
arc can be moved in the surface into its boundary.  The statement of the source's Lemma 2.4, which
is about all paths, implies that a surface is essential.
-/

namespace Manifold3.EssentialSurfaceSanity

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-! ### General facts -/

/-- An essential surface is a closed subset. -/
theorem isClosed_of_isEssentialSurface {S : Set M} (h : IsEssentialSurface S) : IsClosed S :=
  h.1.2.1

/-- An essential surface is not empty. -/
theorem nonempty_of_isEssentialSurface {S : Set M} (h : IsEssentialSurface S) : S.Nonempty :=
  h.2.1

/-- An essential surface lies in a 3-manifold. -/
theorem isTopologicalManifold_of_isEssentialSurface {S : Set M} (h : IsEssentialSurface S) :
    TopManifold.IsTopologicalManifold 3 M :=
  h.2.2.2.2

/-- The empty set is not an essential surface. -/
theorem not_isEssentialSurface_empty : ¬ IsEssentialSurface (∅ : Set M) := fun h =>
  Set.not_nonempty_empty h.2.1

/-- A point is not an essential surface: it is not a surface. -/
theorem not_isEssentialSurface_singleton (x : M) : ¬ IsEssentialSurface ({x} : Set M) := fun h =>
  TopManifold.not_isProperSubmanifold_singleton (by norm_num) x h.1

/-- For a two-sided surface of a 3-manifold, essential means properly embedded, not empty,
incompressible and boundary-incompressible; incompressible is the loop condition. -/
theorem isEssentialSurface_iff_of_isTwoSided (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : IsTwoSided S) :
    IsEssentialSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧
      IsLoopIncompressible S ∧ IsBoundaryIncompressible S :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1 hS⟩,
    fun h => ⟨h.1, h.2.1, fun _ => h.2.2, fun hn => absurd hS hn, hM⟩⟩

/-- For a one-sided surface of a 3-manifold, essential means properly embedded and not empty,
with a tubular neighbourhood whose boundary is a properly embedded surface that is
incompressible and boundary-incompressible. -/
theorem isEssentialSurface_iff_of_not_isTwoSided (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : ¬ IsTwoSided S) :
    IsEssentialSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧
      ∃ D : Set M, IsTubularBoundary S D ∧
        TopManifold.IsProperSubmanifold 3 2 D ∧ IsLoopIncompressible D ∧
          IsBoundaryIncompressible D :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.1 hS⟩,
    fun h => ⟨h.1, h.2.1, fun h2 => absurd h2 hS, fun _ => h.2.2, hM⟩⟩

/-- The boundary of a tubular neighbourhood of a properly embedded surface of a 3-manifold is a
properly embedded surface. -/
theorem isProperlyEmbeddedSurface_of_isTubularBoundary
    (hM : TopManifold.IsTopologicalManifold 3 M) {S D : Set M} (hS : IsProperlyEmbeddedSurface S)
    (h : IsTubularBoundary S D) : IsProperlyEmbeddedSurface D :=
  h.isProperSubmanifold hM hS

/-- For a one-sided surface of a 3-manifold, it does not matter which tubular neighbourhood is
taken: the surface is essential exactly when it is properly embedded and not empty, it has a tubular
neighbourhood, and the boundary of every tubular neighbourhood is incompressible and
boundary-incompressible. -/
theorem isEssentialSurface_iff_forall_isTubularBoundary
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (hS : ¬ IsTwoSided S) :
    IsEssentialSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧
      (∃ D : Set M, IsTubularBoundary S D) ∧ ∀ D : Set M, IsTubularBoundary S D →
        IsLoopIncompressible D ∧ IsBoundaryIncompressible D := by
  rw [isEssentialSurface_iff_of_not_isTwoSided hM hS]
  refine and_congr_right fun hp => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨D₀, h₀, -, hi, hb⟩
    refine ⟨⟨D₀, h₀⟩, fun D h => ?_⟩
    obtain ⟨e, rfl, -⟩ := h₀.exists_homeomorph hM hp h
    exact ⟨Transport.isLoopIncompressible_image e hi, hb.image e⟩
  · rintro ⟨⟨D, h⟩, hD⟩
    exact ⟨D, h, h.isProperSubmanifold hM hp, hD D h⟩

/-- A two-sided essential surface has no compressing disc: if an embedded disc of `M` meets the
surface exactly in its boundary circle, this circle bounds a disc in the surface. -/
theorem boundsDisk_of_isEssentialSurface {S : Set M} (h : IsEssentialSurface S)
    (hS : IsTwoSided S) (d : Metric.closedBall (0 : ℂ) 1 → M) (hd : IsEmbedding d)
    (hdS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    Surface.BoundsDisk (X := ↥S)
      (Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1})) :=
  (h.2.2.1 hS).1 d hd hdS

/-- An essential surface is a surface in a 3-manifold whose boundary lies in the boundary of the
3-manifold: this is the setting of `Manifold3.IsIncompressible`. -/
theorem isSurfaceIn_of_isEssentialSurface {S : Set M} (h : IsEssentialSurface S) :
    IsSurfaceIn S :=
  IsSurfaceIn.of_isProperSubmanifold h.2.2.2.2 h.1

/-- A connected two-sided essential surface is incompressible in the sense of
`Manifold3.IsIncompressible`, unless it is one of the three surfaces which that notion sets
aside: a 2-sphere, a projective plane, or a disc that is isotopic into the boundary. -/
theorem isIncompressible_of_isEssentialSurface
    {S : Set M} (h : IsEssentialSurface S) (hS : IsTwoSided S) (hconn : IsConnected S)
    (hsph : ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hproj : ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w)
    (hdisc : ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsIsotopicIntoBoundary S)) :
    IsIncompressible S :=
  (isIncompressible_iff_of_isConnected hconn).2
    ⟨isSurfaceIn_of_isEssentialSurface h, hsph, hproj, hdisc, (h.2.2.1 hS).1⟩

/-- For a connected two-sided surface which is not a 2-sphere, a projective plane or a disc
isotopic into the boundary, essential means properly embedded, incompressible in the sense of
`Manifold3.IsIncompressible`, and boundary-incompressible; both sides ask the ambient space to be
a 3-manifold. -/
theorem isEssentialSurface_iff_isIncompressible_of_isTwoSided {S : Set M} (hS : IsTwoSided S)
    (hconn : IsConnected S)
    (hsph : ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hproj : ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w)
    (hdisc : ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsIsotopicIntoBoundary S)) :
    IsEssentialSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧
      IsIncompressible S ∧ IsBoundaryIncompressible S :=
  ⟨fun h => ⟨h.1, h.2.1, isIncompressible_of_isEssentialSurface h hS hconn hsph hproj hdisc,
      (h.2.2.1 hS).2⟩,
    fun h => (isEssentialSurface_iff_of_isTwoSided h.2.2.1.1 hS).2
      ⟨h.1, h.2.1, h.2.2.1.isLoopIncompressible, h.2.2.2⟩⟩

/-- The first description of the source gives the definition on two-sided surfaces: in a
3-manifold, a two-sided properly embedded surface, not empty, which is injective on fundamental
groups and boundary-incompressible is essential, if every null-homotopic simple closed curve of
it bounds a disc in it, as on a surface. -/
theorem isEssentialSurface_of_isPi1Injective (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : IsTwoSided S)
    (hp : TopManifold.IsProperSubmanifold 3 2 S) (hne : S.Nonempty) (hπ : IsPi1Injective S)
    (hC : ∀ C : Set S, Surface.IsContractibleCurve C → Surface.BoundsDisk C)
    (hb : IsBoundaryIncompressible S) : IsEssentialSurface S :=
  (isEssentialSurface_iff_of_isTwoSided hM hS).2
    ⟨hp, hne, hπ.isLoopContractible.isLoopIncompressible hC, hb⟩

/-- For a two-sided properly embedded surface that misses the boundary of the 3-manifold, a
closed surface, essential means incompressible: there is no arc to push into the boundary. -/
theorem isEssentialSurface_iff_isLoopIncompressible_of_disjoint_boundary
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : IsTwoSided S) (hd : Disjoint S (TopManifold.boundary 3 M))
    (hp : TopManifold.IsProperSubmanifold 3 2 S) (hne : S.Nonempty) :
    IsEssentialSurface S ↔ IsLoopIncompressible S :=
  ⟨fun h => (h.2.2.1 hS).1, fun h => (isEssentialSurface_iff_of_isTwoSided hM hS).2
    ⟨hp, hne, h, isBoundaryIncompressible_of_disjoint hd⟩⟩

/-- A two-sided properly embedded torus that misses the boundary of the 3-manifold is essential
as soon as its fundamental group injects into that of the 3-manifold: on a torus a
null-homotopic simple closed curve bounds a disc. -/
theorem isEssentialSurface_of_isPi1Injective_of_torus
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (hS : IsTwoSided S)
    (hd : Disjoint S (TopManifold.boundary 3 M)) (hp : TopManifold.IsProperSubmanifold 3 2 S)
    (e : Nonempty (S ≃ₜ Circle × Circle)) (hπ : IsPi1Injective S) : IsEssentialSurface S :=
  (isEssentialSurface_iff_isLoopIncompressible_of_disjoint_boundary hM hS hd hp
    (e.elim fun e => ⟨_, (e.symm (1, 1)).2⟩)).2
      (hπ.isLoopContractible.isLoopIncompressible_of_torus e)

/-- In a two-sided essential surface, every simple arc between two boundary points of the surface
which is homotopic in `M`, with fixed end points, to a path in the boundary of `M`, is homotopic
in the surface, with fixed end points, to a path in the boundary of the surface.  The source's
Lemma 2.4 says this of all paths. -/
theorem exists_homotopic_path_in_boundary {S : Set M} (h : IsEssentialSurface S)
    (hS : IsTwoSided S) {x y : S} (α : Path x y) (hα : IsEmbedding α)
    (hx : x ∈ TopManifold.boundary 2 S) (hy : y ∈ TopManifold.boundary 2 S)
    (β : Path (x : M) (y : M)) (hβ : Set.range β ⊆ TopManifold.boundary 3 M)
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' :=
  isBoundaryIncompressible_iff_forall_path.1 (h.2.2.1 hS).2 x y α hα hx hy ⟨β, hβ, hαβ⟩

/-- Essential surfaces tested on discs.  A two-sided properly embedded surface of a 3-manifold, not
empty, is essential exactly when it satisfies the loop condition and no disc compresses it along
the boundary: whenever a disc of `M`, possibly singular, has one half of its boundary circle on a
simple arc of the surface and the other half on the boundary of `M`, the arc is homotopic in the
surface, with fixed end points, to a path in the boundary of the surface. -/
theorem isEssentialSurface_iff_forall_disc (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : IsTwoSided S) (hp : TopManifold.IsProperSubmanifold 3 2 S)
    (hne : S.Nonempty) :
    IsEssentialSurface S ↔ IsLoopIncompressible S ∧
      ∀ (x y : S) (α : Path x y), IsEmbedding α → ∀ g : C(Metric.closedBall (0 : ℂ) 1, M),
        (∀ t : unitInterval, g ⟨(Circle.exp (Real.pi * t) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ = α t) →
        (∀ t : unitInterval, g ⟨(Circle.exp (-(Real.pi * t)) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ ∈ TopManifold.boundary 3 M) →
        ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' := by
  rw [isEssentialSurface_iff_of_isTwoSided hM hS,
    isBoundaryIncompressible_iff_forall_arc_disc rfl hp.boundary_subtype, hp.boundary_subtype]
  exact ⟨fun h => h.2.2, fun h => ⟨hp, hne, h⟩⟩

/-- A two-sided properly embedded surface of a 3-manifold, not empty, is essential if it satisfies
the loop condition and the statement of the source's Lemma 2.4: every path of the
surface between two of its boundary points which is homotopic in `M`, with fixed end points, to a
path in the boundary of `M`, is homotopic in the surface, with fixed end points, to a path in the
boundary of the surface. -/
theorem isEssentialSurface_of_forall_path (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : IsTwoSided S) (hp : TopManifold.IsProperSubmanifold 3 2 S)
    (hne : S.Nonempty) (hi : IsLoopIncompressible S)
    (hb : ∀ (x y : S) (α : Path x y), x ∈ TopManifold.boundary 2 S →
      y ∈ TopManifold.boundary 2 S →
      (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
        (α.map continuous_subtype_val).Homotopic β) →
      ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β') :
    IsEssentialSurface S :=
  (isEssentialSurface_iff_of_isTwoSided hM hS).2
    ⟨hp, hne, hi, ((isBoundaryIncompressibleRel_boundary_iff hp).2
      hb).isBoundaryIncompressible_of_isProperSubmanifold hp rfl⟩

/-- A homeomorphism carries essential surfaces to essential surfaces. -/
theorem isEssentialSurface_image (e : M ≃ₜ N) {S : Set M} (h : IsEssentialSurface S) :
    IsEssentialSurface (e '' S) :=
  h.image e

/-- Being an essential surface is invariant under homeomorphisms. -/
theorem isEssentialSurface_image_iff (e : M ≃ₜ N) {S : Set M} :
    IsEssentialSurface (e '' S) ↔ IsEssentialSurface S := by
  refine ⟨fun h => ?_, isEssentialSurface_image e⟩
  have h' := isEssentialSurface_image e.symm h
  rwa [Transport.symm_image_image] at h'

/-! ### The spanning disc of the unknot -/

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹`.  The solid torus is the exterior
of the unknot, and this disc is the spanning disc of the unknot. -/
def meridianDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1}

/-- The meridian disc of the solid torus is two-sided. -/
theorem isTwoSided_meridianDisc : IsTwoSided meridianDisc :=
  SolidTorus.isTwoSidedRel_spanningDisc.isTwoSided TopManifold.boundary_solidTorus

/-- The fundamental group of the meridian disc injects into that of the solid torus. -/
theorem isPi1Injective_meridianDisc : IsPi1Injective meridianDisc :=
  SolidTorus.isPi1Injective_spanningDisc

/-- The meridian disc of the solid torus satisfies the loop condition: every simple closed curve
of a disc bounds a disc in it. -/
theorem isLoopIncompressible_meridianDisc : IsLoopIncompressible meridianDisc :=
  SolidTorus.isLoopIncompressible_spanningDisc

/-- The meridian disc of the solid torus, the spanning disc of the unknot, is an essential
surface. -/
theorem isEssentialSurface_meridianDisc : IsEssentialSurface meridianDisc :=
  (isEssentialSurface_iff_of_isTwoSided TopManifold.isTopologicalManifold_solidTorus
    isTwoSided_meridianDisc).2
    ⟨isProperSubmanifold_meridianDisc 1, ⟨(⟨0, by simp⟩, 1), rfl⟩,
      isLoopIncompressible_meridianDisc,
      SolidTorus.isBoundaryIncompressibleRel_spanningDisc
        |>.isBoundaryIncompressible_of_isProperSubmanifold (isProperSubmanifold_meridianDisc 1)
          TopManifold.boundary_solidTorus⟩

/-- The meridian disc of the solid torus is also incompressible in the sense of
`Manifold3.IsIncompressible`: the solid torus is a 3-manifold in which it is a properly embedded
surface, it is a disc, and it is not isotopic into the boundary torus. -/
theorem isIncompressible_meridianDisc : IsIncompressible meridianDisc :=
  SolidTorus.isLoopIncompressible_spanningDisc.isIncompressible_of_disc
    (IsSurfaceIn.of_isProperSubmanifold TopManifold.isTopologicalManifold_solidTorus
      (isProperSubmanifold_meridianDisc 1))
    ⟨SolidTorus.spanningDiscHomeomorph⟩ SolidTorus.not_isIsotopicIntoBoundary_spanningDisc

/-- The spanning disc of the unknot, the part `x₃ = 0`, `x₂ > 0` of a great 2-sphere outside the
standard tube of the great circle `x₂ = x₃ = 0`, is an essential surface of the exterior of the
unknot in the 3-sphere. -/
theorem isEssentialSurface_spanningDisc_unknot :
    IsEssentialSurface
      ({y | y.1.1 3 = 0 ∧ 0 < y.1.1 2} : Set ↥(Knot.SphereTube.tube 0).exterior) :=
  Knot.SphereTube.isEssentialSurface_spanningDisc

/-- The boundary circles of the essential surfaces of the exterior of the unknot, two-sided or
one-sided, are longitudes.  Let `S` be an essential surface of the exterior of a zero-framed tube
`T` of the great circle, and let `γ` be an injective loop of the torus `S¹ × S¹` whose image under
the coordinates `(u, w) ↦ T 0 (arg u, w)` of the boundary torus is a component of the boundary of
`S`.  Then the second coordinate of `γ`, the direction of the meridian, has degree `0`. -/
theorem degree_snd_eq_zero_of_isEssentialSurface_unknot
    (T : Knot.Tube Knot.SphereTube.greatCircle) (hT : T.IsZeroFramed) {S : Set ↥T.exterior}
    (hS : IsEssentialSurface S) (γ : C(Circle, Circle × Circle)) (hγinj : Function.Injective γ)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ Subtype.val '' S ∩ T.boundaryTorus 0)
    (hγC : (range fun u : Circle => T 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
      connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) x) :
    Circle.degree (ContinuousMap.snd.comp γ) = 0 :=
  Knot.SphereTube.degree_snd_eq_zero_of_isEssentialSurface T hT hS γ hγinj hx hγC

/-! ### The cabling annulus of the trefoil -/

/-- The cabling annulus of the trefoil, the part of the Clifford torus `x₀² + x₁² = x₂² + x₃²`
in the exterior of the zero-framed tube of the torus knot `T(2, 3)`, is an essential surface of
the exterior of the trefoil. -/
theorem isEssentialSurface_cablingAnnulus_trefoil :
    IsEssentialSurface
      ({y | y.1.1 0 ^ 2 + y.1.1 1 ^ 2 = y.1.1 2 ^ 2 + y.1.1 3 ^ 2} :
        Set ↥(Knot.TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) :=
  Knot.TorusKnotTube.isEssentialSurface_cliffordAnnulus_two_three (by decide)

/-! ### The Möbius band -/

/-- The Möbius band in the open solid torus `ℂ × S¹`: the image of `ℝ × S¹` under
`(r, u) ↦ (r u, u²)`. -/
def moebiusBand : Set (ℂ × Circle) :=
  range fun p : ℝ × Circle => (((p.1 : ℂ) * (p.2 : ℂ)), p.2 ^ 2)

/-- The Möbius band is one-sided in the open solid torus. -/
theorem not_isTwoSided_moebiusBand : ¬ IsTwoSided moebiusBand :=
  moebiusBand_not_twoSided _

/-- The Möbius band in the open solid torus is an essential surface: it is one-sided, and the
boundary of a tubular neighbourhood of it is a properly embedded open annulus which is
incompressible and boundary-incompressible. -/
theorem isEssentialSurface_moebiusBand : IsEssentialSurface moebiusBand :=
  ⟨isProperSubmanifold_moebiusBand, ⟨(0, 1), zero_mem_moebiusBand 1⟩,
    fun h => absurd h not_isTwoSided_moebiusBand,
    fun _ => ⟨moebiusDouble, isTubularBoundary_moebiusBand_moebiusDouble,
      isProperSubmanifold_moebiusDouble, isLoopIncompressible_moebiusDouble,
      isBoundaryIncompressible_of_boundary_eq_empty boundary_complex_circle _⟩,
    TopManifold.isTopologicalManifold_complex_prod_circle⟩

/-- The Möbius band in the open solid torus is also essential in the first description of the
source: its fundamental group injects into that of the solid torus, of which it is a retract. -/
theorem moebiusBand_isPi1Injective : IsPi1Injective moebiusBand :=
  isPi1Injective_moebiusBand

/-! ### A one-sided surface that is not essential -/

/-- The compact Möbius band in the closed solid torus `D² × S¹`: the points `(r u, u²)` with `r`
real and `u` on the circle.  It meets the boundary torus in one circle. -/
def compactMoebiusBand : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2}

/-- The compact Möbius band is a properly embedded surface of the closed solid torus, it is
one-sided, and its fundamental group injects into that of the solid torus. -/
theorem isProperlyEmbeddedSurface_compactMoebiusBand :
    IsProperlyEmbeddedSurface compactMoebiusBand ∧ ¬ IsTwoSided compactMoebiusBand ∧
      IsPi1Injective compactMoebiusBand := by
  have h : compactMoebiusBand = moebiusBandIn (Metric.closedBall (0 : ℂ) 1) :=
    (moebiusBandIn_eq _).symm
  rw [h]
  exact ⟨isProperSubmanifold_moebiusBandIn_closedBall, not_isTwoSided_moebiusBandIn_closedBall,
    isPi1Injective_moebiusBandIn_closedBall⟩

/-- The compact Möbius band of the closed solid torus is not an essential surface, although it is
properly embedded, one-sided and injective on fundamental groups.  The boundary of a tubular
neighbourhood of it is an annulus parallel to the boundary torus: the arc across this annulus can
be pushed into the boundary torus but not into the boundary of the annulus.  So the condition on
one-sided surfaces does exclude surfaces; the Möbius band of the open solid torus, which has no
boundary, satisfies it. -/
theorem not_isEssentialSurface_compactMoebiusBand : ¬ IsEssentialSurface compactMoebiusBand := by
  have h : compactMoebiusBand = moebiusBandIn (Metric.closedBall (0 : ℂ) 1) :=
    (moebiusBandIn_eq _).symm
  rw [h]
  intro hS
  obtain ⟨D, hSD, hD, -, hb⟩ := hS.2.2.2.1 not_isTwoSided_moebiusBandIn_closedBall
  exact not_isBoundaryIncompressible_of_isTubularBoundary_moebiusBandIn hSD hD hb

/-! ### A one-sided torus -/

/-- A line of the projective plane times the circle, in the product of the projective plane with the
circle.  The projective plane is the plane with `z` identified with `-1 / conj z`, and the line is
the image of the unit circle. -/
def lineTorus : Set (AntipodalPlane × Circle) :=
  (AntipodalPlane.mk '' {z | ‖z‖ = 1}) ×ˢ univ

/-- The line times the circle is a properly embedded torus of the product of the projective plane
with the circle.  It is one-sided, and it is incompressible, in the sense of the loop condition, and
boundary-incompressible. -/
theorem lineTorus_isLoopIncompressible :
    Surface.IsProjectivePlane AntipodalPlane ∧ IsProperlyEmbeddedSurface lineTorus ∧
      Nonempty (lineTorus ≃ₜ Circle × Circle) ∧ ¬ IsTwoSided lineTorus ∧
      IsLoopIncompressible lineTorus ∧ IsBoundaryIncompressible lineTorus :=
  ⟨AntipodalPlane.isProjectivePlane, AntipodalPlane.isProperSubmanifold_lineTorus,
    AntipodalPlane.exists_homeomorph_lineTorus.nonempty, AntipodalPlane.not_isTwoSided_lineTorus,
    AntipodalPlane.isLoopIncompressible_lineTorus, isBoundaryIncompressible_of_boundary_eq_empty
      (boundary_prod_circle_eq_empty AntipodalPlane.exists_chart) _⟩

/-- The fundamental group of the line times the circle does not inject: twice the line bounds a
singular disc in the projective plane. -/
theorem not_isPi1Injective_lineTorus : ¬ IsPi1Injective lineTorus :=
  AntipodalPlane.not_isPi1Injective_lineTorus

/-- The line times the circle is not an essential surface, although it is properly embedded,
incompressible and boundary-incompressible: it is one-sided, and the boundary of a tubular
neighbourhood of it is a torus which is compressed by a disc of the projective plane. -/
theorem not_isEssentialSurface_lineTorus : ¬ IsEssentialSurface lineTorus := fun h =>
  have hM := TopManifold.isTopologicalManifold_prod_circle AntipodalPlane.exists_chart
  have hD := (isEssentialSurface_iff_forall_isTubularBoundary hM
    AntipodalPlane.not_isTwoSided_lineTorus).1 h
  AntipodalPlane.not_isLoopContractible_double
    (hD.2.2.2 _ AntipodalPlane.isTubularBoundary_lineTorus).1.isLoopContractible

/-! ### A compressible torus -/

/-- The standard torus `{‖z‖ = 1}` of the open solid torus `ℂ × S¹`. -/
def standardTorus : Set (ℂ × Circle) := {p | ‖p.1‖ = 1}

/-- The standard torus is a properly embedded surface of the open solid torus, two-sided and
boundary-incompressible: the open solid torus has no boundary. -/
theorem standardTorus_isBoundaryIncompressible :
    TopManifold.IsProperSubmanifold 3 2 standardTorus ∧ IsTwoSided standardTorus ∧
      IsBoundaryIncompressible standardTorus :=
  ⟨StandardTorus.isProperSubmanifold, StandardTorus.isTwoSided,
    StandardTorus.isBoundaryIncompressible⟩

/-- The standard torus of the open solid torus is compressible: the boundary circle of a meridian
disc of the solid torus does not bound a disc in the torus. -/
theorem not_isLoopIncompressible_standardTorus : ¬ IsLoopIncompressible standardTorus :=
  StandardTorus.not_isLoopIncompressible

/-- The fundamental group of the standard torus does not inject into that of the open solid
torus: a meridian disc compresses the torus. -/
theorem not_isPi1Injective_standardTorus : ¬ IsPi1Injective standardTorus := fun h =>
  StandardTorus.not_isLoopContractible h.isLoopContractible

/-- The standard torus of the open solid torus is not an essential surface, although it is
properly embedded, two-sided and boundary-incompressible. -/
theorem not_isEssentialSurface_standardTorus : ¬ IsEssentialSurface standardTorus := fun h =>
  not_isLoopIncompressible_standardTorus (h.2.2.1 StandardTorus.isTwoSided).1

/-! ### A boundary-compressible annulus -/

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹`: the product of a diameter of the disc
with the circle. -/
def diameterAnnulus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | (p.1 : ℂ).re = 0}

/-- The annulus `{re z = 0}` of the solid torus is properly embedded and two-sided, and its
fundamental group injects into that of the solid torus, of which the annulus is a retract. -/
theorem diameterAnnulus_isPi1Injective :
    TopManifold.IsProperSubmanifold 3 2 diameterAnnulus ∧ IsTwoSided diameterAnnulus ∧
      IsPi1Injective diameterAnnulus :=
  ⟨BoundaryArcs.isProperSubmanifold_diameterAnnulus, BoundaryArcs.isTwoSided_diameterAnnulus,
    isPi1Injective_of_retraction BoundaryArcs.diameterRetract
      BoundaryArcs.continuous_diameterRetract BoundaryArcs.diameterRetract_mem
      fun _ hx => BoundaryArcs.diameterRetract_of_mem hx⟩

/-- The annulus `{re z = 0}` of the solid torus is incompressible, in the sense of the loop
condition and in the sense of `Manifold3.IsIncompressible`. -/
theorem isIncompressible_diameterAnnulus :
    IsLoopIncompressible diameterAnnulus ∧ IsIncompressible diameterAnnulus :=
  ⟨BoundaryArcs.isLoopIncompressible_diameterAnnulus,
    BoundaryArcs.isIncompressible_diameterAnnulus⟩

/-- The annulus `{re z = 0}` of the solid torus is parallel into the boundary torus. -/
theorem isBoundaryParallel_diameterAnnulus : IsBoundaryParallel diameterAnnulus :=
  BoundaryArcs.isBoundaryParallel_diameterAnnulus

/-- The annulus `{re z = 0}` of the solid torus is not boundary-incompressible: the arc across it
is homotopic into the boundary torus, but not inside the annulus. -/
theorem not_isBoundaryIncompressible_diameterAnnulus :
    ¬ IsBoundaryIncompressible diameterAnnulus :=
  BoundaryArcs.not_isBoundaryIncompressible_diameterAnnulus

/-- The annulus `{re z = 0}` of the solid torus is not an essential surface, although it is
properly embedded, two-sided, incompressible and injective on fundamental groups: injectivity
alone does not make a surface essential, and neither does incompressibility. -/
theorem not_isEssentialSurface_diameterAnnulus : ¬ IsEssentialSurface diameterAnnulus := fun h =>
  not_isBoundaryIncompressible_diameterAnnulus (h.2.2.1 BoundaryArcs.isTwoSided_diameterAnnulus).2

/-- The annulus `{re z = 0}` of the solid torus satisfies every condition asked of a two-sided
essential surface but one: it is properly embedded, two-sided, incompressible and injective on
fundamental groups; it is not boundary-incompressible, and it is not an essential surface. -/
theorem diameterAnnulus_not_isEssentialSurface :
    TopManifold.IsProperSubmanifold 3 2 diameterAnnulus ∧ IsTwoSided diameterAnnulus ∧
      IsLoopIncompressible diameterAnnulus ∧ IsPi1Injective diameterAnnulus ∧
      ¬ IsBoundaryIncompressible diameterAnnulus ∧ ¬ IsEssentialSurface diameterAnnulus :=
  ⟨diameterAnnulus_isPi1Injective.1, diameterAnnulus_isPi1Injective.2.1,
    isIncompressible_diameterAnnulus.1, diameterAnnulus_isPi1Injective.2.2,
    not_isBoundaryIncompressible_diameterAnnulus, not_isEssentialSurface_diameterAnnulus⟩

/-! ### The ambient space is a 3-manifold -/

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus `(S¹ × S¹) × S¹`. -/
def torusSlice : Set ((Circle × Circle) × Circle) :=
  (univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus is an essential surface. -/
theorem isEssentialSurface_torusSlice : IsEssentialSurface torusSlice :=
  have hB := boundary_prod_circle_eq_empty exists_chart_torus_plane
  ⟨isProperSubmanifold_slice exists_chart_torus_plane 1, ⟨((1, 1), 1), mem_univ _, rfl⟩,
    fun _ => ⟨Slice.isLoopIncompressible_univ_prod_singleton _ 1 fun _ hC => hC.boundsDisk_torus,
      isBoundaryIncompressible_of_boundary_eq_empty hB _⟩,
    fun h => absurd (Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty hB 1) h,
    TopManifold.isTopologicalManifold_prod_circle exists_chart_torus_plane⟩

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus, in the disjoint union of the 3-torus and a
point. -/
def torusSliceAndPoint : Set (((Circle × Circle) × Circle) ⊕ Unit) :=
  Sum.inl '' ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle))

/-- The disjoint union of the 3-torus and a point is not a 3-manifold: the point is open in it,
and a one-point space is not a 3-manifold. -/
theorem not_isTopologicalManifold_threeTorus_sum_point :
    ¬ TopManifold.IsTopologicalManifold 3 (((Circle × Circle) × Circle) ⊕ Unit) := fun h =>
  TopManifold.not_isTopologicalManifold_of_discreteTopology
    (h.of_isOpenEmbedding (IsOpenEmbedding.inr :
      IsOpenEmbedding (Sum.inr : Unit → ((Circle × Circle) × Circle) ⊕ Unit)))

/-- Non-example, not in a 3-manifold: in the disjoint union of the 3-torus and a point, the torus
`(S¹ × S¹) × {1}` is still a properly embedded two-sided surface which is incompressible and
boundary-incompressible; it is not an essential surface, because the disjoint union is not a
3-manifold: its isolated point has no chart. -/
theorem torusSliceAndPoint_not_isEssentialSurface :
    TopManifold.IsProperSubmanifold 3 2 torusSliceAndPoint ∧ IsTwoSided torusSliceAndPoint ∧
      IsLoopIncompressible torusSliceAndPoint ∧ IsBoundaryIncompressible torusSliceAndPoint ∧
      ¬ IsEssentialSurface torusSliceAndPoint := by
  have hB := boundary_prod_circle_eq_empty exists_chart_torus_plane
  refine ⟨(isProperSubmanifold_slice exists_chart_torus_plane 1).image_of_isOpenEmbedding
      IsOpenEmbedding.inl isClosed_range_inl,
    (Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty hB 1).image_of_isOpenEmbedding
      IsOpenEmbedding.inl,
    (Slice.isLoopIncompressible_univ_prod_singleton _ 1
      fun _ hC => hC.boundsDisk_torus).image_of_isOpenEmbedding IsOpenEmbedding.inl
      isClosed_range_inl,
    isBoundaryIncompressible_of_disjoint (Set.disjoint_left.2 ?_),
    fun h => not_isTopologicalManifold_threeTorus_sum_point
      (isTopologicalManifold_of_isEssentialSurface h)⟩
  rintro _ ⟨p, -, rfl⟩ hp
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl, hB] at hp
  exact hp

/-! ### Surfaces with several components -/

/-- Two tori: the torus `(S¹ × S¹) × {1}` in each of two disjoint copies of the 3-torus
`(S¹ × S¹) × S¹`. -/
def twoTori : Set (((Circle × Circle) ⊕ (Circle × Circle)) × Circle) :=
  (univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)

/-- Two tori, one in each of two disjoint copies of the 3-torus, form an essential surface: an
essential surface need not be connected. -/
theorem isEssentialSurface_twoTori : IsEssentialSurface twoTori :=
  have hX := exists_chart_sum exists_chart_torus_plane exists_chart_torus_plane
  have hB := boundary_prod_circle_eq_empty hX
  ⟨isProperSubmanifold_slice hX 1, ⟨(Sum.inl (1, 1), 1), mem_univ _, rfl⟩,
    fun _ => ⟨Slice.isLoopIncompressible_univ_prod_singleton _ 1 fun _ hC =>
        hC.boundsDisk_sum (fun _ hD => hD.boundsDisk_torus) fun _ hD => hD.boundsDisk_torus,
      isBoundaryIncompressible_of_boundary_eq_empty hB _⟩,
    fun h => absurd (Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty hB 1) h,
    TopManifold.isTopologicalManifold_prod_circle hX⟩

/-- Two tori in two copies of the 3-torus do not form a connected surface. -/
theorem not_isConnected_twoTori : ¬ IsConnected twoTori :=
  Slice.not_isConnected_sum_prod_singleton _ _ 1

/-- Two tori in two copies of the 3-torus are incompressible in the sense of
`Manifold3.IsIncompressible`, which allows several components. -/
theorem isIncompressible_twoTori : IsIncompressible twoTori :=
  Slice.isIncompressible_torus_sum_torus 1

/-- A torus and a sphere: the torus `(S¹ × S¹) × {1}` of the 3-torus together with the sphere
`S² × {1}` of `S² × S¹`, in the disjoint union of these two 3-manifolds. -/
def torusAndSphere :
    Set (((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Circle) :=
  (univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
    ({1} : Set Circle)

/-- The torus of the 3-torus together with the sphere `S² × {1}` of `S² × S¹` is an essential
surface: both are retracts, a null-homotopic simple closed curve of either bounds a disc in it,
and neither has a boundary. -/
theorem isEssentialSurface_torusAndSphere : IsEssentialSurface torusAndSphere :=
  have hX := exists_chart_sum exists_chart_torus_plane exists_chart_sphere_plane
  have hB := boundary_prod_circle_eq_empty hX
  ⟨isProperSubmanifold_slice hX 1, ⟨(Sum.inl (1, 1), 1), mem_univ _, rfl⟩,
    fun _ => ⟨Slice.isLoopIncompressible_univ_prod_singleton _ 1 fun _ hC =>
        hC.boundsDisk_sum (fun _ hD => hD.boundsDisk_torus)
          fun _ hD => hD.isSimpleClosedCurve.boundsDisk_sphere,
      isBoundaryIncompressible_of_boundary_eq_empty hB _⟩,
    fun h => absurd (Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty hB 1) h,
    TopManifold.isTopologicalManifold_prod_circle hX⟩

/-- Both surfaces are also essential in the first description of the source: their fundamental
groups inject into those of the 3-manifold, of which they are retracts. -/
theorem isPi1Injective_twoTori_and_torusAndSphere :
    IsPi1Injective twoTori ∧ IsPi1Injective torusAndSphere :=
  ⟨isPi1Injective_univ_prod_singleton _ 1, isPi1Injective_univ_prod_singleton _ 1⟩

/-- One component of the torus together with the sphere is a 2-sphere: the components of an
essential surface may be spheres. -/
theorem exists_component_torusAndSphere_homeomorph_sphere :
    ∃ x ∈ torusAndSphere, Nonempty (connectedComponentIn torusAndSphere x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := connectedSpace_sphere_two
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  refine ⟨(Sum.inr x, 1), ⟨mem_univ _, rfl⟩, ⟨?_⟩⟩
  rw [torusAndSphere, Slice.connectedComponentIn_univ_prod_singleton, connectedComponent_inr]
  exact (Slice.prodSingletonHomeomorph _ 1 _).trans rangeInrHomeomorph

end Manifold3.EssentialSurfaceSanity
