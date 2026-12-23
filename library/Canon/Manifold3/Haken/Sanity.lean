/-
Tests for sufficiently large 3-manifolds and Haken manifolds.
-/
import Canon.Manifold3.Haken
import Canon.Manifold3.Models.StandardSurfaces
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.Models.TorusPointSum
import Canon.Manifold3.Models.TorusSphereSum
import Canon.Manifold3.Models.TorusTorusSum
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.CompressibleAnnulus
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Lemmas.Topology.BicollarSlice
import Canon.TopManifold.Witnesses.ClosedSurface

/-!
# Tests for `Manifold3.IsSufficientlyLarge` and `Manifold3.IsHaken`

A 3-manifold is sufficiently large when it contains a surface of the kind
`Manifold3.IsSufficientlyLarge.IsWitness`: a compact, connected, two-sided, properly embedded
surface which is incompressible and boundary-incompressible.  The boundary of a space is its
intrinsic boundary `TopManifold.boundary 3 M`: it is empty for the 3-torus, and it is the boundary
of the manifold for the models charted over the half-space.

* Examples: the 3-torus and the solid torus are Haken manifolds, the witnesses being a torus
  slice and the meridian disc; the thickened torus is sufficiently large, the witness being a
  torus parallel to the boundary.
* A Haken manifold need not be connected: the disjoint union of two 3-tori is one, the surface
  lying in one of the two pieces, as an admitted surface always does.  In general a 3-manifold
  is Haken exactly when it is compact, orientable and irreducible and one of its connected
  components is a Haken manifold; for a connected manifold nothing is added.
* Manifolds that are not Haken, each failing one clause: `S¹ × S¹ × ℝ` is orientable, irreducible
  and sufficiently large but not compact; the torus bundle of a reflection is compact,
  irreducible and sufficiently large but not orientable; the disjoint union of the 3-torus and
  `S¹ × S²` is compact, orientable and sufficiently large but reducible; `S¹ × S²` is compact and
  orientable but reducible; `ℝ³` is not compact.
* Surfaces that are not admitted, each failing one clause: the round sphere of `ℝ³` and the
  essential sphere of `S¹ × S²` (spheres are not incompressible surfaces), the projective plane
  of `P² × S¹` (projective planes are not incompressible surfaces), the middle disc of a
  cylinder (a disc parallel into the boundary), the standard torus of the open solid torus
  (compressible), the middle annulus of a thickened annulus (not boundary-incompressible), the
  torus swept out by the fixed circle in the torus bundle of a reflection (one-sided), a plane
  of `ℝ³` (not compact), the empty set (not connected), the boundary torus of the solid torus.
* Spaces that are not sufficiently large: a point, the plane, and every manifold without boundary
  of dimension other than three.
* Properties: invariance under homeomorphisms and diffeomorphisms, the criterion by injectivity
  on fundamental groups, and the form of the definition in an irreducible 3-manifold, where the
  excluded spheres are those that bound balls.
-/

namespace Manifold3

open Topology Metric Set
open scoped Manifold

/-! ### The 3-torus -/

/-- The torus `(S¹ × S¹) × {1}` in the product `(S¹ × S¹) × S¹`, a plain topological space
whose boundary is empty, is compact, connected, properly embedded and two-sided, and it is
incompressible: it is a torus, and the 3-torus retracts onto it. -/
theorem isWitness_torus_slice :
    IsSufficientlyLarge.IsWitness {p : (Circle × Circle) × Circle | p.2 = 1} := by
  have htwo : IsTwoSided {p : (Circle × Circle) × Circle | p.2 = 1} :=
    (isTwoSidedRel_slice_circle (Circle × Circle) ∅ 1).isTwoSided
      (TopManifold.boundary_torus_prod_circle.trans (by ext p; simp))
  have htorus : Nonempty ({p : (Circle × Circle) × Circle | p.2 = 1} ≃ₜ Circle × Circle) :=
    ⟨sliceCircleHomeomorph (Circle × Circle) 1⟩
  have h : {p : (Circle × Circle) × Circle | p.2 = 1} =
      (univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle) := by
    ext p
    simp
  rw [h] at htwo htorus ⊢
  exact ⟨isCompact_univ.prod isCompact_singleton, isConnected_univ.prod isConnected_singleton,
    TopManifold.isProperSubmanifold_torus_prod_singleton 1, htwo,
    (Slice.isLoopContractible_univ_prod_singleton _ 1).isIncompressible_of_torus
      TopManifold.isTopologicalManifold_threeTorus htorus,
    isBoundaryIncompressible_of_boundary_eq_empty TopManifold.boundary_torus_prod_circle _⟩

/-- The torus slice of the 3-torus, a closed 3-manifold charted over the half-space, is one of
the surfaces admitted by the definition. -/
theorem isWitness_threeTorus_slice : IsSufficientlyLarge.IsWitness ThreeTorus.slice :=
  ⟨ThreeTorus.isCompact_slice, ThreeTorus.isConnected_slice, ThreeTorus.isProperSubmanifold_slice,
    ThreeTorus.isTwoSided_slice,
    ThreeTorus.isIncompressible_slice,
    ThreeTorus.isBoundaryIncompressible_slice⟩

/-- The 3-torus is sufficiently large: it contains an incompressible torus. -/
theorem isSufficientlyLarge_threeTorus : IsSufficientlyLarge ThreeTorus :=
  ⟨_, isWitness_threeTorus_slice⟩

/-- The 3-torus is a Haken manifold: it is compact, orientable, irreducible (a sphere lifts to
the universal cover `ℝ³`, where it bounds a ball by Alexander's theorem) and sufficiently
large. -/
theorem isHaken_threeTorus : IsHaken ThreeTorus :=
  ⟨ThreeTorus.compactSpace, ThreeTorus.isOrientable, ThreeTorus.isIrreducible,
    isSufficientlyLarge_threeTorus⟩

/-! ### The solid torus, a 3-manifold with boundary -/

/-- The meridian disc `{1} × D²` of the solid torus `S¹ × D²` is one of the surfaces admitted by
the definition: it is a compact, connected, two-sided, properly embedded disc which is not
parallel into the boundary torus, and it is incompressible and boundary-incompressible. -/
theorem isWitness_meridianDisc :
    IsSufficientlyLarge.IsWitness (range SolidTorus.meridianDisc) :=
  ⟨SolidTorus.isCompact_range_meridianDisc, SolidTorus.isConnected_range_meridianDisc,
    SolidTorus.isProperSubmanifold_range_meridianDisc, SolidTorus.isTwoSided_range_meridianDisc,
    SolidTorus.isIncompressible_range_meridianDisc,
    SolidTorus.isBoundaryIncompressible_range_meridianDisc⟩

/-- The solid torus is sufficiently large: its meridian disc is incompressible,
boundary-incompressible and not parallel into the boundary. -/
theorem isSufficientlyLarge_solidTorus : IsSufficientlyLarge SolidTorus :=
  ⟨_, isWitness_meridianDisc⟩

/-- The solid torus is a Haken manifold with nonempty boundary: it is compact, orientable,
irreducible (by Alexander's theorem in `ℝ³`) and sufficiently large. -/
theorem isHaken_solidTorus : IsHaken SolidTorus :=
  ⟨SolidTorus.compactSpace, SolidTorus.isOrientable, SolidTorus.isIrreducible,
    isSufficientlyLarge_solidTorus⟩

/-- The boundary torus of the solid torus is not one of the admitted surfaces: the meridian disc
compresses it. -/
theorem not_isWitness_boundary_solidTorus :
    ¬ IsSufficientlyLarge.IsWitness ((𝓡∂ 3).boundary SolidTorus) :=
  fun h => SolidTorus.not_isLoopIncompressible_manifoldBoundary h.2.2.2.2.1.isLoopIncompressible

/-! ### The thickened torus: a torus parallel to the boundary -/

/-- The thickened torus `(S¹ × S¹) × [0, 1]`. -/
abbrev ThickTorus : Type := (Circle × Circle) × unitInterval

/-- The middle torus `(S¹ × S¹) × {1/2}` of the thickened torus. -/
def ThickTorus.midTorus : Set ThickTorus := {p | (p.2 : ℝ) = 1 / 2}

/-- The middle torus of the thickened torus `(S¹ × S¹) × [0, 1]` is parallel to the boundary, and
it is one of the admitted surfaces: among the surfaces parallel into the boundary only discs are
excluded.  (The source lists a torus parallel to the boundary among the incompressible and
boundary-incompressible surfaces of a knot complement.) -/
theorem isWitness_thickTorus_midTorus :
    IsBoundaryParallel ThickTorus.midTorus ∧
      IsSufficientlyLarge.IsWitness ThickTorus.midTorus := by
  have h : ThickTorus.midTorus =
      {p : (Circle × Circle) × unitInterval | p.2 = midLevel} := by
    ext p
    exact (Subtype.ext_iff (a1 := p.2) (a2 := midLevel)).symm
  have h' : {p : (Circle × Circle) × unitInterval | p.2 = midLevel} =
      (univ : Set (Circle × Circle)) ×ˢ ({midLevel} : Set unitInterval) := by
    ext p
    simp
  refine ⟨LevelTorus.isBoundaryParallel_level_half, ?_⟩
  rw [h]
  refine ⟨(isClosed_eq continuous_snd continuous_const).isCompact, ?_, ?_, ?_,
    (LevelTorus.isLoopIncompressible_level midLevel).isIncompressible_of_torus
      (TopManifold.isTopologicalManifold_torus.prod_one
        TopManifold.isTopologicalManifold_unitInterval)
      ⟨sliceUnitIntervalHomeomorph (Circle × Circle)⟩,
    isBoundaryIncompressible_of_disjoint ?_⟩
  · exact isConnected_iff_connectedSpace.2
      ((sliceUnitIntervalHomeomorph (Circle × Circle)).symm.surjective.connectedSpace
        (sliceUnitIntervalHomeomorph (Circle × Circle)).symm.continuous)
  · rw [h']
    exact TopManifold.isProperSubmanifold_prod_singleton (k := 2) (m := 1)
      TopManifold.exists_chart_circle_prod_circle BoundaryParallelDisc.exists_chart_midLevel
  · exact (isTwoSidedRel_slice_unitInterval (Circle × Circle) ∅).isTwoSided
      (TopManifold.boundary_torus_prod_unitInterval.trans (by ext p; simp))
  · rw [TopManifold.boundary_torus_prod_unitInterval, ← h]
    exact LevelTorus.disjoint_level_half_ends

/-- The thickened torus `(S¹ × S¹) × [0, 1]`, a compact 3-manifold with two boundary tori, is
sufficiently large. -/
theorem isSufficientlyLarge_thickTorus : IsSufficientlyLarge ThickTorus :=
  ⟨_, isWitness_thickTorus_midTorus.2⟩

/-! ### The product of the circle and the 2-sphere -/

/-- The sphere `{1} × S²` of `S¹ × S²` bounds no ball and satisfies the loop condition of
incompressibility, but it is a sphere, and spheres are not incompressible surfaces: it is not one
of the surfaces admitted by the definition. -/
theorem not_isWitness_circleSphere_slice :
    ¬ BoundsBall CircleSphere.slice ∧ IsLoopIncompressible CircleSphere.slice ∧
      ¬ IsSufficientlyLarge.IsWitness CircleSphere.slice :=
  ⟨CircleSphere.not_boundsBall_slice, CircleSphere.isLoopIncompressible_slice,
    fun h => not_isIncompressible_of_sphere CircleSphere.nonempty_homeomorph_slice h.2.2.2.2.1⟩

/-- The manifold `S¹ × S²` is compact and orientable, but it is reducible, and so it is not a
Haken manifold. -/
theorem not_isHaken_circleSphere :
    CompactSpace CircleSphere ∧ Manifold.IsOrientableB (𝓡∂ 3) CircleSphere ∧
      ¬ IsIrreducible CircleSphere ∧ ¬ IsHaken CircleSphere :=
  ⟨CircleSphere.compactSpace, CircleSphere.isOrientable, CircleSphere.not_isIrreducible,
    fun h => CircleSphere.not_isIrreducible h.2.2.1⟩

/-! ### Euclidean space -/

/-- Euclidean 3-space is orientable and irreducible (Alexander's theorem), but it is not compact,
and so it is not a Haken manifold. -/
theorem not_isHaken_euclideanThreeSpace :
    Manifold.IsOrientableB (𝓡∂ 3) EuclideanThreeSpace ∧ IsIrreducible EuclideanThreeSpace ∧
      ¬ IsHaken EuclideanThreeSpace :=
  ⟨EuclideanThreeSpace.isOrientable, EuclideanThreeSpace.isIrreducible,
    fun h => EuclideanThreeSpace.not_compactSpace h.1⟩

/-! ### Two torus bundles -/

/-- The torus `S¹ × S¹ × {0}` of `S¹ × S¹ × ℝ` is one of the surfaces admitted by the
definition. -/
theorem isWitness_torusLine_slice : IsSufficientlyLarge.IsWitness TorusLine.slice :=
  ⟨TorusLine.isCompact_slice, TorusLine.isConnected_slice, TorusLine.isProperSubmanifold_slice,
    TorusLine.isTwoSided_slice,
    TorusLine.isIncompressible_slice,
    TorusLine.isBoundaryIncompressible_slice⟩

/-- The open manifold `S¹ × S¹ × ℝ` is orientable, irreducible and sufficiently large, but it is
not compact, and so it is not a Haken manifold: compactness is the only clause that fails. -/
theorem not_isHaken_torusLine :
    Manifold.IsOrientableB (𝓡∂ 3) TorusLine ∧ IsIrreducible TorusLine ∧
      IsSufficientlyLarge TorusLine ∧ ¬ IsHaken TorusLine :=
  ⟨TorusLine.isOrientable, TorusLine.isIrreducible, ⟨_, isWitness_torusLine_slice⟩,
    fun h => TorusLine.not_compactSpace h.1⟩

/-- The fibre torus of the torus bundle of the reflection is one of the surfaces admitted by the
definition. -/
theorem isWitness_reflectionTorusBundle_fibre :
    IsSufficientlyLarge.IsWitness ReflectionTorusBundle.fibre :=
  ⟨ReflectionTorusBundle.isCompact_fibre, ReflectionTorusBundle.isConnected_fibre,
    ReflectionTorusBundle.isProperSubmanifold_fibre, ReflectionTorusBundle.isTwoSided_fibre,
    ReflectionTorusBundle.isIncompressible_fibre,
    ReflectionTorusBundle.isBoundaryIncompressible_fibre⟩

/-- The torus bundle over the circle with monodromy the reflection `(a, b) ↦ (a, b⁻¹)` is compact,
irreducible and sufficiently large, but it is not orientable, and so it is not a Haken manifold:
orientability is the only clause that fails. -/
theorem not_isHaken_reflectionTorusBundle :
    CompactSpace ReflectionTorusBundle ∧ IsIrreducible ReflectionTorusBundle ∧
      IsSufficientlyLarge ReflectionTorusBundle ∧ ¬ IsHaken ReflectionTorusBundle :=
  ⟨ReflectionTorusBundle.compactSpace, ReflectionTorusBundle.isIrreducible,
    ⟨_, isWitness_reflectionTorusBundle_fibre⟩,
    fun h => ReflectionTorusBundle.not_isOrientable h.2.1⟩

/-! ### A reducible manifold that is sufficiently large -/

/-- The torus of the disjoint union `T³ ⊔ (S¹ × S²)` is one of the surfaces admitted by the
definition. -/
theorem isWitness_torusSphereSum_slice : IsSufficientlyLarge.IsWitness TorusSphereSum.slice :=
  ⟨TorusSphereSum.isCompact_slice, TorusSphereSum.isConnected_slice,
    TorusSphereSum.isProperSubmanifold_slice, TorusSphereSum.isTwoSided_slice,
    TorusSphereSum.isIncompressible_slice, TorusSphereSum.isBoundaryIncompressible_slice⟩

/-- The disjoint union of the 3-torus and `S¹ × S²` is compact, orientable and sufficiently
large, but it is reducible, and so it is not a Haken manifold: irreducibility is the only clause
that fails. -/
theorem not_isHaken_torusSphereSum :
    CompactSpace TorusSphereSum ∧ Manifold.IsOrientableB (𝓡∂ 3) TorusSphereSum ∧
      IsSufficientlyLarge TorusSphereSum ∧ ¬ IsHaken TorusSphereSum :=
  ⟨TorusSphereSum.compactSpace, TorusSphereSum.isOrientable,
    ⟨_, isWitness_torusSphereSum_slice⟩, fun h => TorusSphereSum.not_isIrreducible h.2.2.1⟩

/-! ### A Haken manifold that is not connected -/

/-- The torus of the disjoint union `T³ ⊔ T³` is one of the surfaces admitted by the
definition. -/
theorem isWitness_torusTorusSum_slice : IsSufficientlyLarge.IsWitness TorusTorusSum.slice :=
  ⟨TorusTorusSum.isCompact_slice, TorusTorusSum.isConnected_slice,
    TorusTorusSum.isProperSubmanifold_slice, TorusTorusSum.isTwoSided_slice,
    TorusTorusSum.isIncompressible_slice, TorusTorusSum.isBoundaryIncompressible_slice⟩

/-- The disjoint union of two 3-tori is a Haken manifold which is not connected: the four
conditions of the definition hold, the surface lying in the first torus. -/
theorem isHaken_torusTorusSum : IsHaken TorusTorusSum ∧ ¬ ConnectedSpace TorusTorusSum :=
  ⟨⟨TorusTorusSum.compactSpace, TorusTorusSum.isOrientable, TorusTorusSum.isIrreducible,
    _, isWitness_torusTorusSum_slice⟩, TorusTorusSum.not_connectedSpace⟩

/-! ### Surfaces that are not admitted -/

/-- The round sphere of `ℝ³` is not one of the surfaces that make a 3-manifold sufficiently
large: a sphere is not an incompressible surface. -/
theorem not_isWitness_sphere :
    ¬ IsSufficientlyLarge.IsWitness {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} := by
  have hset : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} =
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Set.ext fun _ => mem_sphere_zero_iff_norm.symm
  exact fun h => not_isIncompressible_of_sphere ⟨Homeomorph.setCongr hset⟩ h.2.2.2.2.1

/-- The projective plane `P² × {u}` of `P² × S¹`, for any model `Y` of the projective plane as a
quotient of the 2-sphere by the antipodal map, has no compressing disc with an essential boundary
loop, since `P² × S¹` retracts onto it, but it is not one of the admitted surfaces: a projective
plane is not an incompressible surface. -/
theorem not_isWitness_projectivePlane_slice {Y : Type*} [TopologicalSpace Y]
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : IsQuotientMap q)
    (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) (u : Circle) :
    IsLoopContractible ((univ : Set Y) ×ˢ ({u} : Set Circle)) ∧
      ¬ IsSufficientlyLarge.IsWitness ((univ : Set Y) ×ˢ ({u} : Set Circle)) :=
  ⟨Slice.isLoopContractible_univ_prod_singleton Y u, fun h =>
    not_isIncompressible_univ_prod_singleton_of_antipodal_quotient hq hfib u h.2.2.2.2.1⟩

/-- The cylinder `D² × [0, 1]`: the closed unit disc of `ℂ` times the unit interval, a 3-ball. -/
abbrev Cylinder : Type := closedBall (0 : ℂ) 1 × unitInterval

/-- The middle disc `D² × {1/2}` of the cylinder. -/
def Cylinder.midDisc : Set Cylinder := {p | (p.2 : ℝ) = 1 / 2}

/-- The middle disc of the cylinder `D² × [0, 1]` is compact, connected, properly embedded and
two-sided, it satisfies the loop condition of incompressibility and it is boundary-incompressible;
but it is parallel into the boundary of the cylinder (push it up to the top), so it is not
incompressible and is not one of the admitted surfaces. -/
theorem not_isWitness_cylinder_midDisc :
    IsCompact Cylinder.midDisc ∧ IsConnected Cylinder.midDisc ∧
      TopManifold.IsProperSubmanifold 3 2 Cylinder.midDisc ∧ IsTwoSided Cylinder.midDisc ∧
      IsLoopIncompressible Cylinder.midDisc ∧ IsBoundaryIncompressible Cylinder.midDisc ∧
      IsBoundaryParallel Cylinder.midDisc ∧
      ¬ IsSufficientlyLarge.IsWitness Cylinder.midDisc := by
  have h : Cylinder.midDisc = BoundaryParallelDisc.disc := by
    ext p
    exact (Subtype.ext_iff (a1 := p.2) (a2 := midLevel)).symm
  rw [h]
  exact ⟨BoundaryParallelDisc.isCompact, BoundaryParallelDisc.isConnected,
    BoundaryParallelDisc.isProperSubmanifold, BoundaryParallelDisc.isTwoSided,
    BoundaryParallelDisc.isLoopIncompressible, BoundaryParallelDisc.isBoundaryIncompressible,
    BoundaryParallelDisc.isBoundaryParallel,
    fun hw => not_isIncompressible_of_disc_of_isBoundaryParallel
      BoundaryParallelDisc.nonempty_homeomorph_closedBall BoundaryParallelDisc.isBoundaryParallel
      hw.2.2.2.2.1⟩

/-- The standard torus `{(z, w) | ‖z‖ = 1}` of the open solid torus `ℂ × S¹` is a torus, compact,
connected, properly embedded, two-sided and boundary-incompressible; but it is compressible, a
meridian disc spans it, so it is not one of the admitted surfaces. -/
theorem not_isWitness_standardTorus :
    Nonempty ({p : ℂ × Circle | ‖p.1‖ = 1} ≃ₜ Circle × Circle) ∧
      IsCompact {p : ℂ × Circle | ‖p.1‖ = 1} ∧ IsConnected {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      TopManifold.IsProperSubmanifold 3 2 {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      IsTwoSided {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      IsBoundaryIncompressible {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      ¬ IsSufficientlyLarge.IsWitness {p : ℂ × Circle | ‖p.1‖ = 1} :=
  ⟨StandardTorus.nonempty_homeomorph, StandardTorus.isCompact, StandardTorus.isConnected,
    StandardTorus.isProperSubmanifold, StandardTorus.isTwoSided,
    StandardTorus.isBoundaryIncompressible,
    fun h => StandardTorus.not_isLoopIncompressible h.2.2.2.2.1.isLoopIncompressible⟩

/-- The thickened annulus `(S¹ × [0, 1]) × [0, 1]`, a solid torus. -/
abbrev ThickAnnulus : Type := (Circle × unitInterval) × unitInterval

/-- The middle annulus `(S¹ × [0, 1]) × {1/2}` of the thickened annulus. -/
def ThickAnnulus.midAnnulus : Set ThickAnnulus := {p | (p.2 : ℝ) = 1 / 2}

/-- The middle annulus of the thickened annulus is compact, connected, properly embedded,
two-sided and incompressible; but an arc across it can be pushed over the top of the solid torus
into the boundary, so it is not boundary-incompressible and is not one of the admitted
surfaces. -/
theorem not_isWitness_midAnnulus :
    IsCompact ThickAnnulus.midAnnulus ∧ IsConnected ThickAnnulus.midAnnulus ∧
      TopManifold.IsProperSubmanifold 3 2 ThickAnnulus.midAnnulus ∧
      IsTwoSided ThickAnnulus.midAnnulus ∧ IsIncompressible ThickAnnulus.midAnnulus ∧
      ¬ IsSufficientlyLarge.IsWitness ThickAnnulus.midAnnulus := by
  have h : ThickAnnulus.midAnnulus =
      {p : (Circle × unitInterval) × unitInterval | p.2 = midLevel} := by
    ext p
    exact (Subtype.ext_iff (a1 := p.2) (a2 := midLevel)).symm
  rw [h]
  exact ⟨CompressibleAnnulus.isCompact, CompressibleAnnulus.isConnected,
    CompressibleAnnulus.isProperSubmanifold, CompressibleAnnulus.isTwoSided,
    CompressibleAnnulus.isIncompressible,
    fun hw => CompressibleAnnulus.not_isBoundaryIncompressible hw.2.2.2.2.2⟩

/-- The torus of the torus bundle of the reflection `(a, b) ↦ (a, b⁻¹)` that the circle `b = 1`
of fixed points sweeps out: the image of the points `(a, 1, t)` of `S¹ × S¹ × ℝ`. -/
def ReflectionTorusBundle.oneSidedTorus : Set ReflectionTorusBundle :=
  ReflectionTorusBundle.proj ''
    {p : Manifold.TorusOverHalfSpace × ℝ | (Manifold.TorusOverHalfSpace.ofProd.symm p.1).2 = 1}

/-- The torus swept out by the circle of fixed points in the torus bundle of the reflection is a
torus, compact, connected, properly embedded, incompressible and boundary-incompressible; but it
is one-sided, a neighbourhood of it being the product of a circle and a Möbius band, so it is
not one of the admitted surfaces. -/
theorem not_isWitness_oneSidedTorus :
    Nonempty (ReflectionTorusBundle.oneSidedTorus ≃ₜ Circle × Circle) ∧
      IsCompact ReflectionTorusBundle.oneSidedTorus ∧
      IsConnected ReflectionTorusBundle.oneSidedTorus ∧
      TopManifold.IsProperSubmanifold 3 2 ReflectionTorusBundle.oneSidedTorus ∧
      IsIncompressible ReflectionTorusBundle.oneSidedTorus ∧
      IsBoundaryIncompressible ReflectionTorusBundle.oneSidedTorus ∧
      ¬ IsTwoSided ReflectionTorusBundle.oneSidedTorus ∧
      ¬ IsSufficientlyLarge.IsWitness ReflectionTorusBundle.oneSidedTorus := by
  have hp := ReflectionTorusBundle.isPresentation_proj
  have hφ : ∀ a b : Circle, Manifold.TorusOverHalfSpace.reflection.toHomeomorph
      (Manifold.TorusOverHalfSpace.ofProd.toHomeomorph (a, b)) =
        Manifold.TorusOverHalfSpace.ofProd.toHomeomorph (a, b⁻¹) := fun _ _ => rfl
  have h : ReflectionTorusBundle.oneSidedTorus = OneSidedTorus.carrier
      Manifold.TorusOverHalfSpace.ofProd.toHomeomorph ReflectionTorusBundle.proj := rfl
  rw [h]
  exact ⟨OneSidedTorus.nonempty_homeomorph_carrier hp hφ, OneSidedTorus.isCompact_carrier hp hφ,
    OneSidedTorus.isConnected_carrier hp hφ, OneSidedTorus.isProperSubmanifold_carrier hp hφ,
    OneSidedTorus.isIncompressible_carrier hp hφ ReflectionTorusBundle.isTopologicalManifold,
    OneSidedTorus.isBoundaryIncompressible_carrier ReflectionTorusBundle.topBoundary_eq_empty,
    OneSidedTorus.not_isTwoSided_carrier hp hφ,
    fun hw => OneSidedTorus.not_isTwoSided_carrier hp hφ hw.2.2.2.1⟩

/-- The plane of `ℝ³` on which the last coordinate vanishes. -/
def lastCoordinatePlane : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0}

/-- A plane of `ℝ³` is connected, properly embedded, two-sided, incompressible and
boundary-incompressible; but it is not compact, so it is not one of the admitted surfaces. -/
theorem not_isWitness_plane :
    IsConnected lastCoordinatePlane ∧ TopManifold.IsProperSubmanifold 3 2 lastCoordinatePlane ∧
      IsTwoSided lastCoordinatePlane ∧ IsIncompressible lastCoordinatePlane ∧
      IsBoundaryIncompressible lastCoordinatePlane ∧
      ¬ IsSufficientlyLarge.IsWitness lastCoordinatePlane := by
  have h : lastCoordinatePlane = TopManifold.coordPlane 3 2 :=
    (Set.ext CoordPlane.mem_iff).symm
  rw [h]
  exact ⟨CoordPlane.isConnected, CoordPlane.isProperSubmanifold, CoordPlane.isTwoSided,
    CoordPlane.isIncompressible, CoordPlane.isBoundaryIncompressible,
    fun h => CoordPlane.not_isCompact h.1⟩

/-- The empty set is not one of the admitted surfaces: a connected set is nonempty. -/
theorem not_isWitness_empty {M : Type*} [TopologicalSpace M] :
    ¬ IsSufficientlyLarge.IsWitness (∅ : Set M) :=
  fun h => h.2.1.nonempty.ne_empty rfl

/-! ### Properties -/

section Properties

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

/-- A homeomorphism carries admitted surfaces to admitted surfaces. -/
theorem IsSufficientlyLarge.IsWitness.image (h : IsSufficientlyLarge.IsWitness S)
    (e : M ≃ₜ N) : IsSufficientlyLarge.IsWitness (e '' S) :=
  ⟨h.1.image e.continuous, h.2.1.image e e.continuous.continuousOn,
    h.2.2.1.image_homeomorph e, h.2.2.2.1.image_homeomorph e,
    (isIncompressible_image_iff e).2 h.2.2.2.2.1, h.2.2.2.2.2.image e⟩

/-- An admitted surface lies in one connected component of the space. -/
theorem IsSufficientlyLarge.IsWitness.exists_subset_connectedComponent
    (h : IsSufficientlyLarge.IsWitness S) : ∃ x ∈ S, S ⊆ connectedComponent x := by
  obtain ⟨x, hx⟩ := h.2.1.nonempty
  exact ⟨x, hx, h.2.1.isPreconnected.subset_connectedComponent hx⟩

/-- Being sufficiently large is a topological property: homeomorphic spaces are sufficiently
large together. -/
theorem isSufficientlyLarge_congr (e : M ≃ₜ N) :
    IsSufficientlyLarge M ↔ IsSufficientlyLarge N := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨_, hS.image e⟩
  · rintro ⟨S, hS⟩
    exact ⟨_, hS.image e.symm⟩

/-- Sufficient largeness is decided in the connected components: a locally connected 3-manifold
is sufficiently large exactly when one of its connected components is.  A surface of the manifold
lies in one component, and it is admitted in the manifold exactly when it is admitted there. -/
theorem isSufficientlyLarge_iff_exists_connectedComponent [LocallyConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsSufficientlyLarge M ↔ ∃ x : M, IsSufficientlyLarge (connectedComponent x) := by
  have hval : ∀ x : M, IsOpenEmbedding (Subtype.val : connectedComponent x → M) := fun x =>
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have hrange : ∀ x : M, IsClosed (range (Subtype.val : connectedComponent x → M)) := fun x => by
    rw [Subtype.range_coe]
    exact isClosed_connectedComponent
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨x, -, hSx⟩ := hS.exists_subset_connectedComponent
    refine ⟨x, Subtype.val ⁻¹' S, ?_⟩
    refine IsSufficientlyLarge.IsWitness.of_image_of_isOpenEmbedding (f := Subtype.val) ?_
      (hval x) (hrange x)
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hSx]
  · rintro ⟨x, S, hS⟩
    exact ⟨_, hS.image_of_isOpenEmbedding (hval x) (hrange x) hM⟩

/-- The stronger form of incompressibility suffices for tori: a two-sided, properly embedded
torus of a 3-manifold which misses the boundary and is injective on fundamental groups makes the
manifold sufficiently large. -/
theorem isSufficientlyLarge_of_isPi1Injective_torus (hM : TopManifold.IsTopologicalManifold 3 M)
    (htorus : Nonempty (S ≃ₜ Circle × Circle))
    (hsub : TopManifold.IsProperSubmanifold 3 2 S) (htwo : IsTwoSided S)
    (hSB : Disjoint S (TopManifold.boundary 3 M)) (hπ : IsPi1Injective S) :
    IsSufficientlyLarge M := by
  obtain ⟨e⟩ := htorus
  have hcompact : CompactSpace S := e.symm.compactSpace
  have hconn : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  exact ⟨S, isCompact_iff_compactSpace.2 hcompact, isConnected_iff_connectedSpace.2 hconn, hsub,
    htwo,
    hπ.isLoopContractible.isIncompressible_of_torus hM ⟨e⟩,
    isBoundaryIncompressible_of_disjoint hSB⟩

/-- In an irreducible 3-manifold a two-sided 2-sphere always bounds a ball.  So there the
admitted surfaces are the compact, connected, two-sided, properly embedded surfaces, other than
2-spheres bounding balls, projective planes and discs isotopic into the boundary, that satisfy
the loop condition of incompressibility and are boundary-incompressible. -/
theorem isWitness_iff_of_isIrreducible {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (hM3 : TopManifold.IsTopologicalManifold 3 M) (hM : IsIrreducible M)
    (S : Set M) :
    IsSufficientlyLarge.IsWitness S ↔
      IsCompact S ∧ IsConnected S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
        ¬ BoundsBall S ∧
        (¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
          IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
        ¬ (Nonempty (S ≃ₜ {z : ℂ | ‖z‖ ≤ 1}) ∧ IsIsotopicIntoBoundary S) ∧
        IsLoopIncompressible S ∧ IsBoundaryIncompressible S := by
  have hdisc : {z : ℂ | ‖z‖ ≤ 1} = closedBall (0 : ℂ) 1 :=
    Set.ext fun _ => mem_closedBall_zero_iff.symm
  constructor
  · rintro ⟨h1, h2, h3, h4, hinc, h6⟩
    obtain ⟨-, hs, hp, hd, hl⟩ := (isIncompressible_iff_of_isConnected h2).1 hinc
    exact ⟨h1, h2, h3, h4, fun hb => hs (Slice.nonempty_homeomorph_sphere_of_boundsBall hb), hp,
      fun h => hd ⟨h.1.map fun f => f.trans (Homeomorph.setCongr hdisc), h.2⟩, hl, h6⟩
  · rintro ⟨h1, h2, h3, h4, hb, hp, hd, hl, h6⟩
    refine ⟨h1, h2, h3, h4, (isIncompressible_iff_of_isConnected h2).2
      ⟨IsSurfaceIn.of_isProperSubmanifold hM3 h3, ?_, hp, fun h => hd ⟨h.1.map fun f => f.trans (Homeomorph.setCongr hdisc.symm), h.2⟩,
      hl⟩, h6⟩
    rintro ⟨e⟩
    obtain ⟨b, hb', hb0, -, -⟩ := id h4
    obtain ⟨c, hc, hrange⟩ := exists_isOpenEmbedding_collar_of_isEmbedding I hb' hb0 e
    exact hb (hrange ▸ hM c hc)

end Properties

/-! ### Spaces that are not sufficiently large -/

/-- A sufficiently large space has two distinct points: an admitted surface is nonempty, and a
surface has no isolated point. -/
theorem IsSufficientlyLarge.exists_ne {M : Type*} [TopologicalSpace M]
    (h : IsSufficientlyLarge M) : ∃ x y : M, x ≠ y := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨x, hx⟩ := hS.2.1.nonempty
  obtain ⟨y, -, hy⟩ := hS.2.2.1.exists_ne (by norm_num) hx
  exact ⟨y, x, hy⟩

/-- A one-point space is not sufficiently large: it contains no surface. -/
theorem not_isSufficientlyLarge_unit : ¬ IsSufficientlyLarge Unit := fun h => by
  obtain ⟨x, y, hxy⟩ := h.exists_ne
  exact hxy (Subsingleton.elim x y)

/-- A sufficiently large space has a point with a chart into `ℝ³` or into the closed half-space
of `ℝ³`: an admitted surface is nonempty and locally flat in such charts. -/
theorem IsSufficientlyLarge.exists_chart {M : Type*} [TopologicalSpace M]
    (h : IsSufficientlyLarge M) :
    ∃ x : M, (∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source) ∨
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨x, hx⟩ := hS.2.1.nonempty
  rcases hS.2.2.1.2.2 x hx with ⟨Φ, hΦ, -⟩ | ⟨-, Φ, hΦ, -⟩
  · exact ⟨x, Or.inl ⟨Φ, hΦ⟩⟩
  · exact ⟨x, Or.inr ⟨Φ, hΦ⟩⟩

/-- A manifold without boundary whose dimension is not `3` is not sufficiently large, by
invariance of dimension: the notion is about 3-manifolds. -/
theorem not_isSufficientlyLarge_of_chartedSpace {n : ℕ} (hn : n ≠ 3) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : ¬ IsSufficientlyLarge M := by
  intro h
  obtain ⟨x, ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩⟩ := h.exists_chart
  · have := Brouwer.finrank_eq_of_mem_source (𝓡 n) (𝓡 3) (chartAt (EuclideanSpace ℝ (Fin n)) x) Φ
      (mem_chart_source _ x) hΦ
    simp at this
    exact hn this
  · have := Brouwer.finrank_eq_of_mem_source (𝓡 n) (𝓡∂ 3) (chartAt (EuclideanSpace ℝ (Fin n)) x) Φ
      (mem_chart_source _ x) hΦ
    simp at this
    exact hn this

/-- The plane is not sufficiently large: it is a surface, not a 3-manifold. -/
theorem not_isSufficientlyLarge_plane : ¬ IsSufficientlyLarge (EuclideanSpace ℝ (Fin 2)) :=
  not_isSufficientlyLarge_of_chartedSpace (n := 2) (by norm_num) _

/-- A sufficiently large space is a 3-manifold, possibly with boundary: Hausdorff, second
countable, and locally the closed half-space of `ℝ³`.  Incompressibility of the admitted surface
asks it, so that no other space is sufficiently large. -/
theorem IsSufficientlyLarge.isTopologicalManifold {M : Type*} [TopologicalSpace M]
    (h : IsSufficientlyLarge M) : TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨S, hS⟩ := h
  exact hS.2.2.2.2.1.1

/-- The disjoint union of the 3-torus and a point is not sufficiently large, although the 3-torus
is: the isolated point has no chart, so the union is not a 3-manifold. -/
theorem not_isSufficientlyLarge_torusPointSum : ¬ IsSufficientlyLarge TorusPointSum := fun h =>
  TorusPointSum.not_isTopologicalManifold h.isTopologicalManifold

/-! ### Haken manifolds -/

/-- A Haken manifold is Hausdorff and second countable, although neither is among the hypotheses
on the charted space: a sufficiently large space is a topological 3-manifold. -/
theorem IsHaken.t2Space_and_secondCountableTopology {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] (h : IsHaken M) :
    T2Space M ∧ SecondCountableTopology M :=
  ⟨h.2.2.2.isTopologicalManifold.t2Space, h.2.2.2.isTopologicalManifold.secondCountableTopology⟩

/-- A Haken manifold is not empty: it contains a surface, and that surface is connected, hence
nonempty.  (The empty 3-manifold is compact, orientable and irreducible.) -/
theorem IsHaken.nonempty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] (h : IsHaken M) :
    Nonempty M := by
  obtain ⟨-, -, -, S, -, hS, -⟩ := h
  exact hS.nonempty.to_type

/-- Being a Haken manifold is invariant under diffeomorphisms: compactness, orientability and
irreducibility are carried over, and so is a witnessing surface. -/
theorem IsHaken.of_diffeomorph {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N]
    (e : M ≃ₘ^1⟮𝓡∂ 3, 𝓡∂ 3⟯ N) (h : IsHaken M) : IsHaken N := by
  obtain ⟨hc, ho, hi, hs⟩ := h
  refine ⟨e.toHomeomorph.compactSpace, Manifold.IsOrientableB.of_diffeomorph le_rfl e ho, ?_, ?_⟩
  · exact hi.of_isOpenEmbedding fun c _ =>
      ⟨e, e.toHomeomorph.isOpenEmbedding, by simp⟩
  · exact (isSufficientlyLarge_congr e.toHomeomorph).1 hs

/-- A Hausdorff 3-manifold, connected or not, is a Haken manifold exactly when it is compact,
orientable and irreducible and one of its connected components, an open and closed connected
subset, is a Haken manifold.  For a connected manifold the component is the manifold itself, so
the notion is that of the connected case; in general the surface lies in one component, and the
other components are only asked to be compact, orientable and irreducible. -/
theorem isHaken_iff_exists_isHaken_connectedComponent {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] :
    IsHaken M ↔ CompactSpace M ∧ Manifold.IsOrientableB (𝓡∂ 3) M ∧ IsIrreducible M ∧
      ∃ U : TopologicalSpace.Opens M, IsConnected (U : Set M) ∧ IsClosed (U : Set M) ∧
        IsHaken U := by
  constructor
  · rintro ⟨hc, ⟨o⟩, hi, S, hS⟩
    refine ⟨hc, ⟨o⟩, hi, ?_⟩
    obtain ⟨x, -, hSx⟩ := hS.exists_subset_connectedComponent
    have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
    have hval : IsOpenEmbedding (Subtype.val : connectedComponent x → M) :=
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal
    have hrange : IsClosed (range (Subtype.val : connectedComponent x → M)) := by
      rw [Subtype.range_coe]
      exact isClosed_connectedComponent
    refine ⟨⟨connectedComponent x, isOpen_connectedComponent⟩, isConnected_connectedComponent,
      isClosed_connectedComponent,
      isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact,
      ⟨o.restrictOpens _⟩, hi.of_isOpenEmbedding_of_isClosed_range hval hrange,
      Subtype.val ⁻¹' S, ?_⟩
    refine IsSufficientlyLarge.IsWitness.of_image_of_isOpenEmbedding (f := Subtype.val) ?_ hval
      hrange
    convert hS
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨y, hSx hy⟩, hy, rfl⟩⟩
  · rintro ⟨hc, ho, hi, U, -, hU, -, -, -, S, hS⟩
    have hrange : IsClosed (range (Subtype.val : U → M)) := by
      rw [Subtype.range_coe]
      exact hU
    have hM : TopManifold.IsTopologicalManifold 3 M :=
      TopManifold.isTopologicalManifold_of_compactSpace fun x =>
        ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
    exact ⟨hc, ho, hi, _,
      hS.image_of_isOpenEmbedding U.isOpen.isOpenEmbedding_subtypeVal hrange hM⟩

end Manifold3
