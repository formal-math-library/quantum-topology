/-
Tests for small 3-manifolds.
-/
import Canon.Manifold3.Small
import Canon.Manifold3.EssentialTorus
import Canon.Manifold3.EssentialSystem
import Canon.Manifold3.Haken
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.InnerTorusCollar
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.TopManifold.Witnesses.ClosedSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Tests for `Manifold3.IsSmall`

The surfaces that obstruct smallness are tested clause by clause, on explicit subsets of explicit
spaces.  The sphere `S² × {1}` of `S² × S¹` (it bounds no ball), the meridian disc `D² × {1}` of
the solid torus `D² × S¹` (a disc with boundary that is not boundary parallel) and the torus
`(S¹ × S¹) × {1}` of the 3-torus (incompressible) obstruct smallness, so these three spaces are
not small.  The round sphere of `ℝ³` (it bounds a ball), the torus `{‖z‖ = 1}` of the open solid
torus `ℂ × S¹` and the torus of radius `1 / 2` in the solid torus (compressible), the middle
torus of the thickened torus `T² × [0,1]` (incompressible, but boundary parallel), the middle
disc of the solid cylinder `D² × [0,1]` (a boundary-parallel disc), the Möbius band of the solid
torus (one-sided), a plane in `ℝ³` (not compact) and the empty set (not connected) do not.

For a 2-sphere, obstructing smallness means bounding no ball and not being boundary parallel;
for a disc in a 3-manifold it means not being isotopic into the boundary; for every other
surface it means being incompressible and not boundary parallel.  In each case the surface satisfies the
loop condition.

In a space without boundary no surface is boundary parallel, so such a space is small exactly
when it contains no incompressible surface and no sphere that bounds no ball.  Asking the
surfaces to be connected is no restriction.  The boundary may be described in any way: for a
manifold with boundary in Mathlib's sense it is Mathlib's boundary.

Smallness is invariant under homeomorphisms.  In a small space every two-sided sphere bounds a
ball or is boundary parallel, and in a small 3-manifold every two-sided properly embedded disc
is isotopic into the boundary.
A small space without boundary is irreducible, and a small space contains no essential torus and
no essential surface in the sense of Culler and Shalen, which is how the source's proof uses
smallness.

In an irreducible space the 2-spheres play no part, and smallness says that every incompressible
surface is boundary parallel.  A closed, orientable, irreducible 3-manifold is small exactly when
it is not a Haken manifold.

Smallness of a particular 3-manifold lies deep.  For the 3-sphere, the theorem of Alexander
that every two-sided 2-sphere bounds a ball reduces it to the absence of incompressible surfaces
(`isSmall_threeSphere_iff`), which is a consequence of the loop theorem; no space is proved
small here.
-/

namespace Manifold3

open Set Metric Topology

section Cases

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A surface that obstructs smallness bounds no ball. -/
theorem IsSmall.IsObstruction.not_boundsBall (h : IsSmall.IsObstruction S) : ¬ BoundsBall S := by
  intro hb
  rcases h.2.2.2.2.1 with hi | ⟨-, hn⟩
  · exact not_isIncompressible_of_sphere (Slice.nonempty_homeomorph_sphere_of_boundsBall hb) hi
  · exact hn hb

/-- A surface that obstructs smallness satisfies the loop condition in its homotopy form: every
circle on it that bounds an embedded disc of `M` meeting it only in that circle is null-homotopic
on it.  For a sphere this holds because a sphere is simply connected. -/
theorem IsSmall.IsObstruction.forall_exists_extension (h : IsSmall.IsObstruction S)
    (d : closedBall (0 : ℂ) 1 → M) (hd : IsEmbedding d)
    (hdS : d ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    ∃ g : closedBall (0 : ℂ) 1 → M, Continuous g ∧ range g ⊆ S ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z := by
  rcases h.2.2.2.2.1 with hi | ⟨⟨e⟩, -⟩
  · exact hi.isLoopContractible d hd hdS
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    refine isLoopContractible_of_forall_nullhomotopic (fun γ => ?_) d hd hdS
    have h₁ := (Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace
      ((e : C(S, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).comp γ)).comp_right
      (e.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S))
    have h₂ : (e.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S)).comp
        ((e : C(S, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).comp γ) = γ := by
      ext x
      simp
    rwa [h₂] at h₁

/-- A 2-sphere obstructs smallness exactly when it is two-sided, bounds no ball and is not
boundary parallel. -/
theorem isObstruction_iff_of_sphere
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSmall.IsObstruction S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
      ¬ BoundsBall S ∧ ¬ IsBoundaryParallel S := by
  obtain ⟨e⟩ := hS
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hc : CompactSpace S := e.symm.compactSpace
  have hconn : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2.1, h.not_boundsBall, h.2.2.2.2.2⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, isCompact_iff_compactSpace.2 hc, isConnected_iff_connectedSpace.2 hconn, h₂,
      Or.inr ⟨⟨e⟩, h₃⟩, h₄⟩

/-- In a 3-manifold a disc obstructs smallness exactly when it is properly embedded, two-sided
and not isotopic into the boundary; such a disc is not boundary parallel. -/
theorem isObstruction_iff_of_disc (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) :
    IsSmall.IsObstruction S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
      ¬ IsIsotopicIntoBoundary S := by
  obtain ⟨e⟩ := hS
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace S := e.contractibleSpace
  have hc : CompactSpace S := e.symm.compactSpace
  have hconn : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  constructor
  · intro h
    refine ⟨h.1, h.2.2.2.1, fun hiso => ?_⟩
    rcases h.2.2.2.2.1 with hi | ⟨hsph, -⟩
    · exact not_isIncompressible_of_disc_of_isIsotopicIntoBoundary ⟨e⟩ hiso hi
    · exact not_nonempty_homeomorph_sphere_of_homeomorph_closedBall ⟨e⟩ hsph
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, isCompact_iff_compactSpace.2 hc, isConnected_iff_connectedSpace.2 hconn, h₂,
      Or.inl ((isLoopContractible_of_contractibleSpace (S := S)).isIncompressible_of_disc
        (IsSurfaceIn.of_isProperSubmanifold hM h₁) ⟨e⟩ h₃),
      fun hp => h₃ (hp.isIsotopicIntoBoundary fun x => (h₁.mem_boundary_subtype_iff x).1)⟩

/-- A projective plane never obstructs smallness, two-sided or not, as the convention for spaces
outside the orientable setting says: it is neither incompressible nor a 2-sphere. -/
theorem not_isObstruction_of_isProjectivePlane (hS : Surface.IsProjectivePlane S) :
    ¬ IsSmall.IsObstruction S := by
  intro h
  obtain ⟨q, hq, hfib⟩ := hS
  rcases h.2.2.2.2.1 with hi | ⟨⟨e⟩, -⟩
  · exact not_isIncompressible_of_antipodal_quotient ⟨q, hq, hfib⟩ hi
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    exact Surface.not_simplyConnectedSpace_of_antipodal hq (antipodal_fibres_comm hfib)
      e.toHomotopyEquiv.simplyConnectedSpace

/-- A surface other than a 2-sphere obstructs smallness exactly when it is compact, connected,
two-sided, properly embedded, incompressible and not boundary parallel. -/
theorem isObstruction_iff_of_not_sphere
    (hS : ¬ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSmall.IsObstruction S ↔ TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧
      IsConnected S ∧ IsTwoSided S ∧ IsIncompressible S ∧ ¬ IsBoundaryParallel S := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, hi | ⟨hs, -⟩, h₆⟩
    · exact ⟨h₁, h₂, h₃, h₄, hi, h₆⟩
    · exact (hS hs).elim
  · rintro ⟨h₁, h₂, h₃, h₄, hi, h₆⟩
    exact ⟨h₁, h₂, h₃, h₄, Or.inl hi, h₆⟩

end Cases

section Examples

/-- The slice `X × {u}` of `X × S¹` as a product of sets. -/
private theorem setOf_snd_eq (X : Type*) (u : Circle) :
    {p : X × Circle | p.2 = u} = (univ : Set X) ×ˢ ({u} : Set Circle) := by
  ext p
  simp

/-- The sphere `S² × {1}` of `S² × S¹` obstructs smallness: it bounds no ball, and `S² × S¹` has
no boundary for it to be parallel into. -/
theorem isObstruction_sphere_slice (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    IsSmall.IsObstruction {p : sphere c 1 × Circle | p.2 = 1} := by
  subst hc
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hB : TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) = ∅ :=
    TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
      TopManifold.exists_chart_prod (k := 2) (m := 1)
        ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p.1, mem_chart_source _ p.1⟩
        (TopManifold.exists_chart_circle p.2)
  refine ⟨?_, ?_, ?_, isTwoSided_slice_circle _ 1, Or.inr ⟨?_, ?_⟩, ?_⟩
  · rw [setOf_snd_eq]
    exact TopManifold.isProperSubmanifold_univ_prod_singleton (k := 2) (m := 1) _ Circle 1
  · rw [setOf_snd_eq]
    exact isCompact_univ.prod isCompact_singleton
  · rw [setOf_snd_eq]
    exact isConnected_univ.prod isConnected_singleton
  · rw [setOf_snd_eq]
    exact ⟨Slice.univProdSingletonHomeomorph _ 1⟩
  · rw [setOf_snd_eq]
    exact Slice.not_boundsBall_univ_prod_singleton _ 1
  · rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hB]
    exact Nonempty.ne_empty ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 1), rfl⟩

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹` obstructs smallness: it is a
properly embedded two-sided disc, with boundary on the boundary torus, and it is not boundary
parallel, since its boundary circle bounds no disc in the boundary torus. -/
theorem isObstruction_solidTorus_disc (z : ℂ) (hz : z = 0) :
    IsSmall.IsObstruction {p : closedBall z 1 × Circle | p.2 = 1} := by
  subst hz
  have := SolidTorus.contractibleSpace_spanningDisc
  have hclosed : IsClosed SolidTorus.spanningDisc := isClosed_eq continuous_snd continuous_const
  have hpar : ¬ IsBoundaryParallel SolidTorus.spanningDisc := fun h =>
    SolidTorus.not_isBoundaryParallelRel_spanningDisc
      ((isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus).mp h)
  exact ⟨isProperSubmanifold_meridianDisc 1, hclosed.isCompact,
    isConnected_iff_connectedSpace.2 (inferInstanceAs (ConnectedSpace SolidTorus.spanningDisc)),
    isTwoSided_slice_circle _ 1,
    Or.inl ((isLoopContractible_of_contractibleSpace
      (S := SolidTorus.spanningDisc)).isIncompressible_of_disc
        (IsSurfaceIn.of_isProperSubmanifold TopManifold.isTopologicalManifold_solidTorus
          (isProperSubmanifold_meridianDisc 1))
        ⟨SolidTorus.spanningDiscHomeomorph⟩ SolidTorus.not_isIsotopicIntoBoundary_spanningDisc),
    hpar⟩

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus obstructs smallness: it is incompressible, and
the 3-torus has no boundary. -/
theorem isObstruction_torus_slice :
    IsSmall.IsObstruction {p : (Circle × Circle) × Circle | p.2 = 1} := by
  refine ⟨?_, ?_, ?_, isTwoSided_slice_circle _ 1, Or.inl ?_, ?_⟩
  · rw [setOf_snd_eq]
    exact TopManifold.isProperSubmanifold_torus_prod_singleton 1
  · rw [setOf_snd_eq]
    exact isCompact_univ.prod isCompact_singleton
  · rw [setOf_snd_eq]
    exact isConnected_univ.prod isConnected_singleton
  · rw [setOf_snd_eq]
    exact (Slice.isLoopContractible_univ_prod_singleton _ 1).isIncompressible_of_torus
      TopManifold.isTopologicalManifold_threeTorus ⟨Slice.univProdSingletonHomeomorph _ 1⟩
  · rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty
      TopManifold.boundary_torus_prod_circle]
    exact Nonempty.ne_empty ⟨((1, 1), 1), rfl⟩

/-- The round unit sphere of `ℝ³` does not obstruct smallness: it bounds a ball. -/
theorem not_isObstruction_unit_sphere (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    ¬ IsSmall.IsObstruction (sphere c 1) := by
  subst hc
  exact fun h => h.not_boundsBall Slice.boundsBall_sphere

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹` does not obstruct smallness: a
meridian disc compresses it. -/
theorem not_isObstruction_innerTorus (z : ℂ) (hz : z = 0) :
    ¬ IsSmall.IsObstruction {p : closedBall z 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2} := by
  subst hz
  exact fun h => InnerTorus.not_isLoopContractible h.forall_exists_extension

/-- The middle torus `T² × {1 / 2}` of the thickened torus `T² × [0,1]` does not obstruct
smallness, although it is incompressible: it is boundary parallel. -/
theorem not_isObstruction_middleTorus :
    ¬ IsSmall.IsObstruction {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2} :=
  fun h => h.2.2.2.2.2 LevelTorus.isBoundaryParallel_level_half

/-- The middle disc `D² × {1 / 2}` of the solid cylinder `D² × [0,1]` does not obstruct
smallness: it is boundary parallel, being pushed up to the top end while its rim slides along
the side. -/
theorem not_isObstruction_middleDisc (z : ℂ) (hz : z = 0) :
    ¬ IsSmall.IsObstruction {p : closedBall z 1 × unitInterval | (p.2 : ℝ) = 1 / 2} := by
  subst hz
  refine fun h => h.2.2.2.2.2 ?_
  rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_closedBall_prod_unitInterval]
  refine isBoundaryParallelRel_slice _ (1 / 2) (by norm_num) (by norm_num)
    (fun _ => Or.inr (Or.inr rfl)) ?_
  rintro x t - (h | h | h)
  · exact Or.inl h
  · have h2 := congrArg Subtype.val h
    norm_num at h2
  · have h2 := congrArg Subtype.val h
    norm_num at h2

/-- The torus `{‖z‖ = 1}` of the open solid torus `ℂ × S¹` does not obstruct smallness, although
the open solid torus has no boundary for it to be parallel into: the disc `{‖z‖ ≤ 1} × {1}`
compresses it. -/
theorem not_isObstruction_standardTorus :
    ¬ IsSmall.IsObstruction {p : ℂ × Circle | ‖p.1‖ = 1} := fun h =>
  StandardTorus.not_isLoopContractible h.forall_exists_extension

/-- The Möbius band `{(r u, u²)}` of the solid torus `D² × S¹` does not obstruct smallness: it
is a properly embedded surface, but it is one-sided. -/
theorem not_isObstruction_moebiusBand (z : ℂ) (hz : z = 0) :
    ¬ IsSmall.IsObstruction {p : closedBall z 1 × Circle |
      ((p.1 : ℂ), p.2) ∈ range fun q : ℝ × Circle => ((q.1 : ℂ) * (q.2 : ℂ), q.2 ^ 2)} := by
  subst hz
  exact fun h => not_isTwoSided_moebiusBandIn_closedBall h.2.2.2.1

/-- A plane in `ℝ³` does not obstruct smallness: it is not compact. -/
theorem not_isObstruction_plane :
    ¬ IsSmall.IsObstruction {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} := by
  have hset : {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} = TopManifold.coordPlane 3 2 := by
    ext y
    constructor
    · intro h i hi
      have hi2 : i = 2 := Fin.ext (by have := i.2; simp only [Fin.val_two]; omega)
      rw [hi2]
      exact h
    · intro h
      exact h 2 le_rfl
  rw [hset]
  exact fun h => TopManifold.not_isCompact_coordPlane (n := 3) (k := 2) (by norm_num) h.2.1

/-- The empty set does not obstruct smallness: it is not connected. -/
theorem not_isObstruction_empty {M : Type*} [TopologicalSpace M] :
    ¬ IsSmall.IsObstruction (∅ : Set M) := fun h => h.2.2.1.nonempty.ne_empty rfl

end Examples

section Small

variable {M : Type*} [TopologicalSpace M]

/-- Smallness in its positive form: every compact, connected, two-sided, properly embedded
surface that is incompressible, or is a sphere bounding no ball, is boundary parallel. -/
theorem isSmall_iff_forall_isBoundaryParallel :
    IsSmall M ↔ ∀ S : Set M, TopManifold.IsProperSubmanifold 3 2 S → IsCompact S →
      IsConnected S → IsTwoSided S →
      (IsIncompressible S ∨
        (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ ¬ BoundsBall S)) →
      IsBoundaryParallel S := by
  constructor
  · intro h S h₁ h₂ h₃ h₄ h₅
    by_contra h₆
    exact h ⟨S, h₁, h₂, h₃, h₄, h₅, h₆⟩
  · rintro h ⟨S, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact h₆ (h S h₁ h₂ h₃ h₄ h₅)

/-- In a space without boundary nothing is boundary parallel: such a space is small exactly when
it contains no compact, connected, two-sided surface that is incompressible or is a sphere
bounding no ball. -/
theorem isSmall_iff_of_boundary_eq_empty (hB : TopManifold.boundary 3 M = ∅) :
    IsSmall M ↔ ¬ ∃ S : Set M, TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧
      IsConnected S ∧ IsTwoSided S ∧
      (IsIncompressible S ∨
        (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ ¬ BoundsBall S)) := by
  unfold IsSmall
  rw [not_iff_not]
  constructor
  · rintro ⟨S, h₁, h₂, h₃, h₄, h₅, -⟩
    exact ⟨S, h₁, h₂, h₃, h₄, h₅⟩
  · rintro ⟨S, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨S, h₁, h₂, h₃, h₄, h₅, ?_⟩
    rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hB]
    exact h₃.nonempty.ne_empty

/-- Connectedness of the surfaces is no restriction: a space is small exactly when it contains no
nonempty compact, properly embedded surface, connected or not, each of whose components is
two-sided, is incompressible or a sphere bounding no ball, and is not boundary parallel. -/
theorem isSmall_iff_not_exists_components :
    IsSmall M ↔ ¬ ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧
      ∀ s ∈ S, IsTwoSided (connectedComponentIn S s) ∧
        (IsIncompressible (connectedComponentIn S s) ∨
          (Nonempty (connectedComponentIn S s ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
            ¬ BoundsBall (connectedComponentIn S s))) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S s) := by
  unfold IsSmall
  rw [not_iff_not]
  constructor
  · rintro ⟨S, hS, hc, hconn, hb, hi, hpar⟩
    have hcomp : ∀ s ∈ S, connectedComponentIn S s = S := fun s hs =>
      hconn.isPreconnected.connectedComponentIn hs
    refine ⟨S, hconn.nonempty, hc, hS, fun s hs => ?_⟩
    rw [hcomp s hs]
    exact ⟨hb, hi, hpar⟩
  · rintro ⟨S, ⟨s, hs⟩, hc, hS, hall⟩
    obtain ⟨hb, hi, hpar⟩ := hall s hs
    have hcomp := hS.connectedComponentIn s
    exact ⟨connectedComponentIn S s, hcomp,
      hc.of_isClosed_subset hcomp.2.1 (connectedComponentIn_subset S s),
      isConnected_connectedComponentIn_iff.2 hs, hb, hi, hpar⟩

/-- The boundary may be described in any way: if `B` is the set of boundary points of `M`, then
`M` is small exactly when every compact, connected, properly embedded surface that is two-sided
relative to `B` and is incompressible, or a sphere bounding no ball, is parallel into `B`. -/
theorem isSmall_iff_of_boundary_eq {B : Set M} (hB : TopManifold.boundary 3 M = B) :
    IsSmall M ↔ ∀ S : Set M, TopManifold.IsProperSubmanifold 3 2 S → IsCompact S →
      IsConnected S → IsTwoSidedRel B S →
      (IsIncompressible S ∨
        (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ ¬ BoundsBall S)) →
      IsBoundaryParallelRel B S := by
  subst hB
  exact isSmall_iff_forall_isBoundaryParallel

/-- In a small space every two-sided embedded 2-sphere bounds a ball or is boundary parallel. -/
theorem IsSmall.boundsBall_or_isBoundaryParallel (h : IsSmall M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hb : IsTwoSided S)
    (he : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    BoundsBall S ∨ IsBoundaryParallel S := by
  by_contra hcon
  rw [not_or] at hcon
  exact h ⟨S, (isObstruction_iff_of_sphere he).2 ⟨hS, hb, hcon.1, hcon.2⟩⟩

/-- In a small 3-manifold every two-sided properly embedded disc is isotopic into the
boundary. -/
theorem IsSmall.isIsotopicIntoBoundary_of_disc (h : IsSmall M)
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hb : IsTwoSided S)
    (he : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) : IsIsotopicIntoBoundary S := by
  by_contra hcon
  exact h ⟨S, (isObstruction_iff_of_disc hM he).2 ⟨hS, hb, hcon⟩⟩

/-- In a small space every compact, connected, two-sided, properly embedded incompressible
surface is boundary parallel. -/
theorem IsSmall.isBoundaryParallel_of_isIncompressible (h : IsSmall M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hc : IsCompact S) (hconn : IsConnected S)
    (hb : IsTwoSided S) (hi : IsIncompressible S) : IsBoundaryParallel S := by
  by_contra hcon
  exact h ⟨S, hS, hc, hconn, hb, Or.inl hi, hcon⟩

/-- A small space without boundary is irreducible: a two-sided sphere bounding no ball would
obstruct smallness. -/
theorem IsSmall.isIrreducible [T2Space M] (h : IsSmall M)
    (hB : TopManifold.boundary 3 M = ∅) : IsIrreducible M := by
  intro c hc
  by_contra hball
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hemb : IsEmbedding fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (x, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hcompact : IsCompact (range fun x => c (x, 0)) := isCompact_range hemb.continuous
  refine h ⟨range fun x => c (x, 0),
    TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc hcompact.isClosed, hcompact,
    isConnected_range hemb.continuous, isTwoSided_range_of_isOpenEmbedding_real hc,
    Or.inr ⟨⟨hemb.toHomeomorph.symm⟩, hball⟩, ?_⟩
  rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hB]
  exact (range_nonempty _).ne_empty

/-- A small space contains no essential torus. -/
theorem IsSmall.not_isEssentialTorus [T2Space M] (h : IsSmall M) (T : Set M) :
    ¬ IsEssentialTorus T := by
  rintro ⟨⟨c, hc, rfl⟩, -, hinc, hpar, -⟩
  have himage : c '' {p : (Circle × Circle) × ℝ | p.2 = 0} = range fun y => c (y, 0) := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ht, rfl⟩
      have ht' : t = 0 := ht
      exact ⟨y, by rw [ht']⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(y, 0), rfl, rfl⟩
  rw [himage] at hinc hpar
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    { atlas := univ
      chartAt := fun y => (TopManifold.exists_chart_circle_prod_circle y).choose
      mem_chart_source := fun y => (TopManifold.exists_chart_circle_prod_circle y).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  have hemb : IsEmbedding fun y : Circle × Circle => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hcompact : IsCompact (range fun y => c (y, 0)) := isCompact_range hemb.continuous
  exact h ⟨range fun y => c (y, 0),
    TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc hcompact.isClosed, hcompact,
    isConnected_range hemb.continuous, isTwoSided_range_of_isOpenEmbedding_real hc,
    Or.inl hinc, hpar⟩

end Small

section Links

variable {M : Type*} [TopologicalSpace M]

/-- In an irreducible space the 2-spheres play no part: such a space is small exactly when it
contains no compact, connected, two-sided, properly embedded surface that is incompressible and
not boundary parallel. -/
theorem isSmall_iff_of_isIrreducible (hM : IsIrreducible M) :
    IsSmall M ↔ ¬ ∃ S : Set M, TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧
      IsConnected S ∧ IsTwoSided S ∧ IsIncompressible S ∧ ¬ IsBoundaryParallel S := by
  unfold IsSmall
  rw [not_iff_not]
  constructor
  · rintro ⟨S, h₁, h₂, h₃, h₄, hi | ⟨⟨e⟩, hn⟩, h₆⟩
    · exact ⟨S, h₁, h₂, h₃, h₄, hi, h₆⟩
    · exact (hn (hM.boundsBall_of_isTwoSided h₄ e)).elim
  · rintro ⟨S, h₁, h₂, h₃, h₄, hi, h₆⟩
    exact ⟨S, h₁, h₂, h₃, h₄, Or.inl hi, h₆⟩

/-- In a small space every incompressible and boundary-incompressible surface, of the kind that
makes a 3-manifold sufficiently large, is boundary parallel. -/
theorem IsSmall.isBoundaryParallel_of_isWitness (h : IsSmall M) {S : Set M}
    (hS : IsSufficientlyLarge.IsWitness S) : IsBoundaryParallel S :=
  h.isBoundaryParallel_of_isIncompressible hS.2.2.1 hS.1 hS.2.1 hS.2.2.2.1 hS.2.2.2.2.1

/-- A small space without boundary is not sufficiently large. -/
theorem IsSmall.not_isSufficientlyLarge (h : IsSmall M) (hB : TopManifold.boundary 3 M = ∅) :
    ¬ IsSufficientlyLarge M := by
  rintro ⟨S, hS⟩
  have hpar := h.isBoundaryParallel_of_isWitness hS
  rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hB] at hpar
  exact hS.2.1.nonempty.ne_empty hpar

/-- An irreducible space without boundary is small exactly when it is not sufficiently large. -/
theorem isSmall_iff_not_isSufficientlyLarge (hM : IsIrreducible M)
    (hB : TopManifold.boundary 3 M = ∅) : IsSmall M ↔ ¬ IsSufficientlyLarge M := by
  refine ⟨fun h => h.not_isSufficientlyLarge hB, fun h => ?_⟩
  rw [isSmall_iff_of_isIrreducible hM]
  rintro ⟨S, h₁, h₂, h₃, h₄, hi, -⟩
  exact h ⟨S, h₂, h₃, h₁, h₄, hi, isBoundaryIncompressible_of_boundary_eq_empty hB S⟩

/-- A small space contains no compact essential surface in the sense of Culler and Shalen,
connected or not: each component of such a surface would obstruct smallness.  This is the step
of the source's proof that uses smallness. -/
theorem IsSmall.not_isEssentialSystem (h : IsSmall M) {S : Set M} (hc : IsCompact S) :
    ¬ IsEssentialSystem S := by
  rintro ⟨hS, ⟨s, hs⟩, hb, hall⟩
  obtain ⟨hi, -, hpar⟩ := hall s hs
  have hcomp := hS.connectedComponentIn s
  exact h ⟨connectedComponentIn S s, hcomp,
    hc.of_isClosed_subset hcomp.2.1 (connectedComponentIn_subset S s),
    isConnected_connectedComponentIn_iff.2 hs, hb.connectedComponentIn hS s, Or.inl hi, hpar⟩

/-- The 3-sphere: by Alexander's theorem every two-sided 2-sphere in it bounds a ball, and it has
no boundary, so it is small exactly when it contains no compact, connected, two-sided
incompressible surface.  That it contains none is a consequence of the loop theorem. -/
theorem isSmall_threeSphere_iff (c : EuclideanSpace ℝ (Fin 4)) (hc : c = 0) :
    IsSmall (sphere c 1) ↔ ¬ ∃ S : Set (sphere c 1), TopManifold.IsProperSubmanifold 3 2 S ∧
      IsCompact S ∧ IsConnected S ∧ IsTwoSided S ∧ IsIncompressible S := by
  subst hc
  have hirr : IsIrreducible (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun _ hc =>
    exists_ball_of_bicollar_sphere hc
  have hB : TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ∅ :=
    TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) p, mem_chart_source _ p⟩
  rw [isSmall_iff_of_isIrreducible hirr]
  refine not_congr (exists_congr fun S => ?_)
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, -⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
    rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty hB]
    exact h₃.nonempty.ne_empty

end Links

section Invariance

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

/-- Obstructing smallness is invariant under homeomorphisms of the ambient space. -/
theorem isObstruction_image_iff (e : M ≃ₜ N) :
    IsSmall.IsObstruction (e '' S) ↔ IsSmall.IsObstruction S := by
  have h₁ : Nonempty (↥(e '' S) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun ⟨f⟩ => ⟨(e.image S).trans f⟩, fun ⟨f⟩ => ⟨(e.image S).symm.trans f⟩⟩
  unfold IsSmall.IsObstruction
  rw [TopManifold.isProperSubmanifold_image_homeomorph, e.isCompact_image,
    e.isConnected_image, isTwoSided_image_homeomorph_iff, isIncompressible_image_iff, h₁,
    Transport.boundsBall_image_iff, isBoundaryParallel_image_iff]

/-- Smallness is invariant under homeomorphisms. -/
theorem isSmall_iff_of_homeomorph (e : M ≃ₜ N) : IsSmall M ↔ IsSmall N := by
  unfold IsSmall
  rw [not_iff_not]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨e '' S, (isObstruction_image_iff e).2 hS⟩
  · rintro ⟨S, hS⟩
    have hSS : e '' (e.symm '' S) = S := Transport.symm_image_image e.symm S
    refine ⟨e.symm '' S, (isObstruction_image_iff e).1 ?_⟩
    rwa [hSS]

end Invariance

section NotSmall

/-- The product `S² × S¹` is not small: the sphere `S² × {1}` bounds no ball, and there is no
boundary for it to be parallel into. -/
theorem not_isSmall_sphere_prod_circle (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0) :
    ¬ IsSmall (sphere c 1 × Circle) := fun h =>
  h ⟨_, isObstruction_sphere_slice c hc⟩

/-- The solid torus `D² × S¹` is not small: its meridian disc, a surface with boundary, is not
boundary parallel. -/
theorem not_isSmall_solidTorus (z : ℂ) (hz : z = 0) : ¬ IsSmall (closedBall z 1 × Circle) :=
  fun h => h ⟨_, isObstruction_solidTorus_disc z hz⟩

/-- The 3-torus is not small: the torus `(S¹ × S¹) × {1}` is incompressible. -/
theorem not_isSmall_torus_prod_circle : ¬ IsSmall ((Circle × Circle) × Circle) := fun h =>
  h ⟨_, isObstruction_torus_slice⟩

end NotSmall

section Closed

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- For a manifold with boundary in Mathlib's sense the boundary is Mathlib's: such a manifold
is small exactly when every compact, connected, properly embedded surface that is two-sided
relative to `(𝓡∂ 3).boundary M` and is incompressible, or a sphere bounding no ball, is parallel
into `(𝓡∂ 3).boundary M`. -/
theorem isSmall_iff_modelBoundary :
    IsSmall M ↔ ∀ S : Set M, TopManifold.IsProperSubmanifold 3 2 S → IsCompact S →
      IsConnected S → IsTwoSidedRel ((𝓡∂ 3).boundary M) S →
      (IsIncompressible S ∨
        (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ ¬ BoundsBall S)) →
      IsBoundaryParallelRel ((𝓡∂ 3).boundary M) S :=
  isSmall_iff_of_boundary_eq TopManifold.boundary_eq_modelBoundary

/-- A small 3-manifold with empty boundary is irreducible. -/
theorem IsSmall.isIrreducible_of_boundaryless [T2Space M] [BoundarylessManifold (𝓡∂ 3) M]
    (h : IsSmall M) : IsIrreducible M :=
  h.isIrreducible (TopManifold.boundary_eq_modelBoundary.trans
    ModelWithCorners.Boundaryless.boundary_eq_empty)

/-- A closed, orientable, irreducible 3-manifold is small exactly when it is not a Haken
manifold. -/
theorem isSmall_iff_not_isHaken [IsManifold (𝓡∂ 3) 1 M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (ho : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hM : IsIrreducible M) : IsSmall M ↔ ¬ IsHaken M := by
  rw [isSmall_iff_not_isSufficientlyLarge hM (TopManifold.boundary_eq_modelBoundary.trans
    ModelWithCorners.Boundaryless.boundary_eq_empty)]
  exact ⟨fun h hH => h hH.2.2.2, fun h hSL => h ⟨inferInstance, ho, hM, hSL⟩⟩

/-- A small 3-manifold with empty boundary is not a Haken manifold. -/
theorem IsSmall.not_isHaken [IsManifold (𝓡∂ 3) 1 M] [BoundarylessManifold (𝓡∂ 3) M]
    (h : IsSmall M) : ¬ IsHaken M := fun hH =>
  h.not_isSufficientlyLarge (TopManifold.boundary_eq_modelBoundary.trans
    ModelWithCorners.Boundaryless.boundary_eq_empty) hH.2.2.2

end Closed

end Manifold3
