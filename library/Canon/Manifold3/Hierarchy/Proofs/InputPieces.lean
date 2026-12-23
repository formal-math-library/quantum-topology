/-
The inputs of the hierarchy algorithm: irreducible, without involutions in fundamental groups.
-/
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Manifold3.Hierarchy.Proofs.WitnessInjective
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCriterion
import Canon.Manifold3.TopologicalHaken.Proofs.InputInvolutions

/-!
# Haken manifolds and balls have no involutions

A witness surface is injective on fundamental groups by the loop theorem, and so is each of its
components; in a closed manifold their groups are infinite.  So the fundamental group of a Haken
manifold has no element of order two, as that of a ball, and both are irreducible.

## Main results

* `NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_piece`
* `NormalSurfaces.Haken.Hierarchy.isIrreducible_and_eq_one_of_mul_self`
-/

open Set Function Metric Topology Manifold3

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M]

/-- A component of a surface is open in it. -/
private theorem isOpenEmbedding_inclusion_component {S : Set M} {x : M}
    (hS : Canon.IsTopologicalManifoldWithBoundary 2 S) (hx : x ∈ S) :
    IsOpenEmbedding (inclusion (connectedComponentIn_subset S x)) := by
  have := hS.locallyPathConnectedSpace
  refine ⟨.inclusion _, ?_⟩
  rw [range_inclusion]
  show IsOpen (Subtype.val ⁻¹' connectedComponentIn S x : Set S)
  rw [connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
  exact isOpen_connectedComponent

/-- The fundamental group of a closed Haken manifold is infinite, as that of a component of a
witness surface. -/
theorem infinite_fundamentalGroup_of_closed [CompactSpace M] [ConnectedSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hb : Canon.manifoldBoundary 3 M = ∅) {S : Set M}
    (hw : IsTopologicalHaken.IsWitness S) (x : M) : Infinite (FundamentalGroup M x) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hor.1
  have := hM.t2Space
  have hinj := isPi1Injective_of_isWitness hM hw
  obtain ⟨-, h2, -, hS, hSb', hScl, hne, hsph, hproj, -⟩ := hw
  have hSb : Canon.manifoldBoundary 2 S = ∅ := eq_empty_of_forall_notMem fun y hy => by
    have := hSb' y ((TopManifold.boundary_eq_other_of_other hS.toOther).symm ▸ hy)
    rw [hM.boundary_eq_other, hb] at this
    exact this
  obtain ⟨z, hz⟩ := hne
  have hC := isWitness_connectedComponentIn hM hScl.isCompact
    (h2.toOther hM hS) hS.toOther hSb hinj hz ⟨fun φ => hsph z hz ⟨φ⟩⟩
    ⟨fun φ => hproj z hz (Canon.nonempty_homeomorph_realProjectivePlane_iff.1 ⟨φ⟩)⟩
  obtain ⟨hK, hCc, -, hC2, -⟩ := hC
  obtain ⟨b, hbe, h0, hn⟩ := (Manifold3.isTwoSided_iff_of_isCompact hK).1 hC2
  obtain ⟨c, hc, hc0⟩ := Manifold3.exists_isOpenEmbedding_real_of_bicollarNhd hK hbe h0 hn
  let C : Canon.TwoSidedCut M := ⟨connectedComponentIn S z, c, hK, hc, hc0⟩
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hCc
  have hi := isOpenEmbedding_inclusion_component hS.toOther hz
  have hCb : Canon.manifoldInterior 2 C.surface = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun y hy =>
      (hSb.subset ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hi y).2 hy)).elim)
  let s : C.surface := Classical.arbitrary _
  have := C.infinite_fundamentalGroup hor hCb ⟨fun φ => hsph z hz ⟨φ⟩⟩ s
  have hinf : Infinite (FundamentalGroup M s.1) :=
    Infinite.of_injective _ ((hinj.connectedComponentIn z) s)
  have := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact Infinite.of_injective _
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s.1 x).injective

/-- A compact connected orientable irreducible 3-manifold with boundary has no involutions in its
fundamental group: with a sphere in the boundary it is a ball. -/
theorem eq_one_of_mul_self_piece {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] (hor : Canon.IsOrientableManifold 3 Y) (hirr : Manifold3.IsIrreducible Y)
    (hb : (Canon.manifoldBoundary 3 Y).Nonempty) {y : Y} {p : FundamentalGroup Y y}
    (hp : p * p = 1) : p = 1 := by
  have hY := TopManifold.IsTopologicalManifold.ofOther hor.1
  by_cases hs : ∀ z ∈ Canon.manifoldBoundary 3 Y,
      IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 Y) z ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · exact eq_one_of_mul_self_of_boundary hor (hirr.toOther hY) hb hs hp
  push Not at hs
  obtain ⟨z, hz, ⟨φ⟩⟩ := hs
  rw [← hY.boundary_eq_other] at hz φ
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_boundary_sphere hY hor hirr hz φ
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  exact (FundamentalGroup.map_homeomorph_bijective e y).1 (Subsingleton.elim _ _)

/-- **A Haken manifold or ball is irreducible and has no involution in its fundamental group.** -/
theorem isIrreducible_and_eq_one_of_mul_self
    (h : IsTopologicalHaken M ∨
      Nonempty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Manifold3.IsIrreducible M ∧ ∀ (x : M) (g : FundamentalGroup M x), g * g = 1 → g = 1 := by
  have hball : ∀ e : M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ (x : M) (g : FundamentalGroup M x), g * g = 1 → g = 1 := fun e x g _ => by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      (nonempty_closedBall.2 zero_le_one)
    have := e.contractibleSpace
    exact Subsingleton.elim _ _
  rcases h with ⟨hc, hcon, hM, ⟨o⟩, hirr, S, hS⟩ | ⟨⟨e⟩⟩
  · refine ⟨hirr, fun x g hg => ?_⟩
    have := hc
    have := hcon
    have hor := isOrientableManifold_of_orientation hM o
    rcases (Canon.manifoldBoundary 3 M).eq_empty_or_nonempty with hb | hb
    · have := infinite_fundamentalGroup_of_closed hor hb hS x
      exact NormalSurfaces.Haken.eq_one_of_mul_self hor (hirr.toOther hM) hg
    · exact eq_one_of_mul_self_piece hor hirr hb hg
  · have hb : Manifold3.IsIrreducible (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun _ hc => exists_ball_of_bicollar_closedBall finrank_euclideanSpace_fin hc
    exact ⟨hb.of_isOpenEmbedding_of_isClosed_range e.isOpenEmbedding
      e.isClosedEmbedding.isClosed_range, hball e⟩

end NormalSurfaces.Haken.Hierarchy
