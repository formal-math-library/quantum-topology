/-
Plans of irreducible manifolds all of whose components have boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Manifold3.Hierarchy.Proofs.Bounded.Induction
import Canon.Manifold3.Hierarchy.Proofs.CutCore
import Canon.Manifold3.Hierarchy.Proofs.Realise
import Canon.Manifold3.Hierarchy.Proofs.StageStep
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Plans of manifolds with boundary

A compact orientable irreducible 3-manifold all of whose components have boundary has a plan: smooth
two-sided surfaces are realised flat in lists, and in the side model of a component the plans pass
back along the cuts of `property_of_witness_cuts`.

## Main results

* `NormalSurfaces.Haken.Hierarchy.hasPlan_of_bounded`.
-/

noncomputable section

open Set Function Metric Topology Manifold3
open NormalSurface NormalSurfaces.Retriangulate
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

/-- A space has a plan when its components have plans. -/
theorem HasPlan.of_connectedComponents {step : ℕ × List (List ℕ) → List ℕ → Prop}
    (hjoin : PassesToJoin step) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] (h : ∀ x : X, HasPlan step (connectedComponent x)) :
    HasPlan step X := by
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  refine HasPlan.of_iUnion hjoin (U := fun c : ConnectedComponents X => (↑) ⁻¹' {c})
    (fun c => (isClopen_discrete _).preimage ConnectedComponents.continuous_coe)
    (fun a b hab => (disjoint_singleton.2 hab).preimage _)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨ConnectedComponents.mk x, by simp⟩) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact (h x).of_homeomorph (Homeomorph.setCongr connectedComponents_preimage_singleton.symm)

variable {test : ℕ × List (List ℕ) → List ℕ → Bool}

/-- **A compact orientable irreducible manifold all of whose components have boundary has a
plan.** -/
theorem hasPlan_of_bounded (hexact : IsExactTest test)
    {M : Type} [TopologicalSpace M] [CompactSpace M] (hM : Canon.IsOrientableManifold 3 M)
    (hi : Manifold3.IsIrreducible M)
    (hbd : ∀ x : M, (connectedComponent x ∩ TopManifold.boundary 3 M).Nonempty) :
    HasPlan (IsStageStep test) M := by
  have := hM.1.t2Space
  have := hM.1.locallyPathConnectedSpace
  have hjoin : PassesToJoin (IsStageStep test) := passesToJoin_isStageStep hexact
  refine HasPlan.of_connectedComponents hjoin fun x => ?_
  have hemb : IsOpenEmbedding (Subtype.val : connectedComponent x → M) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have hcl : IsClosed (range (Subtype.val : connectedComponent x → M)) := by
    rw [Subtype.range_coe]
    exact isClosed_connectedComponent
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hMx := hM.of_isOpenEmbedding hemb
  have hbdx : (Canon.manifoldBoundary 3 (connectedComponent x)).Nonempty := by
    obtain ⟨z, hz, hzb⟩ := hbd x
    exact ⟨⟨z, hz⟩, TopManifold.boundary_subset_other
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hemb ⟨z, hz⟩).1 hzb)⟩
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, hne, e, -⟩ :=
    ((hi.of_isOpenEmbedding_of_isClosed_range hemb hcl).toOther (.ofOther hMx.1)).exists_sideModel
      hMx hbdx
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) P
  refine HasPlan.of_homeomorph (X := {p // 0 ≤ h p}) ?_ e.symm
  refine property_of_witness_cuts o hP (R := fun k => HasPlan (IsStageStep test) {p // 0 ≤ k p})
    (fun h k _ _ hk e => hk.of_homeomorph e.symm) ?_ ?_ ?_ hh hb hr hne
  · intro h hh hcomp
    have : LocallyPathConnectedSpace {p // 0 ≤ h p} := hh.locallyPathConnectedSpace
    have : CompactSpace {p // 0 ≤ h p} := isCompact_iff_compactSpace.1 hh.isCompact
    refine HasPlan.of_connectedComponents hjoin fun z => ?_
    obtain ⟨k, -, hk0, hplan⟩ := hcomp z.1 z.2
    exact hplan.of_homeomorph ((Homeomorph.setCongr (hk0.trans
      (connectedComponentIn_eq_image (F := {p | 0 ≤ h p}) z.2))).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm)
  · rintro k - ⟨φ⟩
    exact .balls (n := 1) ((Homeomorph.uniqueProd (Fin 1) _).trans φ.symm)
  · intro k k' _ _ S D hk hb hS hconn hw hk' ⟨φ⟩ hplan
    have : CompactSpace {p // 0 ≤ k p} := isCompact_iff_compactSpace.1 hk.isCompact
    obtain ⟨d, V, y, f, hd, hlab, hy, hS', hZ⟩ := exists_flatRealisation hS.1.isCompact D
    exact HasPlan.of_realised hexact
      (hk.isOrientableManifold (Canon.isOrientableManifold_of_manifoldOrientation o))
      (isIrreducible_side o hk hb) hS.1.isCompact hw hconn hd hlab hy f hS'
      (isCutAlong_cutCore hS.1.isCompact D) hZ (isCutAlong_cutCore hS.1.isCompact D)
      (hplan.of_homeomorph φ.symm)

end NormalSurfaces.Haken.Hierarchy

end
