/-
The mirror group of a piece at chosen labels of the boundary components.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Transport
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Homeomorph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.SideTransport

/-!
# The boundary model of a piece

One label is chosen on each boundary component, with a path to the base label that the presented
group does not see.  The presented mirror group of the piece is then the mirror group of the
boundary groups at these points, forgetting the mirrors being the map to the base.

## Main definitions and results

* `LowDimensionalTopology.BoundaryModel`: the chosen labels, paths and the isomorphism.
* `LowDimensionalTopology.IsPiece.exists_boundaryModel`: it exists.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

/-- Chosen labels on the boundary components of a piece, with paths to the base, and the mirror
group at them. -/
structure BoundaryModel {x : PieceInput} (hx : IsPiece x) {a : ℕ} {P : List (List ℕ)}
    (hP : treeTest x.1 a P = true) where
  /-- The number of components. -/
  num : ℕ
  /-- The chosen labels. -/
  rep : Fin num → ℕ
  /-- They are on the sides. -/
  rep_mem : ∀ j, SameMember x.sides (rep j) (rep j)
  /-- Each label of the sides is reached from one of them. -/
  exists_walk : ∀ v, SameMember x.sides v v → ∃! j, ∃ l, isWalk x.sides (rep j) v l
  /-- Each point of the sides is joined to one of them. -/
  exists_joined : ∀ p : tetrahedraSpace x.sides, ∃! j, Joined (labelVertex (rep_mem j)) p
  /-- The paths to the base. -/
  path : ∀ j, Path ((hx.boundaryEquiv.symm (labelVertex (rep_mem j))) : x.space)
    (labelVertex (treeTest_iff.1 hP).2.1)
  /-- The presented group does not see the paths. -/
  path_value : ∀ j, toListed x.1 P ((labelTransport x.1).toFun (path j)) = 1
  /-- The isomorphism. -/
  equiv : listedGroup (mirrorPresentation x.1 P (sideList x.1)) ≃*
    MirrorGroup (boundaryGroups (fun j => hx.boundaryEquiv.symm (labelVertex (rep_mem j))) path)
  /-- The mirror of a chosen label is the mirror of its component. -/
  equiv_mirror : ∀ j, equiv (mirrorVal x.1 P (sideList x.1) (rep j)) = MirrorGroup.mirror _ j
  /-- Forgetting the mirrors is the map to the base. -/
  toBase_equiv : ∀ u, MirrorGroup.toBase _ (equiv u) =
    (loopEquiv hP (treeTest_iff.1 hP).2.1).symm (foldHom hP (sideList x.1) u)
  /-- The elements without mirrors are those of the base. -/
  equiv_incl : ∀ g, equiv (mirrorIncl hP (sideList x.1) g) =
    MirrorGroup.incl _ ((loopEquiv hP (treeTest_iff.1 hP).2.1).symm g)

namespace BoundaryModel

variable {x : PieceInput} {hx : IsPiece x} {a : ℕ} {P : List (List ℕ)}
  {hP : treeTest x.1 a P = true} (B : BoundaryModel hx hP)

/-- The chosen points of the boundary. -/
abbrev point (j : Fin B.num) : manifoldBoundary 3 x.space :=
  hx.boundaryEquiv.symm (labelVertex (B.rep_mem j))

/-- The chosen points meet every component once. -/
theorem bijective_mk : Function.Bijective fun j => ConnectedComponents.mk (B.point j) := by
  let _ := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 2))
    (tetrahedraSpace x.sides) hx.isSignedSurface.chart
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (tetrahedraSpace x.sides)
  have key : ∀ (p : tetrahedraSpace x.sides) (j : Fin B.num),
      ConnectedComponents.mk (B.point j) = ConnectedComponents.mk (hx.boundaryEquiv.symm p) ↔
        Joined (labelVertex (B.rep_mem j)) p := by
    intro p j
    rw [ConnectedComponents.coe_eq_coe', point]
    constructor
    · intro h
      have := hx.boundaryEquiv.continuous.mapsTo_connectedComponent _ h
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
        ← pathComponent_eq_connectedComponent] at this
      exact this.symm
    · intro h
      refine hx.boundaryEquiv.symm.continuous.mapsTo_connectedComponent _ ?_
      rw [← pathComponent_eq_connectedComponent]
      exact h.symm
  constructor
  · intro i j h
    exact (B.exists_joined (labelVertex (B.rep_mem j))).unique
      ((key _ i).1 h) (Joined.refl _)
  · intro q
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨j, hj, -⟩ := B.exists_joined (hx.boundaryEquiv p)
    refine ⟨j, ?_⟩
    have := (key _ j).2 hj
    rwa [Homeomorph.symm_apply_apply] at this

end BoundaryModel

/-- **The boundary model exists.** -/
theorem IsPiece.exists_boundaryModel {x : PieceInput} (hx : IsPiece x) {a : ℕ}
    {P : List (List ℕ)} (hP : treeTest x.1 a P = true) : Nonempty (BoundaryModel hx hP) := by
  have hL : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  obtain ⟨k, rep, hmem, hwalk, hjoin⟩ := exists_classReps x.1 (sideList x.1)
  choose γ hγ using fun j => exists_path_toListed_eq_one hP hL (hmem j) (treeTest_iff.1 hP).2.1
  obtain ⟨e, hei, hej, -⟩ := exists_mirrorEquiv hP hL rep hmem hwalk
  set φ := (loopEquiv hP (treeTest_iff.1 hP).2.1).symm with hφ
  have hset : manifoldBoundary 3 x.space = sublistPart x.1 (sideList x.1) :=
    Set.ext fun p => hx.mem_manifoldBoundary_iff
  have hcongr : ∀ {s t : Set x.space}, s = t → ∀ (p : x.space) (hs : p ∈ s) (ht : p ∈ t)
      (δ : Path p (labelVertex (treeTest_iff.1 hP).2.1)),
      FundamentalGroup.peripheralSubgroupB s ⟨p, hs⟩ δ =
        FundamentalGroup.peripheralSubgroupB t ⟨p, ht⟩ δ := by
    rintro s t rfl p hs ht δ
    rfl
  have hper : ∀ j, FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 x.space)
      (hx.boundaryEquiv.symm (labelVertex (hmem j))) (γ j) =
      FundamentalGroup.peripheralSubgroupB (sublistPart x.1 (sideList x.1))
        (partVertex hL (hmem j)) (γ j) := fun j => hcongr hset _ _ _ _
  obtain ⟨Θ, hΘi, hΘr, -⟩ := MirrorGroup.exists_mulEquiv
    (H := fun j => walkSubgroup x.1 P (sideList x.1) (rep j))
    (H' := boundaryGroups (fun j => hx.boundaryEquiv.symm (labelVertex (hmem j))) γ)
    φ (Equiv.refl _) (fun _ => 1) fun j g => by
      rw [inv_one, one_mul, mul_one, Equiv.refl_apply]
      show _ ↔ φ g ∈ FundamentalGroup.peripheralSubgroupB _ _ _
      rw [hper, ← map_peripheralSubgroupB hP hL (hmem j) _ (γ j) (hγ j)]
      exact Subgroup.mem_map_equiv
  refine ⟨⟨k, rep, hmem, hwalk, hjoin, γ, hγ, e.trans Θ, fun j => ?_, fun u => ?_, fun g => ?_⟩⟩
  · rw [MulEquiv.trans_apply, hej, hΘr, map_one, one_mul, inv_one, mul_one]
    rfl
  · refine DFunLike.congr_fun (mirrorHom_ext hP (F := (MirrorGroup.toBase _).comp
      (e.trans Θ).toMonoidHom) (F' := φ.toMonoidHom.comp (foldHom hP (sideList x.1)))
      (MonoidHom.ext fun g => ?_) fun v hv => ?_) u
    · show MirrorGroup.toBase _ (Θ (e (mirrorIncl hP _ g))) =
        φ (foldHom hP _ (mirrorIncl hP _ g))
      rw [hei, hΘi, MirrorGroup.toBase_incl, foldHom_mirrorIncl]
    · show MirrorGroup.toBase _ (Θ (e (mirrorVal x.1 P _ v))) = φ (foldHom hP _ _)
      rw [foldHom_mirrorVal hP hv, map_one]
      by_cases hm : SameMember (x.1.1, sideList x.1) v v
      · obtain ⟨j, ⟨l, hl⟩, -⟩ := hwalk v hm
        rw [mirrorVal_eq_conj_of_walk hP hl]
        simp [hej, hei, hΘi, hΘr]
      · rw [mirrorVal_eq_one hv hm]
        simp
  · rw [MulEquiv.trans_apply, hei, hΘi]

end LowDimensionalTopology

end
