/-
The double of a piece is a closed orientable irreducible manifold without involutions.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceIndecomposable
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.DoubleExists.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.DoubleIndecomposable
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.SphereBalls
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable

/-!
# The double of a piece

A piece with boundary doubles to a closed connected orientable 3-manifold whose seam is a flip cut
at each of its points.  Its group has no involution and, as the group of the piece and those of its
boundary components are indecomposable and nontrivial, fixes a vertex in trees with free edges.
So the double is irreducible.

## Main results

* `LowDimensionalTopology.IsPiece.exists_doubling`.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Canon (manifoldBoundary TwoSidedCut IsOrientableManifold)

noncomputable section

namespace LowDimensionalTopology

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

/-- The double of an oriented manifold along its boundary is orientable. -/
theorem Doubling.isOrientableManifold [CompactSpace X] (D : Doubling X M)
    (hX : TopManifold.IsTopologicalManifold 3 X) (o : TopManifold.Orientation 3 X)
    (hM : TopManifold.IsClosedManifold 3 M) (hD : D.seam = TopManifold.boundary 3 X) :
    IsOrientableManifold 3 M := by
  have := hX.t2Space
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  have := hM.t2Space
  have hc : ∀ b, IsClosedEmbedding (D.copy b) := fun b => (D.copy b).continuous.isClosedEmbedding
    fun x y h => by simpa [D.fold_copy] using congrArg D.fold h
  obtain ⟨ν, -, -⟩ := TopManifold.ROrientation.exists_of_glued hX.exists_halfSpace_chart
    (hc false) (hc true) D.range_copy_union
    (fun x y => (D.copy_false_eq_copy_true_iff x y).trans (by rw [hD]))
    ((D.copy false).continuous.comp continuous_subtype_val)
    ((hc false).injective.comp Subtype.val_injective)
    ((D.copy true).continuous.comp continuous_subtype_val)
    ((hc true).injective.comp Subtype.val_injective) μ
  have := hM.secondCountableTopology
  have := hM.compactSpace
  have hMT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM).1
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hMT
  let := cs
  have := IsManifold.of_le (I := (𝓡∂ 3)) (M := M) (m := 1) (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 3) M := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 (by
    rw [← Canon.manifoldBoundary_eq_boundary, ← hMT.boundary_eq_other, hM.boundary_eq_empty])
  have hB : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Manifold.isOrientableB_iff_nonempty_rOrientation.2
      (by rw [finrank_euclideanSpace_fin]; exact ⟨ν⟩)
  exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace hB

/-- A closed connected orientable manifold whose group fixes a vertex in trees is irreducible. -/
theorem isIrreducible_of_isClosedManifold [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (hor : IsOrientableManifold 3 M) {x₀ : M}
    (hfix : FixesVertexInTrees (FundamentalGroup M x₀)) : Manifold3.IsIrreducible M := by
  have := hM.t2Space
  have := hM.compactSpace
  have := hM.secondCountableTopology
  have hMT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM).1
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hMT
  let := cs
  have := IsManifold.of_le (I := (𝓡∂ 3)) (M := M) (m := 1) (n := ∞) (by simp)
  obtain ⟨o⟩ := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor
  exact isIrreducible_of_fixesVertexInTrees o (k := 0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by
      rw [iUnion_of_empty, ← Canon.manifoldBoundary_eq_boundary, ← hMT.boundary_eq_other,
        hM.boundary_eq_empty]⟩ hfix

namespace IsPiece

variable {x : PieceInput}

/-- The groups of the boundary of a piece are nontrivial in its group. -/
theorem peripheralSubgroupB_ne_bot (hx : IsPiece x) (s : manifoldBoundary 3 x.space) {p : x.space}
    (γ : Path (s : x.space) p) :
    FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 x.space) s γ ≠ ⊥ := by
  obtain ⟨hcpt, -, hM, ⟨o⟩, -⟩ := hx.isHaken
  have := hcpt
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  obtain ⟨-, hnt⟩ := fixesVertexInTrees_boundaryComponent (b := s.1)
    (NormalSurfaces.Haken.isOrientableManifold_of_orientation hM o) s.2 (by
      have hns := hx.noSphere
      rw [hM.boundary_eq_other] at hns
      exact hns s)
  obtain ⟨k, hk⟩ := exists_ne (1 : FundamentalGroup
    (connectedComponentIn (manifoldBoundary 3 x.space) s.1) ⟨s, mem_connectedComponentIn s.2⟩)
  have hinj : Canon.IsPi1Injective (manifoldBoundary 3 x.space) :=
    hM.boundary_eq_other ▸ hx.pi1Injective
  let j : C(connectedComponentIn (manifoldBoundary 3 x.space) s.1, manifoldBoundary 3 x.space) :=
    ⟨inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩
  intro hbot
  refine hk (hinj.connectedComponentIn s.1 ⟨s, mem_connectedComponentIn s.2⟩ ?_)
  have hmem : FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ s
        (FundamentalGroup.map j ⟨s, mem_connectedComponentIn s.2⟩ k)) ∈
      FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 x.space) s γ :=
    FundamentalGroup.mem_peripheralSubgroup_iff.2 ⟨_, rfl⟩
  rw [hbot, Subgroup.mem_bot, EmbeddingLike.map_eq_one_iff] at hmem
  rw [map_one]
  induction k using Path.Homotopic.Quotient.ind with | mk k => exact hmem

/-- **The double of a piece with boundary.** -/
theorem exists_doubling (hx : IsPiece x) (hb : (manifoldBoundary 3 x.space).Nonempty) :
    ∃ (M : Type) (_ : TopologicalSpace M) (D : Doubling x.space M) (C : TwoSidedCut M),
      TopManifold.IsClosedManifold 3 M ∧ IsOrientableManifold 3 M ∧ ConnectedSpace M ∧
      Manifold3.IsIrreducible M ∧ D.seam = manifoldBoundary 3 x.space ∧
      ∀ a₀, D.IsFlipCut a₀ C := by
  obtain ⟨hcpt, hconn, hX, ⟨o⟩, hirr, -⟩ := hx.isHaken
  have := hcpt
  have := hconn
  have := hX.pathConnectedSpace
  obtain ⟨M, _, D, C, hM, hD, hC, hflip, hloc⟩ := LowDimensionalTopology.exists_doubling hX.toOther
  have := hM.t2Space
  have hor := NormalSurfaces.Haken.isOrientableManifold_of_orientation hX o
  have hbe := hX.boundary_eq_other
  have hMo := D.isOrientableManifold hX o hM (hD.trans hbe.symm)
  have hMT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM).1
  obtain ⟨b, hb⟩ := hb
  have : PathConnectedSpace M := D.pathConnectedSpace ⟨b, hD ▸ hb⟩
  have := hMT.locallyPathConnectedSpace
  have hcut : ∀ a₀, D.IsFlipCut a₀ C := fun a₀ => ⟨hC, hflip, hloc, fun g hg =>
    NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_double hMT.semilocallySimplyConnected hor
      (hirr.toOther hX) ⟨b, hb⟩ (fun z hz => ⟨fun f => by
        have hns := hx.noSphere
        rw [hbe] at hns
        exact (hns ⟨z, hz⟩).false ((IsEmbedding.subtypeVal.homeomorphImage _).trans
          ((Homeomorph.setCongr (connectedComponentIn_eq_image hz).symm).trans f))⟩)
      D.fold (D.copy false) (D.copy true) (fun z => ⟨D.fold_copy _ z, D.fold_copy _ z⟩)
      D.range_copy_union
      (fun z w => (D.copy_false_eq_copy_true_iff z w).trans (by rw [hD, hbe])) hg⟩
  refine ⟨M, inferInstance, D, C, hM, hMo, inferInstance, ?_, hD, hcut⟩
  refine isIrreducible_of_isClosedManifold hM hMo ((hcut ⟨b, hD ▸ hb⟩).fixesVertexInTrees
    (hx.fixesVertexInTrees b) fun s γ => ?_)
  have key : ∀ S, S = manifoldBoundary 3 x.space → ∀ (s : S) (γ : Path (s : x.space) b),
      FundamentalGroup.peripheralSubgroupB S s γ ≠ ⊥ := by
    rintro _ rfl s γ
    exact hx.peripheralSubgroupB_ne_bot s γ
  exact key _ hD s γ

end IsPiece

end LowDimensionalTopology

end
