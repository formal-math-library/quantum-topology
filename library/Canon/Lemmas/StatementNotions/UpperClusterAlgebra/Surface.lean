/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.LabelMatrix
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.AtOne
import Canon.Lemmas.Surface.DartPattern.SurfaceType
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.IdealVertex

/-!
# The cluster algebra of an unpunctured surface is its upper cluster algebra

At a seed of full rank whose exchange matrix is the signed adjacency matrix of an ideal
triangulation of a surface with at least two marked points, all on the boundary, the elements of
the cluster algebra are those that are Laurent polynomials in every cluster.

## Main results

* `StatementNotions.UpperClusterAlgebra.mem_clusterAlgebra_iff_forall_mem_laurentRing`
-/

open Set Function Surface
open scoped Manifold

noncomputable section

namespace StatementNotions.UpperClusterAlgebra

open MarkedSurface ClusterAlgebra Cluster

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]

/-- Every face of a realisation is joined to two corners at different ideal vertices when there
are at least two marked points. -/
theorem exists_vertex_ne {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (hM : 2 ≤ M.card)
    {ι : Type*} {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) (f : Fin R.faceCount) :
    ∃ (g g' : Fin R.faceCount) (k l : Fin 3),
      Relation.ReflTransGen (FaceLinked R.triangulation.side) f g ∧
      Relation.ReflTransGen (FaceLinked R.triangulation.side) f g' ∧
      R.triangulation.vertex g k ≠ R.triangulation.vertex g' l := by
  have : ConnectedSpace {x : S // x ∉ M} := connectedSpace_notMem M
  refine R.triangulation.exists_vertex_ne_of_nontrivial_vertexSet (fun s => ?_) f
  let U : TopologicalSpace.Opens S := ⟨(↑M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩
  let T' : Surface.IdealTriangulation U (Fin R.faceCount) (ι ⊕ Fin R.segmentCount) :=
    R.triangulation
  have hj : Topology.IsOpenEmbedding
      (Subtype.val ∘ T'.toHomeomorph : IdealRealization T'.side → S) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp T'.toHomeomorph.isOpenEmbedding
  have hr : range (Subtype.val ∘ T'.toHomeomorph : IdealRealization T'.side → S) =
      (↑M : Set S)ᶜ := by
    rw [range_comp, T'.toHomeomorph.surjective.range_eq, image_univ]
    exact Subtype.range_coe
  have hcard := IdealRealization.ncard_eq_card_quot_cornerGlued T'.side_le_two M.finite_toSet hj hr
  rw [ncard_coe_finset] at hcard
  have hfin : Finite (Quot (CornerGlued T'.side)) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨v, w, hvw⟩ := Finite.one_lt_card_iff_nontrivial.1 (hcard ▸ hM : 1 < Nat.card _)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  have hmem : ∀ v : R.triangulation.Vertex, v ∈ R.triangulation.vertexSet univ := fun v => by
    obtain ⟨g, k, rfl⟩ := R.triangulation.exists_vertex_eq v
    exact ⟨g, k, by simpa using R.triangulation.faceSet_nonempty g, rfl⟩
  exact ⟨v, hmem v, w, hmem w, hvw⟩

/-- **The cluster algebra is the upper cluster algebra**: at a seed of full rank whose exchange
matrix is that of an ideal triangulation of a surface with at least two marked points, all on the
boundary, the cluster algebra consists of the elements that are Laurent polynomials in the cluster
of every seed. -/
theorem mem_clusterAlgebra_iff_forall_mem_laurentRing {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {T : ι → Arc (𝓡∂ 2) M}
    (R : Realisation o T) {P : Type*} [CoefficientSemifield P] {gen : J → P}
    (hgen : IsTropicalSemifield gen) {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F ι} {C : Matrix J ι ℤ} (hB₀ : S₀.B = R.matrix)
    (hy₀ : ∀ j, S₀.y j = ∏ i, gen i ^ C i j)
    (hrank : ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = Fintype.card ι) {z : F} :
    z ∈ S₀.clusterAlgebra ↔ ∀ S', S₀.Reachable S' → z ∈ S'.laurentRing := by
  classical
  have hB : ∀ i j, S₀.B i j = -R.triangulation.skewAdjacency (Sum.inl i) (Sum.inl j) :=
    fun i j => by
      rw [hB₀, ← R.labelMatrix_inl (R.not_isFolded_of_boundary hbd)]
      rfl
  obtain ⟨Q, hQ⟩ := exists_isSeedAtOne hgen S₀ (fun i j => by
    rw [hB, hB, R.triangulation.skewAdjacency_apply_eq_neg]) hy₀ hrank
  rw [← hQ.mem_clusterAlgebra_iff hgen, ← hQ.mem_upperClusterAlgebra_iff hgen]
  suffices h : Q.clusterAlgebra = Q.upperClusterAlgebra by rw [h]
  refine clusterAlgebra_eq_upperClusterAlgebra_of_side R.triangulation.side
    R.triangulation.side_le_two
    (R.triangulation.exists_boundary_end_of_isBoundaryVertex (R.isBoundaryVertex hbd))
    (fun f => ?_) Q ?_
  · obtain ⟨g, g', k, l, hg, hg', hne⟩ := exists_vertex_ne hM R f
    exact ⟨g, g', k, l, hg, hg', fun h => hne (R.triangulation.vertex_eq_vertex_iff.2 h)⟩
  · let c : ι ≃ clusterLabels ι J := Equiv.ofBijective _ clusterLabel_bijective
    have hin : ∀ i : ι, ¬ R.triangulation.IsBoundaryEdge (Sum.inl i) := fun i h => by
      simpa using (R.isBoundaryEdge_iff _).1 h
    let d : ι → {e // ¬ R.triangulation.IsBoundaryEdge e} := fun i => ⟨Sum.inl i, hin i⟩
    have hd : Bijective d := by
      refine ⟨fun i j h => Sum.inl_injective (congrArg Subtype.val h), ?_⟩
      rintro ⟨i | s, h⟩
      · exact ⟨i, rfl⟩
      · exact absurd ((R.isBoundaryEdge_iff _).2 rfl) h
    refine DartPattern.sameExchangeType_of_bijective (d ∘ c.symm) (hd.comp c.symm.bijective) _ _
      fun a b => ?_
    obtain ⟨i, rfl⟩ := c.surjective a
    obtain ⟨j, rfl⟩ := c.surjective b
    rw [comp_apply, comp_apply, c.symm_apply_apply, c.symm_apply_apply]
    exact ((hQ.B_inl i j).trans (by rw [hB, neg_neg]; rfl)).symm

end StatementNotions.UpperClusterAlgebra

end
