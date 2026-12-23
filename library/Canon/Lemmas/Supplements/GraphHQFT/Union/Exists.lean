/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.WeightedMap
import Canon.Lemmas.Supplements.GraphHQFT.Union.Ends
import Canon.Lemmas.Supplements.GraphHQFT.Union.Graph

/-!
# Disjoint unions of coloured cobordisms exist

## Main results

* `Supplements.GraphHQFT.exists_disjointUnion`: two coloured cobordisms have a disjoint union,
  with given disjoint unions of their ends.
-/

open Set Function Topology HQFT RibbonGraphB CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT FieldTheoryResults.HQFTUnique

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The first piece of a disjoint union of cobordisms is included in it. -/
theorem isInclusion_i {V V' W : XCobordism.{0} X x 2} (D : V.DisjointUnion V' W) :
    IsInclusion (V := V.toCobordism) (W := W.toCobordism) D.i where
  isLocalDiffeomorph := D.isLocalDiffeomorph_i
  injective := D.injective_i
  isPreserving := D.isPreserving_i
  mem_boundaryPoints := ColouredXGraph.mem_boundaryPoints_disjointUnion D

variable {L M L' M' L'' M'' : ColouredSurface S φ}

/-- **Two coloured cobordisms have a disjoint union** in every disjoint union of their manifolds. -/
theorem exists_disjointUnion_of_bare (D₀ : L.DisjointUnion L' L'') (D₁ : M.DisjointUnion M' M'')
    (P : ColouredCobordism L M) (P' : ColouredCobordism L' M')
    {Z : XCobordism.{0} PUnit.{1} PUnit.unit 2} (D : P.bare.DisjointUnion P'.bare Z) :
    ∃ Q : ColouredCobordism L'' M'', Q.bare = Z ∧
      Nonempty (ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) := by
  obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨g₁, hg₁⟩ := Quotient.exists_rep P'.mapClass
  let R : Bool → ColouredMappedGraph S φ := fun b =>
    cond b (P.withMap ⟨g₀, hg₀⟩) (P'.withMap ⟨g₁, hg₁⟩)
  let j : ∀ b, (R b).space.W → Z.toCobordism.W := fun b => match b with
    | true => D.i
    | false => D.j
  have hj : ∀ b, IsInclusion (j b) := fun b => by
    cases b
    exacts [isInclusion_i D.symm, isInclusion_i D]
  have hd : Pairwise fun b b' => Disjoint (range (j b)) (range (j b')) := by
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, D.isCompl_range.disjoint.symm, D.isCompl_range.disjoint, (h rfl).elim]
  have hu : range (j true) ∪ range (j false) = univ := D.isCompl_range.sup_eq_top
  have hc : ⋃ b, range (j b) = univ := iSup_bool_eq.trans hu
  obtain ⟨g, hg⟩ := ColouredMappedGraph.exists_pairMap R j
    (fun b => ⟨(hj b).isOpenEmbedding.isEmbedding, (hj b).isClopen_range.1⟩) hu
    fun p q h => (D.isCompl_range.disjoint.ne_of_mem (mem_range_self _) (mem_range_self _) h).elim
  let Q₀ := join (fun b => (R b).toMappedGraph) hj hd hc g hg
  let E₀ := joinEmbedding (fun b => (R b).toMappedGraph) hj hd hc g hg
  have hE₀ := bijective_joinEmbedding (fun b => (R b).toMappedGraph) hj hd hc g hg
  obtain ⟨u, hu'⟩ := MappedGraph.exists_colouring Q₀ R j E₀ hE₀
  let Q : ColouredMappedGraph S φ := { Q₀ with colouring := u }
  choose E hE using hu'
  let F : ∀ b, (R b).toColouredXGraph.Part Q.toColouredXGraph Q.rep (j b) := fun b =>
    (E b).part (hj b).keepsBoundary fun p hp => mem_iUnion.2 ⟨b, p, hp, rfl⟩
  have hs : ∀ b w, j b w ∈ Q.graph.support ↔ w ∈ (R b).graph.support := fun b w => by
    rw [← mem_iUnion_image_iff (fun b => (R b).toMappedGraph) hj hd
      (A := fun b => (R b).graph.support)]
    exact iff_of_eq (congrArg (j b w ∈ ·) (support_joinGraph (fun b => (R b).graph) hj hd))
  obtain ⟨f₀, h₀, h₀'⟩ := exists_xHomeomorph_of_unions D₀.bare D.base₀ P.source.toBase₀
    P'.source.toBase₀
  obtain ⟨f₁, h₁, h₁'⟩ := exists_xHomeomorph_of_unions D₁.bare D.base₁ P.target.toBase₁
    P'.target.toBase₁
  obtain ⟨s, hs₀, hs₁, hs₂⟩ := exists_endIso_pair (o := false) (F true) (F false) (hj true)
    (hj false) (hs true) (hs false) D₀ P.source P'.source
    ⟨f₀.toDiffeomorph, f₀.isPreserving, f₀.image_basepoints⟩
    (fun m => (congrArg Z.incl₀ (h₀ m)).trans (D.incl₀_i _).symm)
    (fun m => (congrArg Z.incl₀ (h₀' m)).trans (D.incl₀_j _).symm)
  obtain ⟨t, ht₀, ht₁, ht₂⟩ := exists_endIso_pair (o := true) (F true) (F false) (hj true)
    (hj false) (hs true) (hs false) D₁ P.target P'.target
    ⟨f₁.toDiffeomorph, f₁.isPreserving, f₁.image_basepoints⟩
    (fun m => (congrArg Z.incl₁ (h₁ m)).trans (D.incl₁_i _).symm)
    (fun m => (congrArg Z.incl₁ (h₁' m)).trans (D.incl₁_j _).symm)
  have hb := ColouredMappedGraph.isCompl_range (fun b => (E b).toGraphEmbedding) (by
    simp_rw [hE]
    exact hE₀)
  exact ⟨⟨Q.toColouredXGraph, s, t⟩, rfl, ⟨D, Q.rep, F true, F false,
    bijective_of_isCompl_range (E true).injective_arc (E false).injective_arc hb.1,
    bijective_of_isCompl_range (E true).injective_coupon (E false).injective_coupon hb.2,
    iSup_bool_eq, hs₁, hs₂, ht₁, ht₂⟩⟩

/-- **Two coloured cobordisms have a disjoint union**. -/
theorem exists_disjointUnion (D₀ : L.DisjointUnion L' L'') (D₁ : M.DisjointUnion M' M'')
    (P : ColouredCobordism L M) (P' : ColouredCobordism L' M') :
    ∃ Q : ColouredCobordism L'' M'', Nonempty (ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :=
  (exists_disjointUnion_of_bare D₀ D₁ P P' (sumCobordismUnion P.bare P'.bare)).imp
    fun _ => And.right

end Supplements.GraphHQFT

end
