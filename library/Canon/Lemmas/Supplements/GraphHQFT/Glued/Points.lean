/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Composite
import Canon.Lemmas.Supplements.GraphHQFT.GluedSupport

/-!
# Base points of a glued graph

A manifold is covered by pieces that meet in their boundaries, and a graph in it consists, up to
parts that are so small that they meet no base point, of graphs in the pieces.  Then the base points
of the closed components are those of the pieces and some of those of their boundaries.

## Main results

* `Supplements.GraphHQFT.exists_gluedPoints`: the base points.
* `Supplements.GraphHQFT.GluedGraph.exists_points`: those of the glued graph of two cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **The base points of the pieces** of a manifold are base points for a graph `K` in it, together
with some of those of their boundaries. -/
theorem exists_gluedPoints {ι : Type*} (P : ι → MappedGraph X x) {W : HQFT.Cobordism.{0} 2}
    {j : ∀ i, (P i).space.W → W.W} (hj : ∀ i, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j i))
    (hp : ∀ i, (P i).space.orientation.IsPreserving W.orientation (j i))
    (hinj : ∀ i, Function.Injective (j i))
    (hdisj : Pairwise fun i i' =>
      Disjoint (j i '' (𝓡∂ (2 + 1)).interior (P i).space.W) (range (j i')))
    {K : Set W.W} (hK : ∀ i, j i '' (P i).graph.support ⊆ K)
    (hK' : ∀ w ∈ K, ∃ i, ∃ v ∈ (P i).graph.support, j i v ∈ connectedComponent w)
    (hb : ∀ i, ∀ p ∈ boundaryPoints (P i).space ∪ (P i).points, j i p ∉ K) :
    ∃ p ⊆ ⋃ i, j i '' boundaryPoints (P i).space,
      (∀ q ∈ (⋃ i, j i '' (P i).points) ∪ p, q ∉ K ∧
        Disjoint (connectedComponent q) ((𝓡∂ (2 + 1)).boundary W.W) ∧
          (connectedComponent q ∩ K).Nonempty) ∧
        ∀ w ∈ K, Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) →
          ∃! q, q ∈ (⋃ i, j i '' (P i).points) ∪ p ∧ q ∈ connectedComponent w := by
  set U : Set W.W := ⋃ i, j i '' (P i).points
  obtain ⟨points, hA, h₁, h₂⟩ := exists_points (S := K)
    (A := U ∪ {q ∈ ⋃ i, j i '' boundaryPoints (P i).space | Disjoint (connectedComponent q) U})
    fun w hw _ => by
      by_cases hU : Disjoint (connectedComponent w) U
      · obtain ⟨i, v, hi, hv⟩ := hK' w hw
        obtain ⟨p, hpv⟩ := (P i).exists_point hi
        have hpw := connectedComponent_eq hv ▸
          (hj i).continuous.image_connectedComponent_subset v (mem_image_of_mem _ hpv)
        exact ⟨j i p.1, hpw, hb i _ p.2, .inr ⟨mem_iUnion.2 ⟨i, p.1, p.2.resolve_right fun hp =>
          disjoint_left.1 hU hpw (mem_iUnion.2 ⟨i, p.1, hp, rfl⟩), rfl⟩,
            connectedComponent_eq hpw ▸ hU⟩⟩
      · obtain ⟨q, hqw, hq⟩ := not_disjoint_iff.1 hU
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact ⟨_, hqw, hb i _ (.inr hp), .inl hq⟩
  have hU : U ⊆ points := fun q hq => by
    obtain ⟨i, q, hqi, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨-, hd, w, hwq, hw⟩ := (P i).point_mem q hqi
    rw [connectedComponent_eq hwq] at hd
    obtain ⟨hc, hd'⟩ := image_connectedComponent (hj i) (hp i) hd
    have hqw : q ∈ connectedComponent w := connectedComponent_eq hwq ▸ mem_connectedComponent
    obtain ⟨p, ⟨hp', hpw⟩, -⟩ := h₂ _ (hK i ⟨w, hw, rfl⟩) hd'
    rcases hA hp' with hp₀ | hp₀
    · obtain ⟨i', p, hpi, rfl⟩ := mem_iUnion.1 hp₀
      obtain ⟨p', hp'w, he⟩ := hc.ge hpw
      obtain rfl : i = i' := by
        by_contra hi
        refine (hdisj hi).ne_of_mem ⟨p', ?_, rfl⟩ ⟨p, rfl⟩ he
        rw [← ModelWithCorners.compl_boundary]
        exact disjoint_left.1 hd hp'w
      obtain rfl := hinj i he
      rwa [((P i).existsUnique_point w hw hd).unique ⟨hqi, hqw⟩ ⟨hpi, hp'w⟩]
    · exact (disjoint_left.1 hp₀.2 (connectedComponent_eq hpw ▸ hc.le ⟨q, hqw, rfl⟩) hq).elim
  refine ⟨points \ U, fun q hq => ((hA hq.1).resolve_left hq.2).1, ?_⟩
  rw [union_sdiff_cancel hU]
  exact ⟨h₁, h₂⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {L M N : ColouredSurface S φ}
  {P : ColouredCobordism L M} {R : ColouredCobordism M N}

/-- Every component of a glued graph contains points of one of both graphs. -/
theorem GluedStrata.exists_mem_component (D : GluedStrata P R) {w : D.bare.W}
    (hw : w ∈ D.graph.support) :
    (∃ v ∈ P.graph.support, D.gluing.j₀ v ∈ connectedComponent w) ∨
      ∃ v ∈ R.graph.support, D.gluing.j₁ v ∈ connectedComponent w := by
  rw [D.support_eq] at hw
  rcases hw with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | hw
  · exact .inl ⟨v, hv, mem_connectedComponent⟩
  · exact .inr ⟨v, hv, mem_connectedComponent⟩
  obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 hw
  exact .inl ⟨_, (P.target.mem_marks a).2 a.2, (RibbonGraph.convex_box.isPreconnected.image _
    (D.graph.continuousOn_thick (.inr (D.inserted a)))).subset_connectedComponent
      ⟨q, RibbonGraph.square_subset hq, rfl⟩
        ⟨(1 / 2, 1 / 2, 0), by norm_num [box], (D.isInserted a).coupon_mid⟩⟩

namespace GluedGraph

variable (D : GluedGraph P R)

/-- The base points of the first part are off the glued graph. -/
theorem notMem₀ {p : P.space.W} (hp : p ∈ boundaryPoints P.space ∪ P.points) :
    D.gluing.j₀ p ∉ D.graph.support := by
  rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp
  · exact D.graph.boundaryPoint_notMem (.inl ⟨_, D.gluing.base₀.image_basepoints.subset
      ⟨m, hm, rfl⟩, (D.gluing.incl₀_comp m).symm⟩)
  · obtain ⟨m, hm', rfl⟩ := P.target.image_basepoints.superset hm
    exact D.notMem_basepoints m hm'
  · exact D.notMem_points₀ p hp

/-- The base points of the second part are off the glued graph. -/
theorem notMem₁ {p : R.space.W} (hp : p ∈ boundaryPoints R.space ∪ R.points) :
    D.gluing.j₁ p ∉ D.graph.support := by
  rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp
  · obtain ⟨m, hm', rfl⟩ := R.source.image_basepoints.superset hm
    exact fun h => D.notMem_basepoints m hm' (mem_of_eq_of_mem (glue_target D.gluing m) h)
  · exact D.graph.boundaryPoint_notMem (.inr ⟨_, D.gluing.base₁.image_basepoints.subset
      ⟨m, hm, rfl⟩, (D.gluing.incl₁_comp m).symm⟩)
  · exact D.notMem_points₁ p hp

/-- **The base points of a glued graph** are those of both parts and some of the surface between
them. -/
theorem exists_points : ∃ p ⊆ (D.gluing.j₀ ∘ P.target.toFun) '' M.basepoints,
    (∀ q ∈ D.gluing.j₀ '' P.points ∪ D.gluing.j₁ '' R.points ∪ p, q ∉ D.graph.support ∧
      Disjoint (connectedComponent q) ((𝓡∂ (2 + 1)).boundary D.bare.W) ∧
        (connectedComponent q ∩ D.graph.support).Nonempty) ∧
      ∀ w ∈ D.graph.support, Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary D.bare.W) →
        ∃! q, q ∈ D.gluing.j₀ '' P.points ∪ D.gluing.j₁ '' R.points ∪ p ∧
          q ∈ connectedComponent w := by
  obtain ⟨g₀, h₀⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨g₁, h₁⟩ := Quotient.exists_rep R.mapClass
  let P' : Bool → ColouredMappedGraph S φ := fun b =>
    cond b (P.withMap ⟨g₀, h₀⟩) (R.withMap ⟨g₁, h₁⟩)
  let j : ∀ b, (P' b).space.W → D.bare.W := fun b => match b with
    | true => D.gluing.j₀
    | false => D.gluing.j₁
  have hg := ColouredXGraph.disjoint_interior_of_gluing D.gluing
  obtain ⟨p, hp, h₁, h₂⟩ := exists_gluedPoints (fun b => (P' b).toMappedGraph)
    (W := D.bare.toCobordism) (j := j) (K := D.graph.support)
    (fun b => by cases b; exacts [D.gluing.contMDiff₁, D.gluing.contMDiff₀])
    (fun b => by cases b; exacts [D.gluing.isPreserving₁, D.gluing.isPreserving₀])
    (fun b => by
      cases b
      exacts [D.gluing.isClosedEmbedding₁.injective, D.gluing.isClosedEmbedding₀.injective])
    (by
      rintro (_ | _) (_ | _) hb
      exacts [(hb rfl).elim, hg.2, hg.1, (hb rfl).elim])
    (fun b => by cases b; exacts [D.image_support_subset₁, D.image_support_subset₀])
    (fun w hw => (D.exists_mem_component hw).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    (fun b => by cases b; exacts [fun _ => D.notMem₁, fun _ => D.notMem₀])
  have hU : ⋃ b, j b '' (P' b).points = D.gluing.j₀ '' P.points ∪ D.gluing.j₁ '' R.points :=
    iSup_bool_eq
  rw [hU] at h₁ h₂
  refine ⟨p, fun q hq => ?_, h₁, h₂⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := ColouredXGraph.mem_of_notMem_boundary D.gluing
    ((hp.trans iSup_bool_eq.le) hq) fun hb =>
      disjoint_left.1 (h₁ q (.inr hq)).2.1 mem_connectedComponent hb
  obtain ⟨m, hm', rfl⟩ := P.target.image_basepoints.symm.subset hm
  exact ⟨m, hm', rfl⟩

end GluedGraph

end Supplements.GraphHQFT

end
