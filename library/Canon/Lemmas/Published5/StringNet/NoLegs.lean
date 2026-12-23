import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Lemmas.Published5.StringNet.Class

/-!
# Graphs without legs

A graph without legs on a surface with boundary is a coloured graph in the interior of the surface.
So its string-net space is that of the interior.

## Main definitions and results

* `Published5.StringNet.noLegsEquiv`: graphs without legs as coloured graphs.
* `Published5.StringNet.spaceNoLegsEquiv`: the isomorphism of string-net spaces.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U} (hV : V.1 = [])

/-- The graph without strands. -/
def noStrands (σ : SurfaceOrientation S) : ColouredGraph C σ (∅ : Set S) where
  toGraphData := strands []
  vertex_injective v := v.elim0
  vertex_mem v := v.elim0
  isPLPath e := e.elim0
  edge_zero e := e.elim0
  edge_one e := e.elim0
  edge_injOn e := e.elim0
  edge_mem e := e.elim0
  edge_disjoint e := e.elim0
  nodup_halfEdges v := v.elim0
  mem_halfEdges v := v.elim0
  star v := v.elim0

include hV in
/-- A graph without legs lies in the interior of the surface. -/
theorem GraphWithLegs.support_subset (G : GraphWithLegs σ U V) : G.support ⊆ U := by
  have := σ.t2Space
  obtain ⟨K, hK, hc, ha⟩ := G.agree
  rw [hV] at ha
  intro x hx
  by_contra hxU
  exact support_subset_part (noStrands σ) (support_sdiff_subset hc.isClosed
    ha.1 ⟨hx, fun h => hxU (hK h)⟩)

/-- A coloured graph in the interior of the surface has no legs. -/
def ofColouredGraph (G : ColouredGraph C σ U) : GraphWithLegs σ U V where
  toColouredGraph := G.ofSubset (subset_univ _)
  agree := ⟨G.support, support_subset_part G, isCompact_support G, hV ▸
    agreeOutside_of_support_subset subset_rfl
      ((support_subset_part (noStrands σ)).trans (empty_subset _))⟩

/-- The graphs without legs as coloured graphs in the interior of the surface. -/
noncomputable def noLegsEquiv : GraphWithLegs σ U V ≃ ColouredGraph C σ U where
  toFun G := (exists_graph_inter G.toColouredGraph V.2.1 (G.support_subset hV)).choose.ofSubset
    inter_subset_right
  invFun := ofColouredGraph hV
  left_inv G := GraphWithLegs.ext_toGraphData
    (exists_graph_inter G.toColouredGraph V.2.1 (G.support_subset hV)).choose_spec
  right_inv G := colouredGraph_ext
    (exists_graph_inter _ V.2.1 ((ofColouredGraph hV G).support_subset hV)).choose_spec

/-- The data of the graph stay the same. -/
theorem toGraphData_noLegsEquiv (G : GraphWithLegs σ U V) :
    (noLegsEquiv hV G).toGraphData = G.toGraphData :=
  (exists_graph_inter G.toColouredGraph V.2.1 (G.support_subset hV)).choose_spec

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]

/-- Null combinations of graphs without legs are those of the coloured graphs. -/
theorem isNullGraph_noLegsEquiv (c : GraphWithLegs σ U V →₀ k) :
    IsNullGraph k C σ U (c.mapDomain (noLegsEquiv hV)) ↔ IsNullWithLegs k σ U V c := by
  constructor
  · rintro ⟨n, a, G, L, h, y, hd, hv, ha, hy, hc⟩
    refine ⟨n, a, fun i => ofColouredGraph hV (G i), L, h, y, hd, hv, ha, hy, ?_⟩
    apply Finsupp.mapDomain_injective (noLegsEquiv hV).injective
    rw [hc, Finsupp.mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.mapDomain_single]
      exact congrArg (Finsupp.single · (a i)) ((noLegsEquiv hV).apply_symm_apply (G i)).symm
  · rintro ⟨n, a, G, L, h, y, hd, hv, ha, hy, rfl⟩
    refine ⟨n, a, fun i => noLegsEquiv hV (G i), L, h, y, hd,
      fun i => toGraphData_noLegsEquiv hV (G i) ▸ hv i, fun i j =>
        toGraphData_noLegsEquiv hV (G i) ▸ toGraphData_noLegsEquiv hV (G j) ▸ ha i j, hy, ?_⟩
    rw [Finsupp.mapDomain_finsetSum]
    simp

/-- The null subspace without legs is that of the coloured graphs. -/
theorem map_nullWithLegs : (nullWithLegs k σ U V).map
    (Finsupp.domLCongr (R := k) (M := k) (noLegsEquiv hV)).toLinearMap = nullSubspace k C σ U := by
  have he : ∀ c : GraphWithLegs σ U V →₀ k,
      Finsupp.domLCongr (R := k) (noLegsEquiv hV) c = c.mapDomain (noLegsEquiv hV) :=
    Finsupp.equivMapDomain_eq_mapDomain _
  refine (Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ⟨?_, fun hx => ?_⟩))
  · rintro ⟨c, hc, rfl⟩
    exact (he c).symm ▸ (isNullGraph_noLegsEquiv hV k c).2 hc
  · refine ⟨(Finsupp.domLCongr (R := k) (noLegsEquiv hV)).symm x, ?_,
      LinearEquiv.apply_symm_apply _ _⟩
    refine (isNullGraph_noLegsEquiv hV k _).1 ?_
    rw [← he, LinearEquiv.apply_symm_apply]
    exact hx

/-- **The string-net space without legs** is that of the interior of the surface. -/
noncomputable def spaceNoLegsEquiv : SpaceWithLegs k σ U V ≃ₗ[k] NetSpace k C σ U :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr (noLegsEquiv hV)) (map_nullWithLegs hV k)

/-- The class of a coloured graph in the interior. -/
theorem spaceNoLegsEquiv_mk (G : ColouredGraph C σ U) :
    spaceNoLegsEquiv hV k (SpaceWithLegs.mk k (ofColouredGraph hV G)) =
      netClass k σ (Finsupp.single G 1) :=
  (congrArg (netClass k σ) (Finsupp.domLCongr_single _ _ _)).trans
    (congrArg (fun G => netClass k σ (Finsupp.single G 1)) ((noLegsEquiv hV).apply_symm_apply G))

end Published5.StringNet
