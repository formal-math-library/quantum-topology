/-
The piecewise-linear and the topological string-net spaces are isomorphic.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.LimitNull
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Null

/-!
# The two string-net spaces of a surface

The string-net space of this library is spanned by graphs with piecewise-linear edges, modulo null
combinations. Another one is spanned by all graphs with continuous edges, modulo null combinations,
whose values are read from sliced pictures, and isotopies. A piecewise-linear graph is a topological
one, and for an open part of a Hausdorff surface this gives an isomorphism of the two spaces.

The inverse sends a topological graph to the class of the piecewise-linear graphs near it. There are
such graphs, they have one class, and it is unchanged by isotopies. A null combination of
topological graphs is moved to one of piecewise-linear graphs.

## Main results

* `Links5.StringNet.toTopSpace`: the map of the spaces.
* `Links5.StringNet.bijective_toTopSpace`: it is an isomorphism.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph NetSpace netClass)
open BordismPresentation.StringNets (IsUnitCentral)
open Canon.StringNet (toSpace relationSubspace)

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {k : Type w} [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

variable (σ U) in
/-- The map from the piecewise-linear to the topological string-net space. -/
def toTopSpace (k : Type w) [Field k] [Linear k C] : NetSpace k C σ U →ₗ[k]
    Canon.StringNet.Space k (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C) :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k topGraph) (nullSubspace_le k σ U)

theorem toTopSpace_netClass (Γ : ColouredGraph C σ U) :
    toTopSpace σ U k (netClass k σ (Finsupp.single Γ 1)) =
      toSpace k (topOrientation σ) U ∅ (topGraph Γ) :=
  (Submodule.mapQ_apply _ _ _ _).trans (by simp [toSpace])

omit [Preadditive C] [PivotalCategoryB C] in
/-- In the empty set every graph is piecewise linear. -/
theorem isPLIn_empty (D : GraphData C S) : IsPLIn σ U ∅ D :=
  ⟨fun _ h => h.elim, fun _ _ _ _ h => ⟨continuous_iff_continuousAt.2 fun x => (h x.2).elim,
    fun _ _ x => (h x.2).elim⟩⟩

/-- All piecewise-linear graphs near a topological graph have one class. -/
theorem exists_limitClass (hC : IsUnitCentral C) (hU : IsOpen U)
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)) :
    ∃ c : NetSpace k C σ U, ∀ D, G.toGraphData = topData D →
      IsLimit ∅ (fun Γ : ColouredGraph C σ U => netClass k σ (Finsupp.single Γ 1)) D c := by
  have := σ.t2Space
  obtain ⟨D, hD⟩ := exists_eq_topData G.toGraphData
  obtain ⟨c, hc⟩ := (isLocal_netClass k).exists_isLimit hC hU hU subset_union_left hD (F := ∅)
  exact ⟨c, fun D' hD' => topData_injective (hD'.symm.trans hD) ▸ hc⟩

/-- **The piecewise-linear and the topological string-net space** of an open part of a surface are
isomorphic: the class of a piecewise-linear graph goes to its class as a topological one. -/
theorem bijective_toTopSpace (hC : IsUnitCentral C) (hU : IsOpen U) :
    Bijective (toTopSpace σ U k : NetSpace k C σ U →
      Canon.StringNet.Space k (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C)) := by
  have := σ.t2Space
  have hloc := isLocal_netClass (C := C) (σ := σ) (U := U) k
  choose f hf using exists_limitClass (k := k) (σ := σ) hC hU
  have hrel : relationSubspace k (topOrientation σ) U ∅ ≤
      LinearMap.ker (Finsupp.linearCombination k f) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨n, x, G, L, h, N, hd, ha, hv, rfl⟩ | ⟨G, G', hG, rfl⟩)
    · choose D hD using fun i => exists_eq_topData (G i).toGraphData
      have := hloc.sum_isLimit_eq_zero hC hU hU subset_union_left isClosed_empty isClosed_empty
        (empty_subset _) isOpen_empty subset_rfl hU subset_rfl subset_rfl (disjoint_empty _) hD
        (fun i => isPLIn_empty _)
        (fun i => ⟨(hd i).1.isEmbedding, fun z hz => ((hd i).1.mapsTo hz).1, (hd i).1.positive⟩)
        (fun i => (hd i).2) (fun i j => (ha i j).1) (fun i j => (ha i j).2.1)
        (fun i j => (ha i j).2.2) hv fun i => hf (G i) _ (hD i)
      simpa [map_sum] using this
    · obtain ⟨D, hD⟩ := exists_eq_topData G.toGraphData
      obtain ⟨D', hD'⟩ := exists_eq_topData G'.toGraphData
      have := (hloc.isLimit_of_isIsotopicRel hC hU hU isClosed_empty subset_union_left isOpen_empty
        subset_rfl hD hD' (isPLIn_empty _) (isIsotopicRel_empty.2 hG) (hf G D hD)).unique hU hD'
          isClosed_empty isOpen_empty subset_rfl (isPLIn_empty _) (hf G' D' hD')
      simp [this]
  let b := (relationSubspace k (topOrientation σ) U ∅).liftQ (Finsupp.linearCombination k f) hrel
  have hb : ∀ G, b (toSpace k (topOrientation σ) U ∅ G) = f G := fun G => by
    simp [b, toSpace]
  have h1 : b ∘ₗ toTopSpace σ U k = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun Γ => LinearMap.ext_ring ?_)
    exact (congrArg b (toTopSpace_netClass Γ)).trans ((hb _).trans (hf _ _ rfl).eq.symm)
  have h2 : toTopSpace σ U k ∘ₗ b = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
    obtain ⟨D, hD⟩ := exists_eq_topData G.toGraphData
    obtain ⟨p, ⟨Γ, Q, hΓ, h1, h2⟩, hp⟩ := ((frequently_nearby hU hD isClosed_empty isOpen_empty
      subset_rfl (isPLIn_empty _)).and_eventually (hf G D hD)).exists
    refine (congrArg (toTopSpace σ U k) ((hb G).trans (hp Γ hΓ).symm)).trans ?_
    exact (toTopSpace_netClass Γ).trans
      ((h1.isIsotopic.toSpace_eq k).trans (h2.isIsotopic.toSpace_eq k)).symm
  exact bijective_iff_has_inverse.2 ⟨b, LinearMap.congr_fun h1, LinearMap.congr_fun h2⟩

end Links5.StringNet
