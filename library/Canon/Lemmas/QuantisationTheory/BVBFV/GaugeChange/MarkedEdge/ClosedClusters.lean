/-
The faces of closed clusters with the mark inside.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedFace
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorClosed

/-!
# Closed clusters with the mark inside

The faces at a stratum of the graphs for which its points are a closed cluster, with the mark on
an edge of the cluster, add to the value of the clusters alone times the weights of the graphs on
the other vertices.

## Main definitions

* `QuantisationTheory.BVBFV.closedClusterSum`: the value of the clusters alone.

## Main results

* `QuantisationTheory.BVBFV.exists_eq_splitGraph_of_isClosedCluster`,
  `QuantisationTheory.BVBFV.isClosedCluster_splitGraph`: closed clusters are graphs side by side.
* `QuantisationTheory.BVBFV.sum_markedFaceValue_splitGraph`: the faces of one graph.
* `QuantisationTheory.BVBFV.sum_closedCluster_markedFaceValue`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold n} {q : ℕ} {ι : Type}

open Classical in
/-- The value of the clusters of `j + 2` vertices alone, with the mark on an edge: the faces at the
collapse of all of them, with the constants of the graphs. -/
def closedClusterSum (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) (lam : P.PairForm q)
    (j : ℕ) : LaurentPolynomial ℂ :=
  ∑ τ : Fin (j + 2) → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
      hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ,
        markedFaceValue lam Γ i (Sum.inr (topStratum j))) (graphExponent Γ)

variable {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {lam : P.PairForm q} {K : ℕ}
  {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point} {S : InteriorStratum K}

/-- An insertion of the cluster is at a point of the stratum. -/
theorem vertex_innerInsertion_mem_interior (g : (closedSplit l).InnerEdge S.points τ) :
    ((closedSplit l).innerInsertion S.points g).vertex ∈ S.1.disjSum ∅ := by
  rcases g with g | g
  · exact Finset.inl_mem_disjSum.2 (S.points_inl_mem g.1)
  · exact g.1.elim0

/-- Another insertion is not. -/
theorem vertex_outerInsertion_notMem_interior (g : (closedSplit l).OuterEdge S.points τ) :
    ((closedSplit l).outerInsertion S.points g).vertex ∉ S.1.disjSum ∅ := by
  rcases g with g | g
  · exact fun h => S.points_inr_notMem g.1 (Finset.inl_mem_disjSum.1 h)
  · exact fun h => absurd (Finset.inr_mem_disjSum.1 h) (Finset.notMem_empty _)

variable {Q₁ : (closedSplit l).OuterEdge S.points τ →
    (closedSplit l).OuterEdge S.points τ ⊕ Fin l.length}
  {Q₂ : (closedSplit l).InnerEdge S.points τ →
    (closedSplit l).InnerEdge S.points τ ⊕ Fin ([] : List (G.variables ι).Point).length}

/-- Two graphs side by side have a closed cluster. -/
theorem isClosedCluster_splitGraph :
    IsClosedCluster (splitGraph (closedSplit l) S.points Q₁ Q₂) S.1 := by
  intro g hg
  obtain ⟨g | g, rfl⟩ := ((closedSplit l).insertionEquiv S.points).surjective g
  · rcases hQ : Q₂ g with u | u
    · refine ⟨(closedSplit l).innerInsertion S.points u, ?_, vertex_innerInsertion_mem_interior u⟩
      exact (isSubgraph_inner (closedSplit l) S.points Q₁ Q₂ g).trans (by rw [hQ]; rfl)
    · exact u.elim0
  · exact absurd hg (vertex_outerInsertion_notMem_interior g)

/-- A graph with a closed cluster is two graphs side by side. -/
theorem exists_eq_splitGraph_of_isClosedCluster
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hS : IsClosedCluster Γ S.1) :
    ∃ Q₁ Q₂, Γ = splitGraph (closedSplit l) S.points Q₁ Q₂ := by
  refine exists_eq_splitGraph (closedSplit l) S.points hΓ (fun g g' h => ?_) (fun g i h => ?_)
    fun g i => i.elim0
  · obtain ⟨u, hu, hmem⟩ := hS _ (vertex_innerInsertion_mem_interior g)
    rw [h, Sum.inl.injEq] at hu
    exact vertex_outerInsertion_notMem_interior g' (hu ▸ hmem)
  · obtain ⟨u, hu, -⟩ := hS _ (vertex_innerInsertion_mem_interior g)
    rw [h] at hu
    cases hu

open Classical in
/-- **The faces of one graph with a closed cluster**: those of the cluster times the integral of
the others. -/
theorem sum_markedFaceValue_splitGraph (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (h₁ : IsGraph V G _ l Q₁) (h₂ : IsGraph V G _ ([] : List (G.variables ι).Point) Q₂) :
    ∑ i ∈ (edgeSlotSet (splitGraph (closedSplit l) S.points Q₁ Q₂)).filter
        (fun i => Sum.inr S ∈ markStrata (splitGraph (closedSplit l) S.points Q₁ Q₂) i),
        markedFaceValue lam (splitGraph (closedSplit l) S.points Q₁ Q₂) i (Sum.inr S) =
      (∑ i ∈ edgeSlotSet Q₂, markedFaceValue lam Q₂ i (Sum.inr (topStratum (S.1.card - 2)))) *
        configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V G _ l Q₁) := by
  set Γ := splitGraph (closedSplit l) S.points Q₁ Q₂
  have hsub := isSubgraph_inner (closedSplit l) S.points Q₁ Q₂
  have hmem : ∀ z, placeMap (closedSplit l).inner (S.points ∘ Sum.inl) (V := V) (τ := τ) z ∈
      graphSlots V G τ l Γ ↔ z ∈ graphSlots V G _ ([] : List (G.variables ι).Point) Q₂ :=
    fun z => hsub.placeMap_mem_graphSlots z
  choose idx hidx using fun k : Fin (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).length =>
    List.mem_iff_get.1 ((hmem _).2 (List.get_mem (graphSlots V G _ [] Q₂) k))
  rw [Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun k _ => idx k) (fun k hk => ?_) (fun k _ k' _ h => ?_)
    (fun i hi => ?_) fun k hk => ?_
  · obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hk).2
    have hi : (graphSlots V G τ l Γ).get (idx k) =
        Sum.inr ((closedSplit l).innerInsertion S.points g) := by
      rw [hidx, hget]
      rfl
    have hΓg : Γ ((closedSplit l).innerInsertion S.points g) =
        Sum.inl ((closedSplit l).innerInsertion S.points g') :=
      (hsub g).trans (by rw [hg]; rfl)
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, _, _, hi, hΓg⟩,
      (mem_markStrata_iff hi hΓg _).2
        ⟨vertex_innerInsertion_mem_interior g, vertex_innerInsertion_mem_interior g'⟩⟩
  · refine List.nodup_iff_injective_get.1 (nodup_graphSlots _) (injective_placeMap
      (closedSplit l).inner (S.points ∘ Sum.inl)
      (S.points.injective.comp Sum.inl_injective) ?_)
    exact ((hidx k).symm.trans (congrArg _ h)).trans (hidx k')
  · obtain ⟨hi, hS⟩ := Finset.mem_filter.1 hi
    obtain ⟨a, a', hget, ha⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨hv, -⟩ := (mem_markStrata_iff hget ha _).1 hS
    obtain ⟨g | g, rfl⟩ := ((closedSplit l).insertionEquiv S.points).surjective a
    · obtain ⟨k, hk⟩ := List.mem_iff_get.1 ((hmem (Sum.inr g)).1 (by
        rw [show placeMap (closedSplit l).inner (S.points ∘ Sum.inl) (V := V) (τ := τ) (Sum.inr g) =
          Sum.inr ((closedSplit l).insertionEquiv S.points (Sum.inl g)) from rfl, ← hget]
        exact List.get_mem _ _))
      rcases hQ : Q₂ g with u | u
      · refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, g, u, hk, hQ⟩,
          List.nodup_iff_injective_get.1 (nodup_graphSlots _) ?_⟩
        rw [hidx, hk, hget]
        rfl
      · exact u.elim0
    · exact absurd hv (vertex_outerInsertion_notMem_interior g)
  · obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hk).2
    exact (markedFaceValue_splitGraph hG hlam hq h₁ h₂ hget hg (by rw [hidx, hget]; rfl)).symm

variable (V lam)

open Classical in
/-- **Closed clusters with the mark inside**: over all graphs whose cluster at a stratum is
closed, the faces are the value of the clusters alone times the weights of the graphs on the other
vertices. -/
theorem sum_closedCluster_markedFaceValue (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) (l : List (G.variables ι).Point)
    (S : InteriorStratum K) :
    ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V G τ l Γ ∧ IsClosedCluster Γ S.1),
          hbarMonomial (graphConstant Γ *
            ∑ i ∈ (edgeSlotSet Γ).filter (fun i => Sum.inr S ∈ markStrata Γ i),
              markedFaceValue lam Γ i (Sum.inr S)) (graphExponent Γ) =
      closedClusterSum V G lam (S.1.card - 2) *
        ∑ τ' : Fin S.1ᶜ.card → V.Monomial, ∑ Γ' ∈ Finset.univ.filter (IsGraph V G τ' l),
          graphWeight V G P.orientation P.boundaryOrientation τ' l Γ' := by
  rw [closedClusterSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv ((Equiv.arrowCongr S.points.symm (Equiv.refl V.Monomial)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun τ => ?_
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => splitGraph (closedSplit l) S.points p.2 p.1)
    (fun p hp => ?_) (fun p _ p' _ h => ?_) (fun Γ hΓ => ?_) fun p hp => ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isGraph_splitGraph (closedSplit l) S.points p.2 p.1).2 ⟨hp.2, hp.1⟩,
      isClosedCluster_splitGraph⟩
  · obtain ⟨h₁, h₂⟩ := splitGraph_injective (closedSplit l) S.points h
    exact Prod.ext h₂ h₁
  · obtain ⟨-, hgr, hcl⟩ := Finset.mem_filter.1 hΓ
    obtain ⟨Q₁, Q₂, rfl⟩ := exists_eq_splitGraph_of_isClosedCluster hgr hcl
    obtain ⟨h₁, h₂⟩ := (isGraph_splitGraph (closedSplit l) S.points Q₁ Q₂).1 hgr
    exact ⟨(Q₂, Q₁), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩⟩, rfl⟩
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hc, he⟩ := graphConstant_splitGraph (closedSplit l) S.points (Q₁ := p.2) (Q₂ := p.1) hp.2
    show hbarMonomial (graphConstant p.1 * ∑ i ∈ edgeSlotSet p.1,
        markedFaceValue lam p.1 i (Sum.inr (topStratum (S.1.card - 2)))) (graphExponent p.1) *
      hbarMonomial (graphConstant p.2 * configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand V G (fun i => τ ((S.points ∘ Sum.inr) i)) l p.2)) (graphExponent p.2) = _
    rw [hbarMonomial_mul, sum_markedFaceValue_splitGraph hG hlam hq hp.2 hp.1, hc, he]
    refine congrArg₂ hbarMonomial ?_ (add_comm _ _)
    ac_rfl

end QuantisationTheory.BVBFV
