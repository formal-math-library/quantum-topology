/-
The Feynman state as the vacuum series times the graphs without closed clusters.
-/
import Canon.Lemmas.Supplements.BVBFV.SplitWeight
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ModelLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedClusters

/-!
# The vacuum series splits off

Every graph is, in exactly one way, a graph on no variables side by side with a graph without
closed clusters.  Integrals over configurations multiply, so when all of them converge the Feynman
state is its value on no variables times the sum over the graphs without closed clusters.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.maximalClosedCluster`: the largest closed cluster without
  given points.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.graphWeight_closedSplit`: the weights multiply.
* `QuantisationTheory.BVBFV.ClusterLimit.sum_graphWeight_maximalClosedCluster`: the graphs with a
  given largest closed cluster.
* `QuantisationTheory.BVBFV.ClusterLimit.feynmanState_eq_mul_openGraphs`: **the factorisation.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}

section Maximal

variable {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {T : Finset (Fin K)}

open Classical in
/-- The union of the closed clusters of a graph without points of `T`. -/
def maximalClosedCluster (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (T : Finset (Fin K)) : Finset (Fin K) :=
  Finset.univ.filter fun v => ∃ β, v ∈ β ∧ IsClosedCluster Γ β ∧ Disjoint β T

/-- A closed cluster without points of `T` is in the union. -/
theorem subset_maximalClosedCluster {β : Finset (Fin K)} (hβ : IsClosedCluster Γ β)
    (hT : Disjoint β T) : β ⊆ maximalClosedCluster Γ T := by
  classical
  exact fun _ hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, β, hv, hβ, hT⟩

/-- The union has no points of `T`. -/
theorem disjoint_maximalClosedCluster
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (T : Finset (Fin K)) :
    Disjoint (maximalClosedCluster Γ T) T := by
  classical
  refine Finset.disjoint_left.2 fun v hv => ?_
  obtain ⟨β, hvβ, -, hT⟩ := (Finset.mem_filter.1 hv).2
  exact Finset.disjoint_left.1 hT hvβ

/-- The union of the closed clusters without points of `T` is closed. -/
theorem isClosedCluster_maximalClosedCluster
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (T : Finset (Fin K)) :
    IsClosedCluster Γ (maximalClosedCluster Γ T) := by
  classical
  intro g hg
  rcases hv : g.vertex with v | b
  · rw [hv] at hg
    obtain ⟨β, hvβ, hβ, hT⟩ := (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hg)).2
    obtain ⟨g', hg', hmem⟩ := hβ g (by rw [hv]; exact Finset.inl_mem_disjSum.2 hvβ)
    refine ⟨g', hg', ?_⟩
    exact Finset.disjSum_mono (subset_maximalClosedCluster hβ hT) (Finset.Subset.refl _) hmem
  · rw [hv] at hg
    exact absurd (Finset.inr_mem_disjSum.1 hg) (Finset.notMem_empty _)

end Maximal

section Split

variable {a o : ℕ} (e : Fin a ⊕ Fin o ≃ Fin K) (s : Finset (Fin K))
  (hin : ∀ v, e (Sum.inl v) ∈ s) (hout : ∀ v, e (Sum.inr v) ∉ s)

include hin in
/-- An insertion of the inner part is at a vertex of it. -/
theorem vertex_innerInsertion_mem (g : (closedSplit l).InnerEdge e τ) :
    ((closedSplit l).innerInsertion e g).vertex ∈ s.disjSum ∅ := by
  rcases g with g | g
  · exact Finset.inl_mem_disjSum.2 (hin g.1)
  · exact g.1.elim0

include hout in
/-- An insertion of the outer part is not. -/
theorem vertex_outerInsertion_notMem (g : (closedSplit l).OuterEdge e τ) :
    ((closedSplit l).outerInsertion e g).vertex ∉ s.disjSum ∅ := by
  rcases g with g | g
  · exact fun h => hout g.1 (Finset.inl_mem_disjSum.1 h)
  · exact fun h => absurd (Finset.inr_mem_disjSum.1 h) (Finset.notMem_empty _)

variable {Q₁ : (closedSplit l).OuterEdge e τ → (closedSplit l).OuterEdge e τ ⊕ Fin l.length}
  {Q₂ : (closedSplit l).InnerEdge e τ →
    (closedSplit l).InnerEdge e τ ⊕ Fin ([] : List (G.variables ι).Point).length}

variable {T : Finset (Fin K)}

include hin hout in
/-- The largest closed cluster without points of `T` of two graphs side by side, the inner one on
no variables and the outer one without such clusters. -/
theorem maximalClosedCluster_splitGraph (hsT : Disjoint s T)
    (hopen : ∀ β : Finset (Fin o), β.Nonempty → (∀ i ∈ β, e (Sum.inr i) ∉ T) →
      ¬ IsClosedCluster Q₁ β) :
    maximalClosedCluster (splitGraph (closedSplit l) e Q₁ Q₂) T = s := by
  classical
  set Γ := splitGraph (closedSplit l) e Q₁ Q₂
  have hs : IsClosedCluster Γ s := by
    intro g hg
    obtain ⟨g | g, rfl⟩ := ((closedSplit l).insertionEquiv e).surjective g
    · rcases hQ : Q₂ g with u | u
      · refine ⟨(closedSplit l).innerInsertion e u, ?_, vertex_innerInsertion_mem e s hin u⟩
        exact (isSubgraph_inner (closedSplit l) e Q₁ Q₂ g).trans (by rw [hQ]; rfl)
      · exact u.elim0
    · exact absurd hg (vertex_outerInsertion_notMem e s hout g)
  refine Finset.Subset.antisymm (fun v hv => ?_) (subset_maximalClosedCluster hs hsT)
  by_contra hvs
  obtain ⟨j, rfl⟩ : ∃ j, e (Sum.inr j) = v := by
    obtain ⟨j | j, rfl⟩ := e.surjective v
    exacts [absurd (hin j) hvs, ⟨j, rfl⟩]
  obtain ⟨β, hjβ, hβ, hT⟩ := (Finset.mem_filter.1 hv).2
  let γ : Finset (Fin o) := Finset.univ.filter fun i => e (Sum.inr i) ∈ β
  refine hopen γ ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjβ⟩⟩
    (fun i hi => Finset.disjoint_left.1 hT (Finset.mem_filter.1 hi).2) fun g hg => ?_
  have hv' : ((closedSplit l).outerInsertion e g).vertex ∈ β.disjSum ∅ := by
    rcases g with g | g
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hg)).2
    · exact absurd (Finset.inr_mem_disjSum.1 hg) (Finset.notMem_empty _)
  obtain ⟨u, hu, hmem⟩ := hβ _ hv'
  have hsub : Γ ((closedSplit l).outerInsertion e g) = _ :=
    isSubgraph_outer (closedSplit l) e Q₁ Q₂ g
  rcases hQ : Q₁ g with g' | i <;> rw [hQ] at hsub <;> rw [hsub] at hu
  · obtain rfl : (closedSplit l).outerInsertion e g' = u := Sum.inl_injective hu
    refine ⟨g', rfl, ?_⟩
    rcases g' with g' | g'
    · exact Finset.inl_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.inl_mem_disjSum.1 hmem⟩)
    · exact absurd (Finset.inr_mem_disjSum.1 hmem) (Finset.notMem_empty _)
  · cases hu

include hin hout in
/-- A graph with a closed cluster is two graphs side by side, the outer one without closed
clusters off `T` if the cluster is the largest without points of `T`. -/
theorem exists_eq_splitGraph_maximalClosedCluster
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hs : maximalClosedCluster Γ T = s) :
    ∃ Q₁ Q₂, Γ = splitGraph (closedSplit l) e Q₁ Q₂ ∧
      ∀ β : Finset (Fin o), β.Nonempty → (∀ i ∈ β, e (Sum.inr i) ∉ T) →
        ¬ IsClosedCluster Q₁ β := by
  classical
  have hcl : IsClosedCluster Γ s := hs ▸ isClosedCluster_maximalClosedCluster Γ T
  obtain ⟨Q₁, Q₂, rfl⟩ := exists_eq_splitGraph (closedSplit l) e hΓ (fun g g' h => by
      obtain ⟨u, hu, hmem⟩ := hcl _ (vertex_innerInsertion_mem e s hin g)
      rw [h, Sum.inl.injEq] at hu
      exact vertex_outerInsertion_notMem e s hout g' (hu ▸ hmem))
    (fun g i h => by
      obtain ⟨u, hu, -⟩ := hcl _ (vertex_innerInsertion_mem e s hin g)
      rw [h] at hu
      cases hu)
    fun g i => i.elim0
  refine ⟨Q₁, Q₂, rfl, fun γ hγ hT hclosed => ?_⟩
  obtain ⟨j, hj⟩ := hγ
  refine hout j ?_
  rw [← hs]
  refine subset_maximalClosedCluster (β := γ.map ⟨fun i => e (Sum.inr i),
    e.injective.comp Sum.inr_injective⟩) (fun g hg => ?_) (Finset.disjoint_left.2 fun v hv => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
      exact hT i hi) (Finset.mem_map_of_mem _ hj)
  obtain ⟨g | g, rfl⟩ := ((closedSplit l).insertionEquiv e).surjective g
  · exfalso
    rcases g with g | g
    · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (Finset.inl_mem_disjSum.1 hg)
      exact Sum.inr_ne_inl (e.injective hi)
    · exact g.1.elim0
  · have hγg : g.vertex ∈ γ.disjSum ∅ := by
      rcases g with g | g
      · obtain ⟨i, hi, hig⟩ := Finset.mem_map.1 (Finset.inl_mem_disjSum.1 hg)
        obtain rfl : i = g.1 := Sum.inr_injective (e.injective hig)
        exact Finset.inl_mem_disjSum.2 hi
      · exact absurd (Finset.inr_mem_disjSum.1 hg) (Finset.notMem_empty _)
    obtain ⟨g', hg', hmem⟩ := hclosed g hγg
    refine ⟨(closedSplit l).outerInsertion e g',
      (isSubgraph_outer (closedSplit l) e Q₁ Q₂ g).trans (by rw [hg']; rfl), ?_⟩
    rcases g' with g' | g'
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.1 hmem))
    · exact absurd (Finset.inr_mem_disjSum.1 hmem) (Finset.notMem_empty _)

/-- **A closed cluster integrates separately**: the weights of two graphs side by side multiply. -/
theorem graphWeight_closedSplit (hdeg : ∀ r, G.deg r ≤ n + 1) (h₁ : IsGraph V G _ l Q₁)
    (h₂ : IsGraph V G _ ([] : List (G.variables ι).Point) Q₂)
    (hi₁ : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V G _ l Q₁))
    (hi₂ : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V G _ ([] : List (G.variables ι).Point) Q₂)) :
    graphWeight V G P.orientation P.boundaryOrientation τ l (splitGraph (closedSplit l) e Q₁ Q₂) =
      graphWeight V G P.orientation P.boundaryOrientation _ [] Q₂ *
        graphWeight V G P.orientation P.boundaryOrientation _ l Q₁ := by
  rw [Supplements.graphWeight_splitGraph (closedSplit l) e hdeg
    (.inr (inferInstanceAs (IsEmpty (Fin 0)))) h₁ h₂ hi₁ hi₂,
    Supplements.splittingSign_eq_one (closedSplit l) fun _ j => j.elim0]
  simp

end Split

section Series

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N}

open Classical in
/-- **The graphs with a given largest closed cluster** without points of `T`: their sum is the sum
over the graphs on no variables times the sum over the graphs without such clusters. -/
theorem sum_graphWeight_maximalClosedCluster (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    {l : List (G.variables ι).Point}
    (hint : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Γ, IsGraph V G τ l Γ →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G τ l Γ))
    (hint₀ : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Γ, IsGraph V G τ [] Γ →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G τ [] Γ))
    {K : ℕ} {s T : Finset (Fin K)} (hsT : Disjoint s T)
    {C : (τ : Fin sᶜ.card → V.Monomial) →
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop}
    (hC : ∀ τ Q, C τ Q ↔ ∀ β : Finset (Fin sᶜ.card), β.Nonempty →
      (∀ i ∈ β, patternEquiv s (Sum.inr i) ∉ T) → ¬ IsClosedCluster Q β) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ (Finset.univ.filter (IsGraph V G τ l)).filter
        (fun Γ => maximalClosedCluster Γ T = s),
        graphWeight V G P.orientation P.boundaryOrientation τ l Γ =
      (∑ τ : Fin s.card → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
          graphWeight V G P.orientation P.boundaryOrientation τ [] Γ) *
        ∑ τ : Fin sᶜ.card → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          if C τ Γ then graphWeight V G P.orientation P.boundaryOrientation τ l Γ else 0 := by
  set e := patternEquiv s
  have hin : ∀ v, e (Sum.inl v) ∈ s := fun v => by
    simp only [e, patternEquiv, finSumEquivOfFinset_inl]
    exact Finset.orderEmbOfFin_mem _ _ v
  have hout : ∀ v, e (Sum.inr v) ∉ s := fun v => by
    simp only [e, patternEquiv, finSumEquivOfFinset_inr]
    exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ v)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl V.Monomial)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun τ => ?_
  simp only [← Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => splitGraph (closedSplit l) e p.2 p.1)
    (fun p hp => ?_) (fun p _ p' _ h => ?_) (fun Γ hΓ => ?_) fun p hp => ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isGraph_splitGraph (closedSplit l) e p.2 p.1).2 ⟨hp.2.1, hp.1⟩⟩,
      maximalClosedCluster_splitGraph e s hin hout hsT ((hC _ _).1 hp.2.2)⟩
  · obtain ⟨h₁, h₂⟩ := splitGraph_injective (closedSplit l) e h
    exact Prod.ext h₂ h₁
  · obtain ⟨hg, hmax⟩ := Finset.mem_filter.1 hΓ
    have hgr := (Finset.mem_filter.1 hg).2
    obtain ⟨Q₁, Q₂, rfl, hopen⟩ :=
      exists_eq_splitGraph_maximalClosedCluster e s hin hout hgr hmax
    obtain ⟨h₁, h₂⟩ := (isGraph_splitGraph (closedSplit l) e Q₁ Q₂).1 hgr
    exact ⟨(Q₂, Q₁), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩,
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩, (hC _ _).2 hopen⟩⟩, rfl⟩
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (graphWeight_closedSplit e hdeg hp.2.1 hp.1
      (hint _ _ _ hp.2.1) (hint₀ _ _ _ hp.1)).symm

open Classical in
/-- **The Feynman state is its value on no variables times the graphs without closed clusters.** -/
theorem feynmanState_eq_mul_openGraphs (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (hint : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    (l : List (G.variables ι).Point) :
    feynmanState V G P.orientation P.boundaryOrientation l =
      feynmanState V G P.orientation P.boundaryOrientation [] *
        graphClassState V G (IsOpenGraph (G := G)) l := by
  ext1 K
  set A : ℕ → LaurentPolynomial ℂ := fun m => ∑ τ : Fin m → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
      graphWeight V G P.orientation P.boundaryOrientation τ [] Γ
  set B : ℕ → LaurentPolynomial ℂ := fun m => ∑ τ : Fin m → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      if IsOpenGraph (G := G) m τ l Γ then
        graphWeight V G P.orientation P.boundaryOrientation τ l Γ else 0
  have hset : ∀ s : Finset (Fin K), ∑ τ : Fin K → V.Monomial,
      ∑ Γ ∈ (Finset.univ.filter (IsGraph V G τ l)).filter (fun Γ => maximalClosedCluster Γ ∅ = s),
        graphWeight V G P.orientation P.boundaryOrientation τ l Γ = A s.card * B sᶜ.card := fun s =>
    sum_graphWeight_maximalClosedCluster (C := fun τ => IsOpenGraph (G := G) sᶜ.card τ l) hdeg
      (fun k τ => hint k τ l) (fun k τ => hint k τ []) (Finset.disjoint_empty_right s) fun τ Q => by
        simp [IsOpenGraph]
  have hall : PowerSeries.coeff K (feynmanState V G P.orientation P.boundaryOrientation l) =
      (K.factorial : ℂ)⁻¹ • ∑ m ∈ Finset.range (K + 1), K.choose m • (A m * B (K - m)) := by
    simp only [feynmanState, PowerSeries.coeff_mk]
    refine congrArg _ ?_
    rw [Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise
      (Finset.univ.filter (IsGraph V G τ l)) (fun Γ => maximalClosedCluster Γ ∅) _).symm,
      Finset.sum_comm, Finset.sum_congr rfl fun s _ => hset s]
    have hpow := Finset.sum_powerset_apply_card (fun m => A m * B (K - m))
      (x := (Finset.univ : Finset (Fin K)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at hpow
    exact (Finset.sum_congr rfl fun s _ => by rw [Finset.card_compl, Fintype.card_fin]).trans hpow
  rw [hall, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [feynmanState, graphClassState, PowerSeries.coeff_mk]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_mul_smul_comm]
  refine congrArg₂ (· • ·) ?_ rfl
  rw [Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
  have h1 : (K.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.factorial_ne_zero
  field_simp

end Series

end QuantisationTheory.BVBFV.ClusterLimit

end
