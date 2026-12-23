/-
Collapsing neighbourhoods of compact parts of open subsets of closed submanifolds.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.BareCurves.Collapse

/-!
# Surfaces with boundary in an open part of a closed submanifold

## Main result

* `SkeinsOnBranes.exists_homologousRel_open`: surfaces with boundary in an open part of a closed
  submanifold that are homologous up to a small neighbourhood of it are homologous relative to it.
-/

open AlgebraicTopology Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- A compact set of a manifold lies in an open set that is second countable. -/
theorem exists_secondCountable_opens {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {K : Set X}
    (hK : IsCompact K) : ∃ U : Opens X, K ⊆ U ∧ SecondCountableTopology U := by
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover (fun x => (chartAt E x).source)
    fun x _ => (chartAt E x).open_source.mem_nhds (mem_chart_source _ x)
  let V : Opens X := ⟨⋃ x ∈ t, (chartAt E x).source,
    isOpen_biUnion fun x _ => (chartAt E x).open_source⟩
  have : SecondCountableTopology E := secondCountable_of_proper
  refine ⟨V, hKt, ChartedSpace.secondCountable_of_countable_cover (H := E)
    (s := {v : V | (v : X) ∈ t}) (eq_univ_of_forall fun v => ?_)
    (t.countable_toSet.preimage Subtype.val_injective)⟩
  obtain ⟨x, hx, hv⟩ := mem_iUnion₂.1 v.2
  exact mem_iUnion₂.2 ⟨⟨x, mem_iUnion₂.2 ⟨x, hx, mem_chart_source _ x⟩⟩, hx,
    by rwa [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]⟩

variable {E F X M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

variable (E F) in
include E F in
/-- **Surfaces with boundary in an open part `L` of a closed submanifold** that are homologous up to
a small neighbourhood of a compact part of `L` and of finitely many points off the rest of the
submanifold are homologous relative to `L`. -/
theorem exists_homologousRel_open {i : M → X} (hi : IsClosedEmbedding i) {L K Q : Set X}
    (hL : L ⊆ range i) (hL' : IsClosed (range i \ L)) (hK : IsCompact K) (hKL : K ⊆ L)
    (hQ : Q.Finite) (hQL : ∀ x ∈ Q, x ∈ range i → x ∈ L) :
    ∃ Y : Set X, IsOpen Y ∧ K ∪ Q ⊆ Y ∧ Y ∩ range i ⊆ L ∧ ∀ z z' : singularChain X 2,
      singularChainBoundary X 2 z ∈ singularChainsIn X L 1 →
      singularChainBoundary X 2 z' ∈ singularChainsIn X L 1 → HomologousRel Y z z' →
        HomologousRel L z z' := by
  obtain ⟨V, hV, hV2⟩ := exists_secondCountable_opens (E := E) (hK.union hQ.isCompact)
  let G : Opens X := V ⊓ ⟨(range i \ L)ᶜ, hL'.isOpen_compl⟩
  have hGL : ∀ x ∈ G, x ∈ range i → x ∈ L := fun x hx hxi => by_contra fun h => hx.2 ⟨hxi, h⟩
  have hKG : K ∪ Q ⊆ G := fun x hx => ⟨hV hx, fun h => h.2 (hx.elim (fun h' => hKL h') fun h' =>
    hQL x h' h.1)⟩
  have : SecondCountableTopology G :=
    (IsEmbedding.inclusion (inf_le_left : G ≤ V)).secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have : T4Space G := inferInstance
  -- the submanifold in `G`
  let N : Opens M := ⟨i ⁻¹' G, G.isOpen.preimage hi.continuous⟩
  let j : N → G := fun m => ⟨i m, m.2⟩
  have hj : IsClosedEmbedding j := hi.restrictPreimage (G : Set X)
  have hjL : ∀ x : G, x ∈ range j ↔ (x : X) ∈ L := fun x =>
    ⟨fun ⟨m, hm⟩ => hGL x x.2 ⟨m, congrArg Subtype.val hm⟩, fun h => by
      obtain ⟨m, hm⟩ := hL h
      exact ⟨⟨m, (hm ▸ x.2 : i m ∈ G)⟩, Subtype.ext hm⟩⟩
  let ι : C(G, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιe : IsEmbedding ι := IsEmbedding.subtypeVal
  have hc : ∀ A : Set X, A ⊆ G → IsCompact A → IsCompact (ι ⁻¹' A) := fun A hA h =>
    hιe.isCompact_iff.2 (by rwa [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hA hx⟩, rfl⟩])
  obtain ⟨Y, hY, hKY, h⟩ := BareCurves.exists_homologousRel_range E F hj
    (hc _ hKG (hK.union hQ.isCompact)) (hQ.preimage Subtype.val_injective.injOn)
    (preimage_mono subset_union_right)
  refine ⟨ι '' Y, G.isOpen.isOpenMap_subtype_val _ hY, fun x hx => ⟨⟨x, hKG hx⟩, hKY ?_, rfl⟩, ?_,
    fun z z' hz hz' hzz => ?_⟩
  · exact hx.imp (fun h' => ⟨(hjL _).2 (hKL h'), Or.inl h'⟩) fun h' => h'
  · rintro _ ⟨⟨x, -, rfl⟩, hx⟩
    exact hGL x x.2 hx
  obtain ⟨w, y, hy, hw⟩ := hzz
  -- the chain in the neighbourhood is one of `G`
  have hy₀ := hy
  obtain ⟨ν, hν⟩ := hy
  have hYG : ∀ x : ↥(ι '' Y), (x : X) ∈ G := fun ⟨_, p, _, h⟩ => h ▸ p.2
  let f : C(↥(ι '' Y), G) := ⟨fun x => ⟨x, hYG x⟩, continuous_subtype_val.subtype_mk hYG⟩
  have hfy : singularChainPush 2 ι (singularChainPush 2 f ν) = y := by
    rw [← singularChainPush_comp, ← hν]
    rfl
  have hy : singularChainPush 2 f ν ∈ singularChainsIn G Y 2 :=
    singularChainPush_mem_singularChainsIn_of_forall 2 f (fun x => by
      obtain ⟨_, p, hp, rfl⟩ := x; exact hp) ν
  have hby : singularChainBoundary X 2 y ∈ singularChainsIn X L 1 := by
    have h1 : singularChainBoundary X 2 (singularChainBoundary X 3 w) = 0 :=
      singularChainBoundary_singularChainBoundary 1 w
    rw [hw, map_sub, map_sub, sub_eq_zero] at h1
    rw [← h1]
    exact Submodule.sub_mem _ hz' hz
  have hby' : singularChainBoundary G 2 (singularChainPush 2 f ν) ∈
      singularChainsIn G (range j) 1 := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := ι) Subtype.val_injective ?_
    have e := singularChainBoundary_singularChainPush 2 ι (singularChainPush 2 f ν)
    rw [hfy] at e
    refine (congrArg (· ∈ singularChainsIn X (ι '' range j) 1) e).mp ?_
    refine singularChainsIn_mono ?_ _ (mem_singularChainsIn_inter hby
      (singularChainBoundary_mem_singularChainsIn (n := 2) hy₀))
    rintro _ ⟨hx, x, -, rfl⟩
    exact ⟨x, (hjL x).2 hx, rfl⟩
  have h0 := (h _ 0 hby' (by rw [map_zero]; exact Submodule.zero_mem _) (.of_mem hy)).push ι
    (T := L) fun x hx => (hjL x).1 hx
  rw [hfy, map_zero] at h0
  have h1 : HomologousRel L (z' - z - y) 0 := ⟨-w, 0, Submodule.zero_mem _, by
    rw [map_neg, hw]; abel⟩
  have h2 := ((h1.add h0).symm.add (.refl L z))
  rw [add_zero, zero_add] at h2
  exact h2.trans (by rw [sub_add_cancel, sub_add_cancel]; exact .refl _ _)

end SkeinsOnBranes
