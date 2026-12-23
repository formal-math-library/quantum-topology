/-
Connected neighbourhoods with compact closure.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular

/-!
# Connected neighbourhoods with compact closure

## Main result

* `Manifold.exists_isCompact_isPreconnected_superset_of_isOpen`: a compact subset of a connected
  open set lies in a connected open one with compact closure inside it.
-/

open Set Filter Topology

namespace Manifold

/-- In a locally connected, locally compact Hausdorff space a compact subset of a connected open
set lies in an open connected set with compact closure inside it. -/
theorem exists_isCompact_isPreconnected_superset_of_isOpen {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X] {U K : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ W, IsOpen W ∧ IsPreconnected W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  let P : Set X := {x | ∃ W, IsOpen W ∧ IsPreconnected W ∧ x₀ ∈ W ∧ x ∈ W ∧
    IsCompact (closure W) ∧ closure W ⊆ U}
  have hloc : ∀ x ∈ U, ∃ V, IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U := fun x hx => by
    obtain ⟨O, hO, hxO, hclO, hOc⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton hU (singleton_subset_iff.2 hx)
    have hsub : closure (connectedComponentIn O x) ⊆ closure O :=
      closure_mono (connectedComponentIn_subset O x)
    exact ⟨_, hO.connectedComponentIn, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn (singleton_subset_iff.1 hxO),
      hOc.of_isClosed_subset isClosed_closure hsub, hsub.trans hclO⟩
  -- adding a small set at a common point
  have hadd : ∀ W V : Set X, IsOpen W → IsPreconnected W → IsCompact (closure W) →
      closure W ⊆ U → IsOpen V → IsPreconnected V → IsCompact (closure V) → closure V ⊆ U →
      ∀ y, y ∈ W → y ∈ V → IsOpen (W ∪ V) ∧ IsPreconnected (W ∪ V) ∧
        IsCompact (closure (W ∪ V)) ∧ closure (W ∪ V) ⊆ U :=
    fun W V hW hWc hWk hWU hV hVc hVk hVU y hyW hyV => by
      refine ⟨hW.union hV, hWc.union y hyW hyV hVc, ?_, ?_⟩ <;> rw [closure_union]
      exacts [hWk.union hVk, union_subset hWU hVU]
  have hP : U ⊆ P := by
    have hPsub : P ⊆ U := fun x ⟨W, _, _, _, hx, _, hWU⟩ => hWU (subset_closure hx)
    refine hUc.subset_of_closure_inter_subset ?_ ⟨x₀, hx₀, ?_⟩ ?_
    · exact isOpen_iff_mem_nhds.2 fun x ⟨W, hW, hWc, h0, hx, hk⟩ =>
        mem_of_superset (hW.mem_nhds hx) fun y hy => ⟨W, hW, hWc, h0, hy, hk⟩
    · obtain ⟨V, hV, hVc, h0, hVk, hVU⟩ := hloc x₀ hx₀
      exact ⟨V, hV, hVc, h0, h0, hVk, hVU⟩
    · rintro x ⟨hx, hxU⟩
      obtain ⟨V, hV, hVc, hxV, hVk, hVU⟩ := hloc x hxU
      obtain ⟨y, hyV, W, hW, hWc, h0, hyW, hWk, hWU⟩ := mem_closure_iff.1 hx V hV hxV
      obtain ⟨h1, h2, h3, h4⟩ := hadd W V hW hWc hWk hWU hV hVc hVk hVU y hyW hyV
      exact ⟨W ∪ V, h1, h2, Or.inl h0, Or.inr hxV, h3, h4⟩
  choose! W hWo hWc hW0 hxW hWk hWU using fun x (hx : x ∈ insert x₀ K) =>
    hP (insert_subset hx₀ hKU hx)
  obtain ⟨t, htK, hKt⟩ := (hK.insert x₀).elim_nhds_subcover W
    fun x hx => (hWo x hx).mem_nhds (hxW x hx)
  refine ⟨⋃ x ∈ t, W x, isOpen_biUnion fun x hx => hWo x (htK x hx), ?_,
    (subset_insert _ _).trans hKt, ?_, ?_⟩
  · rw [show (⋃ x ∈ t, W x) = ⋃₀ (W '' (t : Set X)) by simp]
    refine isPreconnected_sUnion x₀ _ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hW0 x (htK x hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact hWc x (htK x hx)
  all_goals rw [Finset.closure_biUnion]
  · exact t.isCompact_biUnion fun x hx => hWk x (htK x hx)
  · exact iUnion₂_subset fun x hx => hWU x (htK x hx)

end Manifold
