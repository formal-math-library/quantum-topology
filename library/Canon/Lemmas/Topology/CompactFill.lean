/-
Compact sets filled in by their relatively compact complementary components.
-/
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Filling in a compact set

In a locally compact, locally connected Hausdorff space without compact components, a compact set
lies in a compact set all of whose complementary components leave every compact set.

## Main results

* `IsCompact.exists_isCompact_not_isCompact_closure_component`: the filling.
-/

open Set Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- **Filling in.**  A compact set of a space without compact components is contained in a compact
set whose complementary components have closures that are not compact. -/
theorem IsCompact.exists_isCompact_not_isCompact_closure_component
    (hX : ∀ x : X, ¬ IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    ∃ K', IsCompact K' ∧ K ⊆ K' ∧
      ∀ x ∉ K', ¬ IsCompact (closure (connectedComponentIn K'ᶜ x)) := by
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  set U : X → Set X := connectedComponentIn Kᶜ
  have hUo : ∀ x, IsOpen (U x) := fun x => hK.isClosed.isOpen_compl.connectedComponentIn
  -- the unbounded components
  set V : Set X := {x | x ∈ Kᶜ ∧ ¬ IsCompact (closure (U x))}
  have hmem : ∀ x ∈ V, U x ⊆ V := fun x hx y hy =>
    ⟨connectedComponentIn_subset _ _ hy, by
      show ¬ IsCompact (closure (U y))
      rw [show U y = U x from (connectedComponentIn_eq hy).symm]; exact hx.2⟩
  have hVo : IsOpen V := isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨U x, hmem x hx, hUo x, mem_connectedComponentIn hx.1⟩
  -- finitely many components meet the frontier of the neighbourhood
  have hfr : frontier L ⊆ Kᶜ := fun x hx hxK => hx.2 (hKL hxK)
  obtain ⟨t, ht⟩ := (hL.of_isClosed_subset isClosed_frontier hL.isClosed.frontier_subset)
    |>.elim_finite_subcover (fun x : frontier L => U x) (fun x => hUo x)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_connectedComponentIn (hfr hx)⟩
  classical
  set W : Set X := L ∪ ⋃ x ∈ t.filter fun z : frontier L => IsCompact (closure (U z)),
    closure (U x)
  have hWc : IsCompact W := hL.union ((Finset.finite_toSet _).isCompact_biUnion fun x hx =>
    (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)
  have hsub : Vᶜ ⊆ W := fun y hy => by
    by_cases hyK : y ∈ K
    · exact Or.inl (interior_subset (hKL hyK))
    have hyc : IsCompact (closure (U y)) := by_contra fun h => hy ⟨hyK, h⟩
    by_cases hyf : ∃ z ∈ U y, z ∈ frontier L
    · obtain ⟨z, hzy, hzf⟩ := hyf
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hzf)
      have he : U x = U y := (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
      refine Or.inr (mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hxt, ?_⟩, ?_⟩)
      · rwa [he]
      · rw [he]; exact subset_closure (mem_connectedComponentIn hyK)
    push Not at hyf
    -- a component off the frontier lies inside, or is a component of the space
    rcases isPreconnected_connectedComponentIn.subset_or_subset (s := U y) isOpen_interior
      hL.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (fun z hz => by
        by_cases hzL : z ∈ L
        · exact Or.inl (by_contra fun h => hyf z hz ⟨subset_closure hzL, h⟩)
        · exact Or.inr hzL) with h | h
    · exact Or.inl (interior_subset (h (mem_connectedComponentIn hyK)))
    have hcl : closure (U y) ⊆ U y := fun z hz => by
      have hzK : z ∉ K := fun hzK => by
        obtain ⟨w, hwL, hw⟩ := mem_closure_iff.1 hz _ isOpen_interior (hKL hzK)
        exact h hw (interior_subset hwL)
      obtain ⟨w, hw, hwy⟩ := mem_closure_iff.1 hz _ (hUo z) (mem_connectedComponentIn hzK)
      rw [show U y = U z from
        (connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hw).symm]
      exact mem_connectedComponentIn hzK
    have hclo : IsClosed (U y) := closure_subset_iff_isClosed.1 hcl
    have hcc : connectedComponent y = U y :=
      (IsClopen.connectedComponent_subset ⟨hclo, hUo y⟩
        (mem_connectedComponentIn hyK)).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponent
          (mem_connectedComponentIn hyK))
    exact absurd (hcc ▸ hclo.closure_eq ▸ hyc) (hX y)
  refine ⟨Vᶜ, hWc.of_isClosed_subset hVo.isClosed_compl hsub, fun x hx hxV => hxV.1 hx,
    fun x hx hc => ?_⟩
  rw [compl_compl] at hc
  have hxV : x ∈ V := not_not.1 hx
  refine hxV.2 (hc.of_isClosed_subset isClosed_closure (closure_mono ?_))
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxV.1) (hmem x hxV)
