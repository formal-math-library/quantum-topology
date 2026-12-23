/-
Connected components of an open set cut along the boundary of a disc.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Complex

/-!
# Cutting an open set along the boundary of a disc

Let `F` be an open set, `D` an open and `K` a closed set with `D ⊆ K ⊆ F`, placed like an open disc
and its closure.  Cut along `K \ D`, the set `F` falls into the components that it had before, each
without `K`, and the new component `D`.

## Main results

* `Published5.isPreconnected_diff_of_collar`: a connected open set stays connected when a closed
  set with a connected collar is removed.
* `Published5.connectedComponentIn_cut_of_mem`, `Published5.connectedComponentIn_cut_of_notMem`:
  the components of `F` cut along the boundary of `D`.
-/

open Set Metric

namespace Published5

variable {X : Type*} [TopologicalSpace X] {F U D K E : Set X}

/-- A connected open set stays connected when a closed set `K` is removed that has an open
neighbourhood `E` in it such that `E` without `K` is connected. -/
theorem isPreconnected_diff_of_collar (hU : IsPreconnected U) (hUo : IsOpen U) (hE : IsOpen E)
    (hK : IsClosed K) (hEU : E ⊆ U) (hKE : K ⊆ E) (hc : IsPreconnected (E \ K)) :
    IsPreconnected (U \ K) := by
  intro V W hV hW hsub hUV hUW
  by_contra hne
  have hdis : ∀ x ∈ U \ K, x ∈ V → x ∉ W := fun x hx h h' => hne ⟨x, hx, h, h'⟩
  have key : ∀ V W : Set X, IsOpen V → IsOpen W → U \ K ⊆ V ∪ W → (∀ x ∈ U \ K, x ∈ V → x ∉ W) →
      E \ K ⊆ V → ((U \ K) ∩ W).Nonempty → ((U \ K) ∩ V).Nonempty → False := by
    intro V W hV hW hsub hdis hEV ⟨y, hy, hyW⟩ ⟨x, hx, hxV⟩
    obtain ⟨p, hpU, hp, hp'⟩ := hU (V ∩ (U \ K) ∪ E) (W ∩ (U \ K))
      ((hV.inter (hUo.sdiff hK)).union hE) (hW.inter (hUo.sdiff hK))
      (fun q hq => by
        by_cases h : q ∈ K
        · exact Or.inl (Or.inr (hKE h))
        · exact (hsub ⟨hq, h⟩).imp (fun h' => Or.inl ⟨h', hq, h⟩) fun h' => ⟨h', hq, h⟩)
      ⟨x, hx.1, Or.inl ⟨hxV, hx⟩⟩ ⟨y, hy.1, hyW, hy⟩
    rcases hp with hp | hp
    · exact hdis p hp.2 hp.1 hp'.1
    · exact hdis p hp'.2 (hEV ⟨hp, hp'.2.2⟩) hp'.1
  have hsubE : E \ K ⊆ V ∪ W := (sdiff_subset_sdiff_left hEU).trans hsub
  have hE' : (E \ K) ∩ (V ∩ W) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => hdis x ⟨hEU hx.1.1, hx.1.2⟩ hx.2.1 hx.2.2
  rcases isPreconnected_iff_subset_of_disjoint.1 hc V W hV hW hsubE hE' with h | h
  · exact key V W hV hW hsub hdis h hUW hUV
  · exact key W V hW hV (union_comm V W ▸ hsub) (fun x hx h h' => hdis x hx h' h) h hUV hUW

/-- A disc `D` is a component of an open set cut along its boundary `K \ D`. -/
theorem connectedComponentIn_cut_of_mem (hD : IsOpen D) (hDc : IsPreconnected D) (hK : IsClosed K)
    (hDK : D ⊆ K) (hKF : K ⊆ F) {p : X} (hp : p ∈ D) :
    connectedComponentIn (F \ (K \ D)) p = D := by
  have hsub : D ⊆ F \ (K \ D) := fun x hx => ⟨hKF (hDK hx), fun h => h.2 hx⟩
  refine subset_antisymm ?_ (hDc.subset_connectedComponentIn hp hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hD hK.isOpen_compl
    (disjoint_compl_right.mono_left hDK) (fun x hx => ?_)
    ⟨p, mem_connectedComponentIn (hsub hp), hp⟩
  by_cases h : x ∈ K
  · exact Or.inl (by_contra fun h' => (connectedComponentIn_subset _ _ hx).2 ⟨h, h'⟩)
  · exact Or.inr h

/-- The components of an open set `F` cut along the boundary `K \ D` of a disc `D`, other than `D`,
are the components of `F` without `K`. -/
theorem connectedComponentIn_cut_of_notMem [LocallyConnectedSpace X] (hF : IsOpen F) (hD : IsOpen D)
    (hK : IsClosed K) (hDK : D ⊆ K) (hKE : K ⊆ E) (hE : IsOpen E) (hEF : E ⊆ F)
    (hEc : IsPreconnected E) (hc : IsPreconnected (E \ K)) {p : X} (hp : p ∈ F) (hpK : p ∉ K) :
    connectedComponentIn (F \ (K \ D)) p = connectedComponentIn F p \ K := by
  have hsub : F \ K ⊆ F \ (K \ D) := sdiff_subset_sdiff_right sdiff_subset
  refine subset_antisymm (subset_sdiff.2 ⟨connectedComponentIn_mono _ sdiff_subset, ?_⟩) ?_
  · refine disjoint_left.2 fun x hx hxK => ?_
    have h := isPreconnected_connectedComponentIn.subset_left_of_subset_union hK.isOpen_compl hD
      (disjoint_compl_left.mono_right hDK) (fun y hy => ?_)
      ⟨p, mem_connectedComponentIn (hsub ⟨hp, hpK⟩), hpK⟩
    · exact h hx hxK
    by_cases h : y ∈ K
    · exact Or.inr (by_contra fun h' => (connectedComponentIn_subset _ _ hy).2 ⟨h, h'⟩)
    · exact Or.inl h
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨mem_connectedComponentIn hp, hpK⟩
      fun x hx => hsub ⟨connectedComponentIn_subset _ _ hx.1, hx.2⟩
    by_cases h : (connectedComponentIn F p ∩ E).Nonempty
    · refine isPreconnected_diff_of_collar isPreconnected_connectedComponentIn
        hF.connectedComponentIn hE hK ?_ hKE hc
      obtain ⟨x, hx, hxE⟩ := h
      rw [connectedComponentIn_eq hx]
      exact hEc.subset_connectedComponentIn hxE hEF
    · rw [(disjoint_left.2 fun x hx hxK => h ⟨x, hx, hKE hxK⟩ :
        Disjoint (connectedComponentIn F p) K).sdiff_eq_left]
      exact isPreconnected_connectedComponentIn

end Published5
