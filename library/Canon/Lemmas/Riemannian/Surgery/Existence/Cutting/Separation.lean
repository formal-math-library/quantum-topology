/-
Dead ends in a connected open set and the side of an open set.
-/
import Mathlib.Topology.Connected.LocallyConnected

/-!
# A separation criterion

Let `P` be open and call a set free if it avoids the frontier of `P`; a connected free set lies in
`P` or outside.  Suppose that each frontier point in a connected open set `C` lies in a dead end of
`C`: an open set `V` with a free connected open part `B`, such that `V \ B` is closed in `C` and
contains no `B` of another dead end.  Then each dead end has a side, the one of its `B`, and this
side is a locally constant function on `C`.  So two points of `C` outside all dead ends are on the
same side of `P`.

* `Riemannian.Surgery.DeadEnd`, `Riemannian.Surgery.mem_iff_mem_of_deadEnds`.
-/

open Set Filter
open scoped Topology

namespace Riemannian.Surgery

variable {X : Type*} [TopologicalSpace X]

/-- A preconnected set that avoids the frontier of `P` lies in `P` or outside it. -/
theorem mem_iff_mem_of_disjoint_frontier {P W : Set X} (hW : IsPreconnected W)
    (hP : Disjoint W (frontier P)) {x y : X} (hx : x ∈ W) (hy : y ∈ W) : x ∈ P ↔ y ∈ P := by
  suffices h : ∀ {a b}, a ∈ W → b ∈ W → a ∈ P → b ∈ P from ⟨h hx hy, h hy hx⟩
  intro a b ha hb haP
  by_contra hbP
  have hsub : W ⊆ interior P ∪ (closure P)ᶜ := fun z hz => by
    by_cases hzi : z ∈ interior P
    · exact Or.inl hzi
    · exact Or.inr fun hzc => disjoint_left.1 hP hz ⟨hzc, hzi⟩
  have ha' : a ∈ interior P := (hsub ha).resolve_right fun h => h (subset_closure haP)
  have hb' : b ∈ (closure P)ᶜ := (hsub hb).resolve_left fun h => hbP (interior_subset h)
  obtain ⟨z, -, hz1, hz2⟩ := hW _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  exact hz2 (interior_subset_closure hz1)

/-- A dead end of `C` for the open set `P`: an open part `V` of `C` with a free connected open
part `B`, the rest of `V` being closed in `C`. -/
structure DeadEnd (P C : Set X) where
  /-- The dead end. -/
  V : Set X
  /-- Its free part. -/
  B : Set X
  isOpen_V : IsOpen V
  V_subset : V ⊆ C
  isPreconnected_V : IsPreconnected V
  isOpen_B : IsOpen B
  isPreconnected_B : IsPreconnected B
  nonempty_B : B.Nonempty
  B_subset : B ⊆ V
  free : Disjoint B (frontier P)
  closed : closure (V \ B) ∩ C ⊆ V \ B

variable {P C : Set X}

/-- A preconnected subset of `C` that avoids the free part of a dead end and meets the rest of it
lies in the rest. -/
theorem DeadEnd.subset_rest (d : DeadEnd P C) {W : Set X} (hW : IsPreconnected W) (hWC : W ⊆ C)
    (hWB : Disjoint W d.B) (hne : (W ∩ (d.V \ d.B)).Nonempty) : W ⊆ d.V \ d.B := by
  intro z hz
  by_contra hzR
  have hsub : W ⊆ d.V ∪ (closure (d.V \ d.B))ᶜ := fun x hx => by
    by_cases hxV : x ∈ d.V
    · exact Or.inl hxV
    · exact Or.inr fun h => hxV (d.closed ⟨h, hWC hx⟩).1
  obtain ⟨x, hx, hxR⟩ := hne
  have hzV : z ∈ (closure (d.V \ d.B))ᶜ := fun h => hzR (d.closed ⟨h, hWC hz⟩)
  obtain ⟨p, hp, hp1, hp2⟩ := hW _ _ d.isOpen_V isClosed_closure.isOpen_compl hsub
    ⟨x, hx, hxR.1⟩ ⟨z, hz, hzV⟩
  exact hp2 (subset_closure ⟨hp1, disjoint_left.1 hWB hp⟩)

/-- **Separation by dead ends.** If every frontier point of `P` in the connected open set `C` has
a dead end, and no dead end without its free part contains the free part of another, then two
points of `C` outside all dead ends are both in `P` or both outside. -/
theorem mem_iff_mem_of_deadEnds [LocallyConnectedSpace X] (hC : IsOpen C) (hCc : IsPreconnected C)
    (d : ∀ y ∈ C ∩ frontier P, DeadEnd P C) (hmem : ∀ y hy, y ∈ (d y hy).V)
    (hnot : ∀ y hy z hz, ¬ (d z hz).B ⊆ (d y hy).V \ (d y hy).B)
    {p q : X} (hp : p ∈ C) (hq : q ∈ C) (hpd : ∀ y hy, p ∉ (d y hy).V)
    (hqd : ∀ y hy, q ∉ (d y hy).V) : p ∈ P ↔ q ∈ P := by
  -- the side of the free part
  let side : ∀ y ∈ C ∩ frontier P, Prop := fun y hy => (d y hy).B ⊆ P
  have hside : ∀ y hy, ∀ b ∈ (d y hy).B, (b ∈ P ↔ side y hy) := fun y hy b hb =>
    ⟨fun hbP c hc => (mem_iff_mem_of_disjoint_frontier (d y hy).isPreconnected_B (d y hy).free
      hb hc).1 hbP, fun h => h hb⟩
  -- overlapping dead ends have one side
  have hsame : ∀ y hy z hz, ((d y hy).V ∩ (d z hz).V).Nonempty → (side y hy ↔ side z hz) := by
    intro y hy z hz hyz
    by_cases hBB : ((d y hy).B ∩ (d z hz).B).Nonempty
    · obtain ⟨b, hb, hb'⟩ := hBB
      rw [← hside y hy b hb, ← hside z hz b hb']
    exfalso
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hBB
    have hA : ∀ y₁ hy₁ y₂ hy₂, Disjoint (d y₁ hy₁).B (d y₂ hy₂).B →
        Disjoint (d y₁ hy₁).B (d y₂ hy₂).V := fun y₁ hy₁ y₂ hy₂ hd => by
      rw [disjoint_left]
      intro b hb hb'
      exact hnot y₂ hy₂ y₁ hy₁ ((d y₂ hy₂).subset_rest (d y₁ hy₁).isPreconnected_B
        ((d y₁ hy₁).B_subset.trans (d y₁ hy₁).V_subset) hd
        ⟨b, hb, hb', disjoint_left.1 hd hb⟩)
    have h1 := hA y hy z hz hBB
    have h2 := hA z hz y hy hBB.symm
    obtain ⟨x, hx, hx'⟩ := hyz
    have hxy : x ∈ (d y hy).V \ (d y hy).B := ⟨hx, fun h => disjoint_left.1 h1 h hx'⟩
    refine hnot y hy z hz ((d z hz).B_subset.trans ((d y hy).subset_rest
      (d z hz).isPreconnected_V (d z hz).V_subset h1.symm ⟨x, hx', hxy⟩))
  -- the side of every point
  let F : X → Prop := fun x => ∀ y hy, x ∈ (d y hy).V → side y hy
  let G : X → Prop := fun x => (∃ y hy, x ∈ (d y hy).V) ∨ x ∈ P
  let f : X → Prop := fun x => F x ∧ G x
  have hfV : ∀ x y hy, x ∈ (d y hy).V → (f x ↔ side y hy) := fun x y hy hx =>
    ⟨fun h => h.1 y hy hx, fun h => ⟨fun z hz hxz => (hsame y hy z hz ⟨x, hx, hxz⟩).1 h,
      Or.inl ⟨y, hy, hx⟩⟩⟩
  have hfO : ∀ x, (∀ y hy, x ∉ (d y hy).V) → (f x ↔ x ∈ P) := fun x hx =>
    ⟨fun h => h.2.resolve_left fun ⟨y, hy, hxy⟩ => hx y hy hxy,
      fun h => ⟨fun y hy hxy => absurd hxy (hx y hy), Or.inr h⟩⟩
  have hloc : ∀ x ∈ C, ∀ᶠ x' in 𝓝 x, f x' ↔ f x := by
    intro x hx
    by_cases hxd : ∃ y hy, x ∈ (d y hy).V
    · obtain ⟨y, hy, hxV⟩ := hxd
      filter_upwards [(d y hy).isOpen_V.mem_nhds hxV] with x' hx'
      rw [hfV x' y hy hx', hfV x y hy hxV]
    push Not at hxd
    have hxF : x ∉ frontier P := fun h => hxd x ⟨hx, h⟩ (hmem x ⟨hx, h⟩)
    obtain ⟨W, hW, hWo, hxW, hWc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x
      (C ∩ (frontier P)ᶜ) ((hC.inter isClosed_frontier.isOpen_compl).mem_nhds ⟨hx, hxF⟩)
    have hWF : Disjoint W (frontier P) := disjoint_left.2 fun z hz => (hW hz).2
    filter_upwards [hWo.mem_nhds hxW] with x' hx'
    rw [hfO x hxd]
    by_cases hx'd : ∃ y hy, x' ∈ (d y hy).V
    · obtain ⟨y, hy, hx'V⟩ := hx'd
      obtain ⟨b, hbW, hbB⟩ : (W ∩ (d y hy).B).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
        exact hxd y hy ((d y hy).subset_rest hWc.isPreconnected (fun z hz => (hW hz).1) hne
          ⟨x', hx', hx'V, disjoint_left.1 hne hx'⟩ hxW).1
      rw [hfV x' y hy hx'V, ← hside y hy b hbB]
      exact mem_iff_mem_of_disjoint_frontier hWc.isPreconnected hWF hbW hxW
    · push Not at hx'd
      rw [hfO x' hx'd]
      exact mem_iff_mem_of_disjoint_frontier hWc.isPreconnected hWF hx' hxW
  rw [← hfO p hpd, ← hfO q hqd]
  suffices h : ∀ {a b}, a ∈ C → b ∈ C → f a → f b from ⟨h hp hq, h hq hp⟩
  intro a b ha hb hfa
  by_contra hfb
  have hsub : C ⊆ interior {x | f x} ∪ interior {x | ¬ f x} := fun x hx => by
    by_cases hfx : f x
    · exact Or.inl (mem_interior_iff_mem_nhds.2
        (Filter.mem_of_superset (hloc x hx) fun x' h => h.2 hfx))
    · exact Or.inr (mem_interior_iff_mem_nhds.2
        (Filter.mem_of_superset (hloc x hx) fun x' h h' => hfx (h.1 h')))
  obtain ⟨z, -, hz1, hz2⟩ := hCc _ _ isOpen_interior isOpen_interior hsub
    ⟨a, ha, (hsub ha).resolve_right fun h => interior_subset (s := {x | ¬ f x}) h hfa⟩
    ⟨b, hb, (hsub hb).resolve_left fun h => hfb (interior_subset (s := {x | f x}) h)⟩
  exact interior_subset (s := {x | ¬ f x}) hz2 (interior_subset (s := {x | f x}) hz1)

end Riemannian.Surgery
