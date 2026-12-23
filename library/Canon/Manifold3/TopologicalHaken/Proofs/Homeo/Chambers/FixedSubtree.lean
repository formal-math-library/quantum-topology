/-
An element fixing a point of a tree without leaves off its fixed set fixes the tree.
-/
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting

/-!
# Fixed subtrees of finitely many orbits

Let a group act on a tree with finitely many orbits of vertices and let an element fix a vertex,
its fixed vertices being kept by the group.  Their distance is bounded, and a vertex farthest from
them has one neighbour.  So when every vertex off the fixed set has two neighbours, all are fixed.

## Main results

* `LowDimensionalTopology.Chambers.forall_smul_eq_of_two_neighbours`

This file contains auxiliary lemmas only.
-/

open Canon.TreeSplitting (PreservesAdj)
open SimpleGraph (Walk)

namespace LowDimensionalTopology.Chambers

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- The action keeps distances. -/
theorem dist_smul_smul (hT : T.Connected) (hadj : PreservesAdj G T) (g : G) (a b : V) :
    T.dist (g • a) (g • b) = T.dist a b := by
  have key : ∀ (g : G) (a b : V), T.dist (g • a) (g • b) ≤ T.dist a b := fun g a b => by
    obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist a b
    let f : T →g T := ⟨(g • ·), fun h => hadj g h⟩
    exact (SimpleGraph.dist_le (p.map f)).trans (by rw [Walk.length_map, hp])
  exact (key g a b).antisymm (by simpa using key g⁻¹ (g • a) (g • b))

/-- The path between two fixed vertices is fixed. -/
theorem smul_eq_of_mem_path (hT : T.IsTree) (hadj : PreservesAdj G T) (c : G) {a b x : V}
    (ha : c • a = a) (hb : c • b = b) (p : T.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support) :
    c • x = x := by
  let f : T →g T := ⟨(c • ·), fun h => hadj c h⟩
  have h := (hT.existsUnique_path a b).unique
    (y₁ := (p.map f).copy ha hb) (y₂ := p)
    (by rw [Walk.isPath_copy]; exact hp.map (MulAction.injective (β := V) c)) hp
  have h' := congrArg Walk.support h
  rw [Walk.support_copy, Walk.support_map] at h'
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have := List.getElem_of_eq h' (i := n) (by rwa [List.length_map])
  rwa [List.getElem_map] at this

/-- **An element fixes the tree when no vertex off its fixed set is a leaf.** -/
theorem forall_smul_eq_of_two_neighbours (hT : T.IsTree) (hadj : PreservesAdj G T) {c : G}
    (hkeep : ∀ (g : G) (v : V), c • v = v → c • g • v = g • v) (hne : ∃ v : V, c • v = v)
    (hfin : ∃ s : Set V, s.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ s)
    (htwo : ∀ v : V, c • v ≠ v → ∃ u w, T.Adj v u ∧ T.Adj v w ∧ u ≠ w) (v : V) : c • v = v := by
  classical
  obtain ⟨s, hs, horb⟩ := hfin
  obtain ⟨f₀, hf₀⟩ := hne
  -- the distance to the fixed set
  have hex : ∀ v, ∃ n, ∃ f, c • f = f ∧ T.dist v f = n := fun v => ⟨_, f₀, hf₀, rfl⟩
  let d : V → ℕ := fun v => Nat.find (hex v)
  have hspec : ∀ v, ∃ f, c • f = f ∧ T.dist v f = d v := fun v => Nat.find_spec (hex v)
  have hle : ∀ v f, c • f = f → d v ≤ T.dist v f := fun v f hf => Nat.find_le ⟨f, hf, rfl⟩
  have hd : ∀ (g : G) v, d (g • v) ≤ d v := fun g v => by
    obtain ⟨f, hf, e⟩ := hspec v
    exact (hle _ _ (hkeep g f hf)).trans (by rw [dist_smul_smul hT.connected hadj, e])
  obtain ⟨g, hg⟩ := horb v
  obtain ⟨a, -, hmax⟩ := hs.toFinset.exists_max_image d ⟨g • v, hs.mem_toFinset.2 hg⟩
  have hall : ∀ w, d w ≤ d a := fun w => by
    obtain ⟨g, hg⟩ := horb w
    have h := hd g⁻¹ (g • w)
    rw [inv_smul_smul] at h
    exact h.trans (hmax _ (hs.mem_toFinset.2 hg))
  obtain ⟨f, hf, hdist⟩ := hspec a
  by_cases ha : c • a = a
  · obtain ⟨f', hf', e⟩ := hspec v
    have h0 : T.dist v f' = 0 := by
      have := hle a a ha
      rw [SimpleGraph.dist_self] at this
      have := hall v
      omega
    rw [hT.connected.dist_eq_zero_iff.1 h0, hf']
  exfalso
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a f
  have hpath := p.isPath_of_length_eq_dist hp
  cases p with
  | nil => exact ha hf
  | @cons _ u₀ _ hau₀ p =>
    rw [Walk.cons_isPath_iff] at hpath
    obtain ⟨x, hax, hxu⟩ : ∃ x, T.Adj a x ∧ x ≠ u₀ := by
      obtain ⟨u, w, hu, hw, huw⟩ := htwo a ha
      by_cases h : u = u₀
      exacts [⟨w, hw, fun e => huw (h.trans e.symm)⟩, ⟨u, hu, h⟩]
    obtain ⟨f', hf', hxd⟩ := hspec x
    obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x f'
    have haq : a ∉ q.support := fun h => by
      have h1 := (hle a f' hf').trans (SimpleGraph.dist_le (q.dropUntil a h))
      have h2 := congrArg Walk.length (q.take_spec h)
      rw [Walk.length_append] at h2
      have h3 : (q.takeUntil a h).length ≠ 0 := fun e => hax.ne' (Walk.eq_of_length_eq_zero e)
      have := hall x
      omega
    obtain ⟨r, hr, -⟩ := hT.existsUnique_path f' f
    have har : a ∉ r.support := fun h => ha (smul_eq_of_mem_path hT hadj c hf' hf r hr h)
    let W := q.append (r.append p.reverse)
    have haW : a ∉ W.support := by
      simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, not_or]
      exact ⟨haq, har, hpath.2⟩
    have hsq : (Walk.cons hax.symm (Walk.cons hau₀ Walk.nil)).IsPath := by
      simp [hax.ne', hau₀.ne, hxu]
    refine haW (W.support_bypass_subset_support ?_)
    rw [(hT.existsUnique_path x u₀).unique W.bypass_isPath hsq]
    simp

end LowDimensionalTopology.Chambers
