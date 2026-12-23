import Canon.Other.Proofs.Lemmas.GroupTheory.TreeFold

/-!
# Automorphisms of a tree that commute with a group

A group acts on a tree with one orbit of edges, without inversion and without fixed vertex. An
automorphism of the tree that commutes with the group and fixes a vertex is the identity. One that
is not moves every vertex equally far, so the tree is a line along which it translates: every
vertex has two neighbours, and what fixes a vertex fixes them.

## Main results

* `Canon.TreeSplitting.apply_eq_self_of_fixed`
* `Canon.TreeSplitting.exists_neighbours_of_ne`
* `Canon.TreeSplitting.dist_apply_lt_or`: the translations by one step reach every vertex.
-/

open SimpleGraph

namespace Canon.TreeSplitting

private theorem dist_apply {V : Type*} {T : SimpleGraph V} (hT : T.Connected) (σ : T ≃g T)
    (x y : V) : T.dist (σ x) (σ y) = T.dist x y := by
  have key : ∀ (σ : T ≃g T) (x y : V), T.dist (σ x) (σ y) ≤ T.dist x y := fun σ x y => by
    obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist x y
    exact (dist_le (p.map σ.toHom)).trans ((Walk.length_map _ _).trans hp).le
  refine le_antisymm (key σ x y) ?_
  simpa using key σ.symm (σ x) (σ y)

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} (hT : T.IsTree)
  (horb : ∀ a b c d, T.Adj a b → T.Adj c d → ∃ g : G, s(g • a, g • b) = s(c, d))
  (hfix : ∀ v : V, ∃ g : G, g • v ≠ v) (σ : T ≃g T) (hσ : ∀ (g : G) (v : V), σ (g • v) = g • σ v)
include hT horb hfix hσ

/-- An automorphism commuting with the group that fixes a vertex fixes all of them. -/
theorem apply_eq_self_of_fixed {v : V} (hv : σ v = v) (w : V) : σ w = w := by
  obtain ⟨g, hg⟩ := hfix v
  obtain ⟨a, ha, had⟩ := exists_adj_dist_add_one hT.connected (Ne.symm hg)
  have hσa : σ a = a := by
    have hadj : T.Adj v (σ a) := by
      have := σ.map_adj_iff.2 ha
      rwa [hv] at this
    refine eq_of_adj_of_dist_add_one hT hadj ha ?_ had
    have h := dist_apply hT.connected σ a (g • v)
    rw [hσ, hv] at h
    rw [h, had]
  obtain ⟨g', hg'⟩ := hfix w
  obtain ⟨b, hb, -⟩ := exists_adj_dist_add_one hT.connected (Ne.symm hg')
  obtain ⟨k, hk⟩ := horb v a w b ha hb
  rcases Sym2.eq_iff.1 hk with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · rw [hσ, hv]
  · rw [hσ, hσa]

variable (hadj : PreservesAdj G T) (hinv : NoInversion G T)
include hadj hinv

/-- An automorphism commuting with the group that is not the identity makes the tree a line:
each vertex has two neighbours, fixed by what fixes the vertex. -/
theorem exists_neighbours_of_ne {v₀ : V} (h₀ : σ v₀ ≠ v₀) (u : V) :
    ∃ a b : V, a ≠ b ∧ T.Adj u a ∧ T.Adj u b ∧ (∀ x, T.Adj u x → x = a ∨ x = b) ∧
      ∀ g : G, g • u = u → g • a = a ∧ g • b = b := by
  classical
  have hdist : ∀ (g : G) (x y : V), T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    TreePotential.dist_smul hT hadj g x y
  have hne : ∀ x, σ x ≠ x := fun x hx => h₀ (apply_eq_self_of_fixed hT horb hfix σ hσ hx v₀)
  -- a vertex moved least
  obtain ⟨u₀, hmin⟩ : ∃ u₀, ∀ x, T.dist u₀ (σ u₀) ≤ T.dist x (σ x) := by
    have h : ∃ n, ∃ x, T.dist x (σ x) = n := ⟨_, v₀, rfl⟩
    obtain ⟨u₀, hu₀⟩ := Nat.find_spec h
    exact ⟨u₀, fun x => hu₀.trans_le (Nat.find_min' h ⟨x, rfl⟩)⟩
  set n := T.dist u₀ (σ u₀)
  -- every vertex is moved as far
  have heq : ∀ x, T.dist x (σ x) = n := fun x => by
    obtain ⟨a, ha, had⟩ := exists_adj_dist_add_one hT.connected (hne u₀).symm
    have hda : T.dist a (σ a) ≤ n := by
      have h1 := hT.connected.dist_triangle (u := a) (v := σ u₀) (w := σ a)
      rw [dist_apply hT.connected σ, dist_eq_one_iff_adj.2 ha] at h1
      omega
    obtain ⟨g, hg⟩ := hfix x
    obtain ⟨b, hb, -⟩ := exists_adj_dist_add_one hT.connected (Ne.symm hg)
    obtain ⟨k, hk⟩ := horb u₀ a x b ha hb
    rcases Sym2.eq_iff.1 hk with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · rw [hσ, hdist]
    · rw [hσ, hdist]
      exact le_antisymm hda (hmin a)
  have hn : 0 < n := hT.connected.pos_dist_of_ne (hne u₀).symm
  obtain ⟨a, ha, had⟩ := exists_adj_dist_add_one hT.connected (hne u).symm
  obtain ⟨c, hc, hcd⟩ := exists_adj_dist_add_one hT.connected (hne u)
  rw [heq] at had
  rw [dist_comm (v := u), dist_comm (v := u), heq] at hcd
  have hadjb : T.Adj u (σ.symm c) := σ.map_adj_iff.1 (by rwa [σ.apply_symm_apply])
  have hfixes : ∀ g : G, g • u = u → g • a = a ∧ g • σ.symm c = σ.symm c := fun g hg => by
    have hgu : g • σ u = σ u := by rw [← hσ, hg]
    refine ⟨eq_of_adj_of_dist_add_one hT (hg ▸ hadj g ha) ha ?_ (had.trans (heq u).symm), ?_⟩
    · have := hdist g a (σ u)
      rw [hgu] at this
      rw [this, had, heq]
    · refine σ.injective ?_
      rw [hσ, σ.apply_symm_apply]
      refine eq_of_adj_of_dist_add_one hT (s := u) (hgu ▸ hadj g hc) hc ?_
        (by rw [dist_comm, hcd, dist_comm, heq])
      have := hdist g c u
      rw [hg] at this
      rw [this, dist_comm, hcd, dist_comm, heq]
  refine ⟨a, σ.symm c, fun hac => ?_, ha, hadjb, fun x hx => ?_, hfixes⟩
  · have hσa : σ a = c := by rw [hac, σ.apply_symm_apply]
    obtain h1 | h2 : n = 1 ∨ 2 ≤ n := by omega
    · -- the edge is turned over, so all are and the tree is one edge
      have hau : a = σ u := hT.connected.dist_eq_zero_iff.1 (by omega)
      have hcu : c = u := (hT.connected.dist_eq_zero_iff.1 (by omega)).symm
      have hσσ : σ (σ u) = u := by rw [← hau, hσa, hcu]
      have hflip : ∀ x y, T.Adj x y → σ x = y := fun x y hxy => by
        obtain ⟨g, hg⟩ := horb u a x y ha hxy
        rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hσ, hau]
        · rw [hσ, hau, hσσ]
      have huniv : ∀ x, x = u ∨ x = σ u := fun x => by
        obtain ⟨p⟩ := hT.connected.preconnected u x
        suffices ∀ {y z : V} (q : T.Walk y z), (y = u ∨ y = σ u) → z = u ∨ z = σ u from
          this p (.inl rfl)
        intro y z q
        induction q with
        | nil => exact id
        | @cons y w z hyw q ih =>
          intro hy
          refine ih ?_
          rw [← hflip y w hyw]
          rcases hy with rfl | rfl
          exacts [.inr rfl, .inl hσσ]
      obtain ⟨g, hg⟩ := hfix u
      have hgu : g • u = σ u := (huniv _).resolve_left hg
      exact hinv g (hau ▸ ha) hgu (by rw [← hσ, hgu, hσσ])
    · -- the two steps of one geodesic would shorten it
      have hne' : σ u ≠ a := fun h => by
        rw [h, dist_self] at had
        omega
      obtain ⟨c', hc', hcd'⟩ := exists_adj_dist_add_one hT.connected hne'
      have := hT.connected.dist_triangle (u := c') (v := a) (w := u)
      have := hT.connected.dist_triangle (u := σ u) (v := c') (w := u)
      have := dist_eq_one_iff_adj.2 hc'
      have := dist_eq_one_iff_adj.2 ha.symm
      have e1 : T.dist (σ u) a = T.dist a (σ u) := dist_comm
      have e2 : T.dist (σ u) u = n := by rw [dist_comm, heq]
      have hcc : c' = c := eq_of_adj_of_dist_add_one hT (s := u) hc' hc (by omega)
        (by rw [dist_comm, hcd, e2])
      have h3 := heq a
      rw [hσa, ← hcc, dist_comm] at h3
      omega
  · by_contra hno
    rw [not_or] at hno
    -- the step goes away from the image
    have hd : T.dist x (σ u) = n + 1 := by
      by_contra hd
      obtain ⟨y, hy, hyx, hyu⟩ := exists_adj_of_dist_ne hT (r := u) (s := x) (t := σ u) (by
        rw [dist_eq_one_iff_adj.2 hx, heq]; omega)
      rw [dist_eq_one_iff_adj.2 hx] at hyx
      obtain rfl := hT.connected.dist_eq_zero_iff.1 (by omega : T.dist y x = 0)
      exact hno.1 (eq_of_adj_of_dist_add_one hT hy ha hyu (had.trans (heq u).symm))
    have h1 := hT.connected.dist_triangle (u := c) (v := u) (w := x)
    have h2 := hT.connected.dist_triangle (u := σ u) (v := c) (w := x)
    have := dist_eq_one_iff_adj.2 hc
    have := dist_eq_one_iff_adj.2 hx
    have : T.dist c u + 1 = n := by rw [dist_comm, hcd]
    have e3 : T.dist (σ u) x = n + 1 := by rw [dist_comm, hd]
    refine hno.2 (σ.injective ?_)
    rw [σ.apply_symm_apply]
    refine eq_of_adj_of_dist_add_one hT (s := x) (σ.map_adj_iff.2 hx) hc ?_ (by omega)
    rw [dist_comm, heq, e3]

/-- An automorphism commuting with the group that moves some vertex to a neighbour moves every
vertex one step nearer to any other, forwards or backwards. -/
theorem dist_apply_lt_or {v₀ : V} (h₁ : T.Adj v₀ (σ v₀)) {v w : V} (hwv : w ≠ v) :
    T.dist (σ w) v < T.dist w v ∨ T.dist (σ.symm w) v < T.dist w v := by
  have h₀ : σ v₀ ≠ v₀ := h₁.ne.symm
  have hone : ∀ x, T.Adj x (σ x) := fun x => by
    obtain ⟨g, hg⟩ := hfix x
    obtain ⟨b, hb, -⟩ := exists_adj_dist_add_one hT.connected (Ne.symm hg)
    obtain ⟨k, hk⟩ := horb v₀ (σ v₀) x b h₁ hb
    rcases Sym2.eq_iff.1 hk with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · rw [hσ]; exact hadj k h₁
    · rw [hσ]; exact hadj k (σ.map_adj_iff.2 h₁)
  have htwo : ∀ x, σ (σ x) ≠ x := fun x hx => by
    obtain ⟨a, b, hab, ha, hb, -⟩ :=
      exists_neighbours_of_ne hT horb hfix σ hσ hadj hinv h₀ x
    have hflip : ∀ y, T.Adj x y → σ x = y := fun y hy => by
      obtain ⟨g, hg⟩ := horb x (σ x) x y (hone x) hy
      rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (congrArg σ h1.symm).trans ((hσ g x).trans h2)
      · exact (congrArg σ h2.symm).trans ((hσ g (σ x)).trans (by rw [hx, h1]))
    exact hab ((hflip a ha).symm.trans (hflip b hb))
  obtain ⟨c, hc, hcd⟩ := exists_adj_dist_add_one hT.connected hwv
  obtain ⟨a, b, hab, ha, hb, hall, -⟩ :=
    exists_neighbours_of_ne hT horb hfix σ hσ hadj hinv h₀ w
  have hsymm : T.Adj w (σ.symm w) := by
    simpa using (hone (σ.symm w)).symm
  have hne : σ w ≠ σ.symm w := fun h => htwo w (by rw [h, σ.apply_symm_apply])
  have hc' : c = σ w ∨ c = σ.symm w := by
    rcases hall _ (hone w) with h1 | h1 <;> rcases hall _ hsymm with h2 | h2 <;>
      rcases hall c hc with h3 | h3 <;> simp_all
  rcases hc' with rfl | rfl
  · exact .inl (by omega)
  · exact .inr (by omega)

end Canon.TreeSplitting
