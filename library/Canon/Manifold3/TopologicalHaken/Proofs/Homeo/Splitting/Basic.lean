/-
Splittings with rigid and small vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Rigid
import Mathlib.GroupTheory.Torsion

/-!
# Rigid splittings

A group `O` with a torsion free normal subgroup `P` acts on a tree with commutative, not cyclic,
edge stabilisers in `P`.  A vertex is small, with two neighbours exchanged by its stabiliser, or
rigid.  A rigid vertex has an element, its fibre, a power of which every element of `P` that
fixes two edges at the vertex has; the fibres at two rigid vertices that are adjacent, or beside
one small vertex, have no power in common but `1`.  These are conditions on single vertices and
edges, so they can be read from a finite graph of groups.  They make the action of `P`
acylindrical, and they make the pairs of adjacent rigid vertices known from the stabilisers.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting`.
* `LowDimensionalTopology.Splitting.IsRigidSplitting.isAcylindrical`.
* `LowDimensionalTopology.Splitting.IsRigidSplitting.neighbours_iff_noncyclic`.
-/

open SimpleGraph Canon.TreeSplitting MulAction

namespace LowDimensionalTopology.Splitting

universe u

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}
  {P : Subgroup O} {small : Set V}

/-- Two elements without a common power other than that of exponent zero. -/
def IndependentPair (x y : O) : Prop :=
  ∀ m n : ℤ, x ^ m = y ^ n → m = 0 ∧ n = 0

/-- Two elements with no common power but the identity. -/
def NoCommonPower (x y : O) : Prop :=
  ∀ m n : ℤ, x ^ m = y ^ n → x ^ m = 1

/-- The elements of `P` fixing two vertices contain an independent pair. -/
def NoncyclicPair (P : Subgroup O) (v w : V) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, x • v = v ∧ x • w = w ∧ y • v = v ∧ y • w = w ∧ IndependentPair x y

/-- Two rigid vertices are neighbours when they are adjacent or beside one small vertex. -/
def Neighbours (T : SimpleGraph V) (small : Set V) (v w : V) : Prop :=
  v ∉ small ∧ w ∉ small ∧ (T.Adj v w ∨ v ≠ w ∧ ∃ s ∈ small, T.Adj s v ∧ T.Adj s w)

/-- A splitting of a group by an action on a tree with rigid and small vertices. -/
structure IsRigidSplitting (P : Subgroup O) (T : SimpleGraph V) (small : Set V)
    (fibre : V → O) : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The action keeps adjacency. -/
  preservesAdj : PreservesAdj O T
  /-- No element inverts an edge. -/
  noInversion : NoInversion O T
  /-- The subgroup is torsion free. -/
  torsionFree : ∀ g ∈ P, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1
  /-- Elements of the subgroup fixing one edge commute. -/
  commute : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g ∈ P, ∀ k ∈ P, g • a = a → g • b = b → k • a = a →
    k • b = b → Commute g k
  /-- The stabiliser of an edge is not cyclic. -/
  noncyclic : ∀ ⦃a b : V⦄, T.Adj a b → NoncyclicPair P a b
  /-- Two edges at a rigid vertex share only the fibre. -/
  star : ∀ v ∉ small, ∀ ⦃a b : V⦄, T.Adj v a → T.Adj v b → a ≠ b → ∀ g ∈ P, g • a = a →
    g • v = v → g • b = b → ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, g ^ n = fibre v ^ j
  /-- The fibres of neighbours differ. -/
  fibre_ne : ∀ ⦃v w : V⦄, Neighbours T small v w → NoCommonPower (fibre v) (fibre w)
  /-- A small vertex has two neighbours, both rigid and exchanged by an element fixing it. -/
  small_nbrs : ∀ s ∈ small, ∃ a b : V, a ∉ small ∧ b ∉ small ∧ a ≠ b ∧
    (∀ x, T.Adj s x ↔ x = a ∨ x = b) ∧ ∃ g : O, g • s = s ∧ g • a = b
  /-- Squares in the stabiliser of a small vertex commute. -/
  small_squares : ∀ s ∈ small, ∀ g ∈ P, ∀ k ∈ P, g • s = s → k • s = s →
    Commute (g * g) (k * k)
  /-- The stabiliser of a vertex that is not small is rigid. -/
  rigid : ∀ v ∉ small, IsRigid ↥(stabilizer O v ⊓ P)

namespace IsRigidSplitting

variable {fibre : V → O} (h : IsRigidSplitting P T small fibre)
include h

/-- The action of the subgroup keeps distances. -/
theorem dist_smul (g : O) (x y : V) : T.dist (g • x) (g • y) = T.dist x y :=
  Canon.TreePotential.dist_smul h.isTree h.preservesAdj g x y

/-- What fixes two vertices fixes those between them. -/
theorem smul_eq_of_between {g : O} {x y z : V} (hz : Between T x y z) (hx : g • x = x)
    (hy : g • y = y) : g • z = z := by
  have hg := hz.smul h.isTree h.preservesAdj g
  have hd := h.dist_smul g x z
  rw [hx, hy] at hg
  rw [hx] at hd
  exact hg.eq_of_dist_eq h.isTree hz hd

/-- An independent pair cannot both have powers among the powers of one element. -/
theorem not_independent {x y t : O} (hy : y ∈ P) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {j k : ℤ} (ex : x ^ n = t ^ j) (ey : y ^ m = t ^ k) :
    ¬ IndependentPair x y := fun hind => by
  have e : x ^ ((n : ℤ) * k) = y ^ ((m : ℤ) * j) := by
    rw [zpow_mul, zpow_natCast, ex, zpow_mul, zpow_natCast, ey, ← zpow_mul, ← zpow_mul, mul_comm]
  obtain ⟨hk, -⟩ := hind _ _ e
  rcases mul_eq_zero.1 hk with hk | hk
  · omega
  · rw [hk, zpow_zero] at ey
    have hy1 := h.torsionFree y hy m hm ey
    have := hind 0 1 (by rw [hy1]; simp)
    omega

/-- An element fixing two segments that cross two neighbours is the identity. -/
theorem eq_one_of_neighbours {v w a b : V} (hvw : Neighbours T small v w) (hva : T.Adj v a)
    (hwb : T.Adj w b) {v' w' : V} (hvv' : T.Adj v v') (hww' : T.Adj w w') (hav : a ≠ v')
    (hbw : b ≠ w') {g : O} (hg : g ∈ P) (ha : g • a = a) (hv : g • v = v) (hv' : g • v' = v')
    (hw : g • w = w) (hw' : g • w' = w') (hb : g • b = b) : g = 1 := by
  obtain ⟨n, hn, j, ej⟩ := h.star v hvw.1 hva hvv' hav g hg ha hv hv'
  obtain ⟨m, hm, k, ek⟩ := h.star w hvw.2.1 hwb hww' hbw g hg hb hw hw'
  have e : fibre v ^ (j * m) = fibre w ^ (k * n) := by
    rw [zpow_mul, ← ej, zpow_mul, ← ek, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
  have h1 := h.fibre_ne hvw _ _ e
  rw [zpow_mul, ← ej, zpow_natCast, ← pow_mul] at h1
  exact h.torsionFree g hg _ (Nat.mul_pos hn hm) h1

/-- A small vertex has no small neighbour. -/
theorem notMem_of_adj {s x : V} (hs : s ∈ small) (hsx : T.Adj s x) : x ∉ small := by
  obtain ⟨a, b, ha, hb, -, hiff, -⟩ := h.small_nbrs s hs
  rcases (hiff x).1 hsx with rfl | rfl <;> assumption

/-- An element of the subgroup other than the identity fixes no two vertices farther apart than
four. -/
theorem dist_le_of_fixed {g : O} (hg : g ∈ P) (hne : g ≠ 1) {x y : V} (hx : g • x = x)
    (hy : g • y = y) : T.dist x y ≤ 4 := by
  by_contra hlt
  obtain ⟨W, hW⟩ := h.isTree.connected.exists_walk_length_eq_dist x y
  have hl : 5 ≤ W.length := by omega
  set v : ℕ → V := W.getVert
  have hfix : ∀ i ≤ 5, g • v i = v i := fun i hi =>
    h.smul_eq_of_between (dist_getVert h.isTree W hW (i := i) (by omega)).2 hx hy
  have hadj : ∀ i < 5, T.Adj (v i) (v (i + 1)) := fun i hi => W.adj_getVert_succ (by omega)
  have hinj : ∀ i ≤ 5, ∀ j ≤ 5, v i = v j → i = j := fun i hi j hj e => by
    rw [← (dist_getVert h.isTree W hW (i := i) (by omega)).1,
      ← (dist_getVert h.isTree W hW (i := j) (by omega)).1]
    exact congrArg (T.dist x) e
  -- two interior neighbours
  have key : ∀ i j, 1 ≤ i → i < j → j ≤ 4 → Neighbours T small (v i) (v j) → False :=
    fun i j hi hij hj hn => hne <|
      h.eq_one_of_neighbours hn (a := v (i - 1)) (b := v (j + 1))
        (v' := v (i + 1)) (w' := v (j - 1))
        (by simpa [show i - 1 + 1 = i by omega] using (hadj (i - 1) (by omega)).symm)
        (hadj j (by omega)) (hadj i (by omega))
        (by simpa [show j - 1 + 1 = j by omega] using (hadj (j - 1) (by omega)).symm)
        (fun e => by have := hinj _ (by omega) _ (by omega) e; omega)
        (fun e => by have := hinj _ (by omega) _ (by omega) e; omega)
        hg (hfix _ (by omega)) (hfix _ (by omega)) (hfix _ (by omega)) (hfix _ (by omega))
        (hfix _ (by omega)) (hfix _ (by omega))
  have across : ∀ i, i + 2 ≤ 5 → v i ∉ small → v (i + 1) ∈ small →
      Neighbours T small (v i) (v (i + 2)) := fun i hi hvi hs =>
    ⟨hvi, h.notMem_of_adj hs (hadj (i + 1) (by omega)), Or.inr
      ⟨fun e => by have := hinj _ (by omega) _ (by omega) e; omega, v (i + 1), hs,
        (hadj i (by omega)).symm, hadj (i + 1) (by omega)⟩⟩
  by_cases h1 : v 1 ∈ small
  · have h2 := h.notMem_of_adj h1 (hadj 1 (by omega))
    by_cases h3 : v 3 ∈ small
    · exact key 2 4 (by omega) (by omega) (by omega) (across 2 (by omega) h2 h3)
    · exact key 2 3 (by omega) (by omega) (by omega) ⟨h2, h3, Or.inl (hadj 2 (by omega))⟩
  · by_cases h2 : v 2 ∈ small
    · exact key 1 3 (by omega) (by omega) (by omega) (across 1 (by omega) h1 h2)
    · exact key 1 2 (by omega) (by omega) (by omega) ⟨h1, h2, Or.inl (hadj 1 (by omega))⟩

/-- **The action of the subgroup is acylindrical.** -/
theorem isAcylindrical : IsAcylindrical ↥P T where
  isTree := h.isTree
  preservesAdj g := h.preservesAdj (g : O)
  noInversion g := h.noInversion (g : O)
  commute _ _ hab g k h1 h2 h3 h4 := Subtype.ext (h.commute hab g g.2 k k.2 h1 h2 h3 h4).eq
  bounded g hg := ⟨4, fun _ _ hx hy => h.dist_le_of_fixed g.2 (fun e => hg (Subtype.ext e)) hx hy⟩

/-- Neighbours share an independent pair. -/
theorem noncyclicPair_of_neighbours {v w : V} (hvw : Neighbours T small v w) :
    NoncyclicPair P v w := by
  obtain ⟨-, -, hadj | ⟨hne, s, hs, hsv, hsw⟩⟩ := hvw
  · exact h.noncyclic hadj
  · obtain ⟨x, hx, y, hy, hxs, hxv, hys, hyv, hind⟩ := h.noncyclic hsv
    obtain ⟨a, b, -, -, -, hiff, -⟩ := h.small_nbrs s hs
    have hw : ∀ g : O, g • s = s → g • v = v → g • w = w := fun g hgs hgv => by
      have hg := hgs ▸ h.preservesAdj g hsw
      have hv := (hiff v).1 hsv
      have hw := (hiff w).1 hsw
      have hgw := (hiff _).1 hg
      have hne' : g • w ≠ v := fun e => hne (MulAction.injective g (hgv.trans e.symm))
      grind
    exact ⟨x, hx, y, hy, hxv, hw x hxs hxv, hyv, hw y hys hyv, hind⟩

/-- **Neighbours are known from the stabilisers.** -/
theorem neighbours_iff_noncyclic {v w : V} (hv : v ∉ small) (hw : w ∉ small) :
    Neighbours T small v w ↔ v ≠ w ∧ NoncyclicPair P v w := by
  refine ⟨fun hn => ⟨?_, h.noncyclicPair_of_neighbours hn⟩, ?_⟩
  · rcases hn.2.2 with hadj | ⟨hne, -⟩
    exacts [hadj.ne, hne]
  rintro ⟨hne, x, hx, y, hy, hxv, hxw, hyv, hyw, hind⟩
  obtain ⟨W, hW⟩ := h.isTree.connected.exists_walk_length_eq_dist v w
  have hpos := h.isTree.connected.pos_dist_of_ne hne
  have hfix : ∀ g : O, g • v = v → g • w = w → ∀ i ≤ W.length, g • W.getVert i = W.getVert i :=
    fun g h1 h2 i hi => h.smul_eq_of_between (dist_getVert h.isTree W hW hi).2 h1 h2
  -- no interior vertex is rigid
  have hint : ∀ i, 0 < i → i < W.length → W.getVert i ∈ small := fun i h0 hi => by
    by_contra hns
    have hadj1 : T.Adj (W.getVert i) (W.getVert (i - 1)) := by
      simpa [show i - 1 + 1 = i by omega] using (W.adj_getVert_succ (i := i - 1) (by omega)).symm
    have hne' : W.getVert (i - 1) ≠ W.getVert (i + 1) := fun e => by
      have e' := congrArg (T.dist v) e
      rw [(dist_getVert h.isTree W hW (i := i - 1) (by omega)).1,
        (dist_getVert h.isTree W hW (i := i + 1) (by omega)).1] at e'
      omega
    obtain ⟨n, hn, j, ej⟩ := h.star _ hns hadj1 (W.adj_getVert_succ hi) hne' x hx
      (hfix x hxv hxw _ (by omega)) (hfix x hxv hxw _ (by omega)) (hfix x hxv hxw _ (by omega))
    obtain ⟨m, hm, k, ek⟩ := h.star _ hns hadj1 (W.adj_getVert_succ hi) hne' y hy
      (hfix y hyv hyw _ (by omega)) (hfix y hyv hyw _ (by omega)) (hfix y hyv hyw _ (by omega))
    exact h.not_independent hy hn hm ej ek hind
  refine ⟨hv, hw, ?_⟩
  have hlen : W.length = 1 ∨ W.length = 2 := by
    by_contra! hcon
    exact h.notMem_of_adj (hint 1 one_pos (by omega)) (W.adj_getVert_succ (i := 1) (by omega))
      (hint 2 two_pos (by omega))
  rcases hlen with hl | hl
  · exact Or.inl (Walk.adj_of_length_eq_one hl)
  · refine Or.inr ⟨hne, W.getVert 1, hint 1 one_pos (by omega), ?_, ?_⟩
    · simpa using (W.adj_getVert_succ (i := 0) (by omega)).symm
    · simpa [← hl] using W.adj_getVert_succ (i := 1) (by omega)

/-- Neighbours are exchanged by some element exactly when they are not adjacent. -/
theorem exists_swap_iff {v w : V} (hvw : Neighbours T small v w) :
    (∃ g : O, g • v = w ∧ g • w = v) ↔ ¬ T.Adj v w := by
  refine ⟨fun ⟨g, h1, h2⟩ hadj => h.noInversion g hadj h1 h2, fun hadj => ?_⟩
  obtain ⟨-, -, hadj' | ⟨hne, s, hs, hsv, hsw⟩⟩ := hvw
  · exact absurd hadj' hadj
  obtain ⟨a, b, -, -, hab, hiff, g, hgs, hga⟩ := h.small_nbrs s hs
  have hgb : g • b = a := by
    have hb := (hiff (g • b)).1 (hgs ▸ h.preservesAdj g ((hiff b).2 (Or.inr rfl)))
    refine hb.resolve_right fun e => hab (MulAction.injective g (hga.trans e.symm))
  rcases (hiff v).1 hsv with rfl | rfl <;> rcases (hiff w).1 hsw with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨g, hga, hgb⟩
  · exact ⟨g, hgb, hga⟩
  · exact absurd rfl hne

/-- Two small vertices beside the same two vertices are equal. -/
theorem small_eq {s s' v w : V} (hne : v ≠ w) (hsv : T.Adj s v) (hsw : T.Adj s w)
    (hsv' : T.Adj s' v) (hsw' : T.Adj s' w) : s = s' := by
  have hp : ∀ {r : V} (h1 : T.Adj r v) (h2 : T.Adj r w),
      (Walk.cons h1.symm (Walk.cons h2 Walk.nil)).IsPath := fun h1 h2 => by
    simp [h1.symm.ne, h2.ne, hne]
  have e := (h.isTree.existsUnique_path v w).unique (hp hsv hsw) (hp hsv' hsw')
  simpa using congrArg Walk.snd e

end IsRigidSplitting

end LowDimensionalTopology.Splitting
