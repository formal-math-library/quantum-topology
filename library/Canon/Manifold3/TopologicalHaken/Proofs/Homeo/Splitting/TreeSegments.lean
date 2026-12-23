/-
Segments of trees: stability under moving the ends, centres of bounded sets, and shifts.
-/
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeFold
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential
import Mathlib.Tactic.Linarith

/-!
# Segments of trees

A vertex is between two others when the distances add up.  In a tree such a vertex is on every
walk between them, so it stays between any two vertices that are close to the first two, as long
as it is farther from these.  Hence an automorphism that moves both ends of a long segment by
little shifts its middle along the segment, and a bounded invariant set of vertices has a fixed
centre.

## Main results

* `LowDimensionalTopology.Splitting.between_of_close`: stability of the middle of a segment.
* `LowDimensionalTopology.Splitting.exists_shift`: the shift of a segment.
* `LowDimensionalTopology.Splitting.exists_fixed_of_bounded`: the centre of a bounded invariant set.
-/

open SimpleGraph Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting

variable {V : Type*} {T : SimpleGraph V}

/-- The vertex `y` is between `p` and `q`. -/
def Between (T : SimpleGraph V) (p q y : V) : Prop :=
  T.dist p y + T.dist y q = T.dist p q

/-- A vertex between two others is on every walk between them. -/
theorem Between.mem_support (hT : T.IsTree) {p q y : V} (h : Between T p q y) (W : T.Walk p q) :
    y ∈ W.support := by
  classical
  obtain ⟨a, ha⟩ := hT.connected.exists_walk_length_eq_dist p y
  obtain ⟨b, hb⟩ := hT.connected.exists_walk_length_eq_dist y q
  have hab : (a.append b).IsPath :=
    (a.append b).isPath_of_length_eq_dist (by rw [Walk.length_append, ha, hb, h])
  refine W.support_bypass_subset_support ?_
  rw [(hT.existsUnique_path p q).unique W.bypass_isPath hab, Walk.mem_support_append_iff]
  exact Or.inl a.end_mem_support

/-- A vertex on a shortest walk is between its ends, at the distance of its index. -/
theorem dist_getVert {p q : V} (hT : T.IsTree) (W : T.Walk p q) (hW : W.length = T.dist p q)
    {i : ℕ} (hi : i ≤ W.length) :
    T.dist p (W.getVert i) = i ∧ Between T p q (W.getVert i) := by
  have h1 : T.dist p (W.getVert i) ≤ i := (dist_le (W.take i)).trans (by simp)
  have h2 : T.dist (W.getVert i) q ≤ W.length - i := (dist_le (W.drop i)).trans (by simp)
  have h3 := hT.connected.dist_triangle (u := p) (v := W.getVert i) (w := q)
  unfold Between
  omega

/-- There is a vertex between two others at every smaller distance from the first. -/
theorem exists_between (hT : T.IsTree) (p q : V) {i : ℕ} (hi : i ≤ T.dist p q) :
    ∃ y, Between T p q y ∧ T.dist p y = i := by
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist p q
  exact ⟨_, (dist_getVert hT W hW (hW ▸ hi)).2, (dist_getVert hT W hW (hW ▸ hi)).1⟩

/-- The vertices between two others are known by their distance from the first. -/
theorem Between.eq_of_dist_eq (hT : T.IsTree) {p q y z : V} (hy : Between T p q y)
    (hz : Between T p q z) (h : T.dist p y = T.dist p z) : y = z := by
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist p q
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (hy.mem_support hT W)
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 (hz.mem_support hT W)
  rw [(dist_getVert hT W hW hi).1, (dist_getVert hT W hW hj).1] at h
  rw [h]

/-- Two vertices between the same two are as far apart as their distances from the first. -/
theorem Between.dist_eq (hT : T.IsTree) {p q y z : V} (hy : Between T p q y)
    (hz : Between T p q z) (h : T.dist p y ≤ T.dist p z) :
    T.dist y z = T.dist p z - T.dist p y := by
  obtain ⟨x, hx, hxd⟩ := exists_between hT p z h
  have h1 : Between T p q x := by
    have := hT.connected.dist_triangle (u := p) (v := x) (w := q)
    have := hT.connected.dist_triangle (u := x) (v := z) (w := q)
    unfold Between at hx hz ⊢
    omega
  obtain rfl := h1.eq_of_dist_eq hT hy hxd
  unfold Between at hx
  omega

/-- Betweenness is symmetric in the ends. -/
theorem Between.symm {p q y : V} (h : Between T p q y) : Between T q p y := by
  unfold Between at h ⊢
  rw [dist_comm (u := q), dist_comm (v := p), add_comm, dist_comm (u := q) (v := p)]
  exact h

/-- A vertex on the middle of a segment is on every segment with near ends. -/
theorem between_of_close (hT : T.IsTree) {p q p' q' y : V} (h : Between T p q y)
    (hp : T.dist p p' < T.dist p y) (hq : T.dist q q' < T.dist q y) : Between T p' q' y := by
  classical
  obtain ⟨a, ha⟩ := hT.connected.exists_walk_length_eq_dist p p'
  obtain ⟨b, hb⟩ := hT.connected.exists_walk_length_eq_dist q' q
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist p' q'
  have hy := h.mem_support hT ((a.append W).append b)
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hy
  rcases hy with (hy | hy) | hy
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy
    rw [(dist_getVert hT a ha hi).1] at hp
    omega
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy
    exact (dist_getVert hT W hW hi).2
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy
    have h1 : T.dist (b.getVert i) q ≤ b.length - i := (dist_le (b.drop i)).trans (by simp)
    rw [dist_comm (u := q) (v := b.getVert i)] at hq
    rw [dist_comm (u := q)] at hq
    omega

variable {G : Type*} [Group G] [MulAction G V]

/-- The action keeps betweenness. -/
theorem Between.smul (hT : T.IsTree) (hadj : PreservesAdj G T) (g : G) {p q y : V}
    (h : Between T p q y) : Between T (g • p) (g • q) (g • y) := by
  unfold Between
  rw [Canon.TreePotential.dist_smul hT hadj, Canon.TreePotential.dist_smul hT hadj,
    Canon.TreePotential.dist_smul hT hadj]
  exact h

/-- **A shift.**  An element that moves both ends of a segment by at most `D` moves the vertex at
distance `i` to the one at distance `i + σ`, for `i` farther than `D` from both ends. -/
theorem exists_shift (hT : T.IsTree) (hadj : PreservesAdj G T) (g : G) {p q : V} {D : ℕ}
    (hp : T.dist p (g • p) ≤ D) (hq : T.dist q (g • q) ≤ D) (hL : 6 * D + 4 ≤ T.dist p q) :
    ∃ σ : ℤ, σ.natAbs ≤ D ∧ ∀ y, Between T p q y → D < T.dist p y → D < T.dist y q →
      Between T p q (g • y) ∧ (T.dist p (g • y) : ℤ) = T.dist p y + σ := by
  have hdist := fun x y => Canon.TreePotential.dist_smul hT hadj g x y
  have hmem : ∀ y, Between T p q y → D < T.dist p y → D < T.dist y q →
      Between T p q (g • y) ∧ T.dist p (g • y) ≤ T.dist p y + D ∧
        T.dist p y ≤ T.dist p (g • y) + D := fun y hy h1 h2 => by
    have h3 := hT.connected.dist_triangle (u := p) (v := g • p) (w := g • y)
    have h4 := hT.connected.dist_triangle (u := g • p) (v := p) (w := g • y)
    have e : T.dist (g • p) (g • y) = T.dist p y := hdist p y
    have e' : T.dist (g • q) (g • y) = T.dist q y := hdist q y
    have c := dist_comm (G := T) (u := g • p) (v := p)
    have c' := dist_comm (G := T) (u := g • q) (v := q)
    have c'' := dist_comm (G := T) (u := q) (v := y)
    refine ⟨between_of_close hT (hy.smul hT hadj g) ?_ ?_, by omega, by omega⟩ <;> omega
  -- the sign is fixed by a reference far away
  have key : ∀ y z, Between T p q y → Between T p q z → D < T.dist p y → D < T.dist z q →
      T.dist p y + 2 * D < T.dist p z →
      (T.dist p (g • z) : ℤ) - T.dist p z = T.dist p (g • y) - T.dist p y :=
        fun y z hy hz h1 h2 h3 => by
    have hyz := hy.dist_eq hT hz (by omega)
    unfold Between at hy hz
    have hy' := hmem y (by unfold Between; exact hy) h1 (by omega)
    have hz' := hmem z (by unfold Between; exact hz) (by omega) h2
    have h4 := hy'.1.dist_eq hT hz'.1 (by omega)
    rw [hdist] at h4
    omega
  obtain ⟨a, ha, had⟩ := exists_between hT p q (i := D + 1) (by omega)
  obtain ⟨b, hb, hbd⟩ := exists_between hT p q (i := T.dist p q - (D + 1)) (by omega)
  have ha' : D < T.dist p a := by omega
  have hb' : D < T.dist b q := by unfold Between at hb; omega
  have hab := key a b ha hb ha' hb' (by omega)
  have haq : D < T.dist a q := by unfold Between at ha; omega
  refine ⟨(T.dist p (g • a) : ℤ) - T.dist p a, ?_, fun y hy h1 h2 => ⟨(hmem y hy h1 h2).1, ?_⟩⟩
  · have := hmem a ha ha' haq
    omega
  · by_cases hm : T.dist p a + 2 * D < T.dist p y
    · have := key a y ha hy ha' h2 hm
      omega
    · have := key y b hy hb h1 hb' (by omega)
      omega

/-- **The centre of a bounded invariant set** of vertices is fixed. -/
theorem exists_fixed_of_bounded (hT : T.IsTree) (hadj : PreservesAdj G T)
    (hinv : NoInversion G T) {S : Set V} (hne : S.Nonempty) {B : ℕ}
    (hB : ∀ x ∈ S, ∀ y ∈ S, T.dist x y ≤ B) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    ∃ v : V, ∀ g : G, g • v = v := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  have hex : ∃ R x, ∀ s ∈ S, T.dist x s ≤ R := ⟨B, s₀, hB s₀ hs₀⟩
  obtain ⟨R, hR, hmin⟩ : ∃ R, (∃ x, ∀ s ∈ S, T.dist x s ≤ R) ∧
      ∀ R' < R, ¬ ∃ x, ∀ s ∈ S, T.dist x s ≤ R' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun R' h => Nat.find_min hex h⟩
  -- two centres are equal or adjacent
  have hclose : ∀ x y, (∀ s ∈ S, T.dist x s ≤ R) → (∀ s ∈ S, T.dist y s ≤ R) →
      T.dist x y ≤ 1 := fun x y hx hy => by
    by_contra hlt
    obtain ⟨z, hz, hzd⟩ := exists_between hT x y (i := 1) (by omega)
    have hR0 : 0 < R := by
      by_contra hR0
      have := hx s₀ hs₀
      have := hy s₀ hs₀
      have := hT.connected.dist_triangle (u := x) (v := s₀) (w := y)
      have := dist_comm (G := T) (u := y) (v := s₀)
      omega
    refine hmin (R - 1) (by omega) ⟨z, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := hT.connected.exists_walk_length_eq_dist x s
    obtain ⟨b, hb⟩ := hT.connected.exists_walk_length_eq_dist s y
    have hmem := hz.mem_support hT (a.append b)
    have := hx s hs
    have := hy s hs
    have hzy : 1 ≤ T.dist z y := by unfold Between at hz; omega
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with hm | hm
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hm
      have h := dist_getVert hT a ha hi
      have := h.2
      unfold Between at this
      omega
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hm
      have h := dist_getVert hT b hb hi
      have h' := h.2
      unfold Between at h'
      have := dist_comm (G := T) (u := s) (v := y)
      have := dist_comm (G := T) (u := s) (v := b.getVert i)
      omega
  obtain ⟨x, hx⟩ := hR
  have himg : ∀ (g : G) (y : V), (∀ s ∈ S, T.dist y s ≤ R) → ∀ s ∈ S, T.dist (g • y) s ≤ R :=
    fun g y hy s hs => by
      rw [← smul_inv_smul g s, Canon.TreePotential.dist_smul hT hadj]
      exact hy _ (hS g⁻¹ s hs)
  refine ⟨x, fun g => by_contra fun hne' => ?_⟩
  have hadj' : T.Adj x (g • x) := dist_eq_one_iff_adj.1 <| by
    have := hclose x _ hx (himg g x hx)
    have := hT.connected.pos_dist_of_ne (Ne.symm hne')
    omega
  have h2 := himg g _ (himg g x hx)
  by_cases he : g • g • x = x
  · exact hinv g hadj' rfl he
  · have hadj'' : T.Adj x (g • g • x) := dist_eq_one_iff_adj.1 <| by
      have := hclose x _ hx h2
      have := hT.connected.pos_dist_of_ne (Ne.symm he)
      omega
    -- a triangle in a tree
    have h3 := hadj g hadj'
    have hp : (Walk.cons hadj' (Walk.cons h3 Walk.nil)).IsPath := by
      simp [hadj'.ne, h3.ne, hadj''.ne]
    have := (hT.existsUnique_path x (g • g • x)).unique hp
      (show (Walk.cons hadj'' Walk.nil).IsPath by simp [hadj''.ne])
    simpa using congrArg Walk.length this

end LowDimensionalTopology.Splitting
