import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potentials of a weighted family of vertices of a tree

An oriented edge of a tree has a potential at a finite weighted family of vertices: the mean of
the distances from the initial end, counted negatively on that end's side. At most one edge has a
potential strictly between `0` and `1`, and when no edge takes a chosen threshold value exactly
one vertex lies on the favoured side of all edges.
-/

noncomputable section

open Finset

namespace Canon.TreePotential

variable {V : Type*} {T : SimpleGraph V}

/-- `z` lies nearer to `u` than to its neighbour `v`. -/
def OnSide (T : SimpleGraph V) (u v z : V) : Prop :=
  T.dist z v = T.dist z u + 1

/-- Every vertex is on one side of an edge. -/
theorem onSide_or (hT : T.IsTree) {u v : V} (h : T.Adj u v) (z : V) :
    OnSide T u v z ∨ OnSide T v u z :=
  (hT.dist_eq_dist_add_one_of_adj z h).symm

/-- No vertex is on both sides of an edge. -/
theorem not_onSide_symm {u v z : V} (h : OnSide T u v z) : ¬ OnSide T v u z := fun h' => by
  simp only [OnSide] at h h'
  omega

/-- An end of an edge is on its own side. -/
theorem onSide_self {u v : V} (h : T.Adj u v) : OnSide T u v u := by
  simp [OnSide, SimpleGraph.dist_eq_one_iff_adj.2 h]

/-- Being nearer to `u` is the same as lying on the side of `u` of the edge. -/
theorem onSide_iff_mem_half (hT : T.IsTree) {u v z : V} (h : T.Adj u v) :
    OnSide T u v z ↔ z ∈ TreeSplitting.half T u v := by
  have key : ∀ {u v : V}, T.Adj u v → OnSide T u v z → z ∈ TreeSplitting.half T u v := by
    intro u v _ hz
    obtain ⟨p, hlen⟩ := (hT.1.preconnected z u).exists_walk_length_eq_dist
    refine TreeSplitting.walk_mem_half p.reverse ?_ (TreeSplitting.self_mem_half _ _)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    intro hmem
    classical
    have h1 := SimpleGraph.dist_le (p.takeUntil _ hmem)
    have h2 := p.length_takeUntil_le_length hmem
    simp only [OnSide] at hz
    omega
  exact ⟨key h, fun hz => (onSide_or hT h z).resolve_right
    fun hz' => TreeSplitting.notMem_half_symm hT h hz (key h.symm hz')⟩

/-- Both ends of another edge lie on the same side of an edge. -/
theorem onSide_of_adj (hT : T.IsTree) {u v x y : V} (h : T.Adj u v) (hxy : T.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) (hx : OnSide T u v x) : OnSide T u v y :=
  (onSide_iff_mem_half hT h).2
    (TreeSplitting.half_step ((onSide_iff_mem_half hT h).1 hx) hxy hne)

/-- Every walk between two vertices on different sides of an edge passes through its ends. -/
theorem mem_support_of_onSide (hT : T.IsTree) {u v z y : V} (h : T.Adj u v)
    (hz : OnSide T u v z) (hy : OnSide T v u y) (p : T.Walk z y) :
    u ∈ p.support ∧ v ∈ p.support := by
  have hz' := (onSide_iff_mem_half hT h).1 hz
  have hy' := (onSide_iff_mem_half hT h.symm).1 hy
  constructor <;> by_contra hn
  · exact TreeSplitting.notMem_half_symm hT h hz'
      (TreeSplitting.walk_mem_half p.reverse (by simpa using hn) hy')
  · exact TreeSplitting.notMem_half_symm hT h (TreeSplitting.walk_mem_half p hn hz') hy'

/-- Between vertices on different sides of an edge the distance adds up at each of its ends. -/
theorem dist_eq_add (hT : T.IsTree) {u v z y : V} (h : T.Adj u v) (hz : OnSide T u v z)
    (hy : OnSide T v u y) : T.dist z y = T.dist z u + T.dist u y := by
  refine le_antisymm hT.1.dist_triangle ?_
  obtain ⟨p, hlen⟩ := (hT.1.preconnected z y).exists_walk_length_eq_dist
  classical
  have hu := (mem_support_of_onSide hT h hz hy p).1
  have h1 := SimpleGraph.dist_le (p.takeUntil u hu)
  have h2 := SimpleGraph.dist_le (p.dropUntil u hu)
  have h3 := congrArg SimpleGraph.Walk.length (p.take_spec hu)
  rw [SimpleGraph.Walk.length_append] at h3
  omega

/-- The edge `u' v'` lies on the side of `v` of the edge `uv` and points away from it. -/
def Away (T : SimpleGraph V) (u v u' v' : V) : Prop :=
  OnSide T v u u' ∧ OnSide T v u v' ∧ OnSide T u' v' u

/-- Two different edges have orientations in which one points away from the other. -/
theorem exists_away (hT : T.IsTree) {u v u' v' : V} (h : T.Adj u v) (h' : T.Adj u' v')
    (hne : s(u', v') ≠ s(u, v)) :
    ∃ a b a' b' : V, s(a, b) = s(u, v) ∧ s(a', b') = s(u', v') ∧ Away T a b a' b' := by
  obtain ⟨a, b, hab, hb⟩ : ∃ a b, s(a, b) = s(u, v) ∧ OnSide T b a u' :=
    (onSide_or hT h u').elim (fun hs => ⟨v, u, Sym2.eq_swap, hs⟩) (fun hs => ⟨u, v, rfl, hs⟩)
  have hadj : T.Adj b a := by
    have : s(a, b) ∈ T.edgeSet := hab ▸ h
    exact SimpleGraph.Adj.symm this
  have hb' : OnSide T b a v' := onSide_of_adj hT hadj h'
    (by rwa [Sym2.eq_swap (a := b), hab]) hb
  rcases onSide_or hT h' a with hs | hs
  · exact ⟨a, b, u', v', hab, rfl, hb, hb', hs⟩
  · exact ⟨a, b, v', u', hab, Sym2.eq_swap, hb', hb, hs⟩

open Classical in
/-- The distance from `u`, counted negatively on the side of `u`. -/
def signedDist (T : SimpleGraph V) (u v z : V) : ℝ :=
  if OnSide T u v z then -(T.dist z u : ℝ) else T.dist z u

/-- The signed distance on the first side. -/
theorem signedDist_of_onSide {u v z : V} (h : OnSide T u v z) :
    signedDist T u v z = -(T.dist z u : ℝ) := by
  simp [signedDist, h]

/-- The signed distance on the second side. -/
theorem signedDist_of_onSide_right {u v z : V} (h : OnSide T v u z) :
    signedDist T u v z = T.dist z v + 1 := by
  rw [signedDist, if_neg (not_onSide_symm h), h]
  push_cast
  rfl

/-- The signed distance is at most zero on the first side. -/
theorem signedDist_nonpos {u v z : V} (h : OnSide T u v z) : signedDist T u v z ≤ 0 := by
  simp [signedDist_of_onSide h]

/-- The signed distance is at least one on the second side. -/
theorem one_le_signedDist {u v z : V} (h : OnSide T v u z) : 1 ≤ signedDist T u v z := by
  simp [signedDist_of_onSide_right h]

/-- Turning the edge round replaces the signed distance by one minus it. -/
theorem signedDist_symm (hT : T.IsTree) {u v : V} (h : T.Adj u v) (z : V) :
    signedDist T v u z = 1 - signedDist T u v z := by
  rcases onSide_or hT h z with hs | hs
  · rw [signedDist_of_onSide_right hs, signedDist_of_onSide hs]
    ring
  · rw [signedDist_of_onSide hs, signedDist_of_onSide_right hs]
    ring

/-- An edge that points away has a signed distance smaller by at least the gap. -/
theorem signedDist_away (hT : T.IsTree) {u v u' v' : V} (h : T.Adj u v) (h' : T.Adj u' v')
    (ha : Away T u v u' v') (z : V) :
    signedDist T u' v' z ≤ signedDist T u v z - T.dist u u' := by
  obtain ⟨hu', hv', hu⟩ := ha
  rcases onSide_or hT h z with hs | hs
  · rcases onSide_or hT h' z with hs' | hs'
    · rw [signedDist_of_onSide hs, signedDist_of_onSide hs', dist_eq_add hT h hs hu']
      push_cast
      linarith
    · exfalso
      have h1 := dist_eq_add hT h hs hu'
      have h2 := dist_eq_add hT h hs hv'
      simp only [OnSide] at hs' hu
      omega
  · have hvu : signedDist T u v z = T.dist z u := by
      simp [signedDist, not_onSide_symm hs]
    rw [hvu]
    rcases onSide_or hT h' z with hs' | hs'
    · rw [signedDist_of_onSide hs']
      have h1 : T.dist u u' ≤ T.dist u z + T.dist z u' := hT.1.dist_triangle
      have h2 : (T.dist u u' : ℝ) ≤ T.dist z u + T.dist z u' := by
        rw [SimpleGraph.dist_comm (u := z) (v := u)]
        exact_mod_cast h1
      linarith
    · have h1 := dist_eq_add hT h'.symm hs' hu
      have h2 : T.dist v' u = T.dist u u' + 1 := by
        rw [SimpleGraph.dist_comm]
        exact hu
      rw [signedDist_of_onSide_right hs', h1, h2]
      push_cast
      linarith

/-- An edge pointing away starts at distance at least one. -/
theorem one_le_dist_of_away {u v u' v' : V} (ha : Away T u v u' v') : 1 ≤ T.dist u u' := by
  have h : T.dist u' u = T.dist u' v + 1 := ha.1
  rw [SimpleGraph.dist_comm, h]
  omega

section Potential

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → V}

/-- The mean signed distance of a weighted family of vertices from an oriented edge. -/
def potential (T : SimpleGraph V) (w : ι → ℝ) (z : ι → V) (u v : V) : ℝ :=
  ∑ i, w i * signedDist T u v (z i)

/-- Only the vertices of non-zero weight count. -/
theorem potential_congr {z' : ι → V} (h : ∀ i, w i ≠ 0 → z i = z' i) (u v : V) :
    potential T w z u v = potential T w z' u v := by
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (w i) 0 with hi | hi
  · simp [hi]
  · rw [h i hi]

/-- Turning the edge round replaces the potential by one minus it. -/
theorem potential_symm (hT : T.IsTree) (h1 : ∑ i, w i = 1) {u v : V} (h : T.Adj u v) :
    potential T w z v u = 1 - potential T w z u v := by
  simp only [potential, signedDist_symm hT h, mul_sub, mul_one, sum_sub_distrib, h1]

/-- The potential of an edge pointing away is lower, at least by the distance. -/
theorem potential_away (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {u v u' v' : V}
    (h : T.Adj u v) (h' : T.Adj u' v') (ha : Away T u v u' v') :
    potential T w z u' v' ≤ potential T w z u v - T.dist u u' := by
  calc potential T w z u' v' ≤ ∑ i, w i * (signedDist T u v (z i) - T.dist u u') :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (signedDist_away hT h h' ha _) (h0 i)
    _ = potential T w z u v - T.dist u u' := by
        simp only [potential, mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]

/-- The potential of an edge pointing away is lower by at least one. -/
theorem potential_away_lt (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {u v u' v' : V}
    (h : T.Adj u v) (h' : T.Adj u' v') (ha : Away T u v u' v') :
    potential T w z u' v' ≤ potential T w z u v - 1 := by
  have := potential_away (z := z) hT h0 h1 h h' ha
  have hD : (1 : ℝ) ≤ T.dist u u' := by exact_mod_cast one_le_dist_of_away ha
  linarith

/-- At most one edge has a potential strictly between `0` and `1`. -/
theorem edge_eq_of_potential_mem (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {u v u' v' : V} (h : T.Adj u v) (h' : T.Adj u' v')
    (hg : potential T w z u v ∈ Set.Ioo 0 1) (hg' : potential T w z u' v' ∈ Set.Ioo 0 1) :
    s(u', v') = s(u, v) := by
  by_contra hne
  obtain ⟨a, b, a', b', hab, hab', ha⟩ := exists_away hT h h' hne
  have flip : ∀ {u v a b : V}, T.Adj u v → s(a, b) = s(u, v) →
      potential T w z u v ∈ Set.Ioo (0 : ℝ) 1 →
      T.Adj a b ∧ potential T w z a b ∈ Set.Ioo (0 : ℝ) 1 := by
    intro u v a b h hab hg
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, hg⟩
    · refine ⟨h.symm, ?_⟩
      rw [potential_symm hT h1 h]
      constructor <;> linarith [hg.1, hg.2]
  obtain ⟨hA, hgA⟩ := flip h hab hg
  obtain ⟨hA', hgA'⟩ := flip h' hab' hg'
  linarith [potential_away_lt (z := z) hT h0 h1 hA hA' ha, hgA.2, hgA'.1]

/-- The potential is at most zero when all labels are on the first side. -/
theorem potential_nonpos_of_onSide (h0 : ∀ i, 0 ≤ w i) {u v : V}
    (h : ∀ i, w i ≠ 0 → OnSide T u v (z i)) : potential T w z u v ≤ 0 :=
  sum_nonpos fun i _ => by
    rcases eq_or_ne (w i) 0 with hi | hi
    · simp [hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 i) (signedDist_nonpos (h i hi))

/-- The potential is at least one when all labels are on the second side. -/
theorem one_le_potential_of_onSide (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {u v : V}
    (h : ∀ i, w i ≠ 0 → OnSide T v u (z i)) : 1 ≤ potential T w z u v := by
  rw [← h1]
  refine sum_le_sum fun i _ => ?_
  rcases eq_or_ne (w i) 0 with hi | hi
  · simp [hi]
  · exact le_mul_of_one_le_right (h0 i) (one_le_signedDist (h i hi))

/-- The oriented edges that separate two of the vertices are finite in number. -/
theorem finite_separating (hT : T.IsTree) (z : ι → V) :
    {e : V × V |
      T.Adj e.1 e.2 ∧ ∃ i j, OnSide T e.1 e.2 (z i) ∧ OnSide T e.2 e.1 (z j)}.Finite := by
  classical
  let p : ∀ i j, T.Walk (z i) (z j) := fun i j => (hT.1.preconnected (z i) (z j)).some
  let N : Set V := ⋃ i, ⋃ j, {x | x ∈ (p i j).support}
  have hN : N.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => List.finite_toSet _
  refine (hN.prod hN).subset ?_
  rintro ⟨u, v⟩ ⟨h, i, j, hi, hj⟩
  obtain ⟨hu, hv⟩ := mem_support_of_onSide hT h hi hj (p i j)
  exact ⟨Set.mem_iUnion₂.2 ⟨i, j, hu⟩, Set.mem_iUnion₂.2 ⟨i, j, hv⟩⟩

variable {thr : V → V → ℝ}

/-- A vertex that every edge at it favours, for the thresholds `thr`. -/
def IsSink (T : SimpleGraph V) (w : ι → ℝ) (z : ι → V) (thr : V → V → ℝ) (c : V) : Prop :=
  ∀ x, T.Adj c x → thr x c < potential T w z x c

/-- If no potential takes its threshold, some vertex is favoured by all edges at it. -/
theorem exists_isSink (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v)
    (hne : ∀ u v, T.Adj u v → potential T w z u v ≠ thr u v) : ∃ c, IsSink T w z thr c := by
  classical
  have := hT.1.nonempty
  obtain ⟨r⟩ := this
  let P : V → Prop := fun c =>
    c = r ∨ ∃ x, T.Adj x c ∧ OnSide T x c r ∧ thr x c < potential T w z x c
  have hbound : ∀ c, P c → T.dist r c ≤ univ.sup fun i => T.dist r (z i) := by
    rintro c (rfl | ⟨x, hxc, hr, hg⟩)
    · simp
    obtain ⟨i, -, hi⟩ : ∃ i, w i ≠ 0 ∧ OnSide T c x (z i) := by
      by_contra hall
      push Not at hall
      linarith [(hthr x c hxc).1, potential_nonpos_of_onSide (z := z) h0
        fun i hi => (onSide_or hT hxc (z i)).resolve_right (hall i hi)]
    refine le_trans ?_ (le_sup (f := fun i => T.dist r (z i)) (mem_univ i))
    have h2 := dist_eq_add hT hxc hr hi
    simp only [OnSide] at hr hi
    have h3 : T.dist x (z i) = T.dist (z i) x := SimpleGraph.dist_comm
    omega
  have hne' : {n | ∃ c, P c ∧ T.dist r c = n}.Nonempty := ⟨0, r, Or.inl rfl, by simp⟩
  have hbdd : BddAbove {n | ∃ c, P c ∧ T.dist r c = n} :=
    ⟨_, fun n ⟨c, hc, hn⟩ => hn ▸ hbound c hc⟩
  obtain ⟨c, hc, hmax⟩ := Nat.sSup_mem hne' hbdd
  refine ⟨c, fun x hcx => ?_⟩
  by_contra hno
  have hfav : thr c x < potential T w z c x := by
    rcases lt_or_gt_of_ne (hne x c hcx.symm) with hlt | hlt
    · rw [potential_symm hT h1 hcx.symm, (hthr x c hcx.symm).2]
      linarith
    · exact absurd hlt hno
  rcases onSide_or hT hcx r with hs | hs
  · have hle : T.dist r x ≤ sSup {n | ∃ c, P c ∧ T.dist r c = n} :=
      le_csSup hbdd ⟨x, Or.inr ⟨c, hcx, hs, hfav⟩, rfl⟩
    simp only [OnSide] at hs
    omega
  · rcases hc with rfl | ⟨x', hx', hr', hg'⟩
    · exact not_onSide_symm hs (onSide_self hcx)
    obtain rfl : x' = x := by
      by_contra hxx
      have hx2 : OnSide T c x x' := by
        refine onSide_of_adj hT hcx hx'.symm (fun he => ?_) (onSide_self hcx)
        rcases Sym2.eq_iff.1 he with ⟨-, he⟩ | ⟨he, -⟩
        · exact hxx he
        · exact hcx.ne he
      have h2 := dist_eq_add hT hcx.symm hs hx2
      have h4 : T.dist x x' = T.dist x' x := SimpleGraph.dist_comm
      simp only [OnSide] at hs hr' hx2
      omega
    exact hno hg'

/-- There is at most one vertex that is favoured by all edges at it. -/
theorem isSink_unique (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {c c' : V}
    (hc : IsSink T w z thr c) (hc' : IsSink T w z thr c') : c = c' := by
  by_contra hne
  obtain ⟨p, hp⟩ := (hT.1.preconnected c c').exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hT.1.preconnected c' c).exists_walk_length_eq_dist
  obtain ⟨x, hcx, p', rfl⟩ := SimpleGraph.Walk.not_nil_iff.1
    (SimpleGraph.Walk.not_nil_of_ne (p := p) hne)
  obtain ⟨x', hcx', q', rfl⟩ := SimpleGraph.Walk.not_nil_iff.1
    (SimpleGraph.Walk.not_nil_of_ne (p := q) (Ne.symm hne))
  simp only [SimpleGraph.Walk.length_cons] at hp hq
  have hcc : T.dist c c' = T.dist c' c := SimpleGraph.dist_comm
  have hs : OnSide T x c c' := by
    refine (onSide_or hT hcx c').resolve_left fun h => ?_
    have h2 := SimpleGraph.dist_le p'
    have h3 : T.dist x c' = T.dist c' x := SimpleGraph.dist_comm
    simp only [OnSide] at h
    omega
  have hs' : OnSide T x' c' c := by
    refine (onSide_or hT hcx' c).resolve_left fun h => ?_
    have h2 := SimpleGraph.dist_le q'
    have h3 : T.dist x' c = T.dist c x' := SimpleGraph.dist_comm
    simp only [OnSide] at h
    omega
  have g1 := hc x hcx
  rw [potential_symm hT h1 hcx, (hthr c x hcx).2] at g1
  have g2 := hc' x' hcx'
  by_cases he : s(c', x') = s(c, x)
  · rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨rfl, rfl⟩
    · exact hne h.symm
    · linarith
  have ha : Away T c x x' c' := ⟨onSide_of_adj hT hcx.symm hcx'
    (by rwa [Sym2.eq_swap (a := x)]) hs, hs, hs'⟩
  have := potential_away_lt (z := z) hT h0 h1 hcx hcx'.symm ha
  have h5 := (hthr x c hcx.symm).1
  linarith [(hthr c x hcx).2, (hthr x' c' hcx'.symm).1]

/-- When all vertices of non-zero weight are one vertex, that vertex is the sink. -/
theorem isSink_of_forall_eq (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {c : V}
    (hz : ∀ i, w i ≠ 0 → z i = c) : IsSink T w z thr c := fun x hx => by
  have h := one_le_potential_of_onSide (T := T) (z := z) (u := x) (v := c) h0 h1 fun i hi =>
    (hz i hi).symm ▸ onSide_self hx
  linarith [(hthr c x hx).1, (hthr c x hx).2]

/-- When all vertices of non-zero weight are ends of one edge, the second end is the sink if the
potential of the edge passes the threshold. -/
theorem isSink_of_ends (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {a b : V} (hab : T.Adj a b)
    (hz : ∀ i, w i ≠ 0 → z i = a ∨ z i = b) (hlt : thr a b < potential T w z a b) :
    IsSink T w z thr b := fun x hx => by
  rcases eq_or_ne x a with rfl | hne
  · exact hlt
  have ha : OnSide T b x a := by
    refine onSide_of_adj hT hx hab.symm (fun he => ?_) (onSide_self hx)
    rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨-, h⟩
    exacts [hne h.symm, hab.ne h]
  have h := one_le_potential_of_onSide (T := T) (z := z) (u := x) (v := b) h0 h1 fun i hi =>
    (hz i hi).elim (fun e => e.symm ▸ ha) fun e => e.symm ▸ onSide_self hx
  linarith [(hthr b x hx).1, (hthr b x hx).2]

/-- When all vertices of non-zero weight are ends of one edge, only that edge has a potential
strictly between `0` and `1`. -/
theorem edge_eq_of_ends (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {u v a b : V} (h : T.Adj u v) (hab : T.Adj a b)
    (hz : ∀ i, w i ≠ 0 → z i = a ∨ z i = b) (hg : potential T w z u v ∈ Set.Ioo 0 1) :
    s(u, v) = s(a, b) := by
  by_contra hne
  rcases onSide_or hT h a with hs | hs
  · have hb := onSide_of_adj hT h hab (fun he => hne he.symm) hs
    linarith [hg.1, potential_nonpos_of_onSide (z := z) h0 fun i hi =>
      (hz i hi).elim (fun e => e.symm ▸ hs) fun e => e.symm ▸ hb]
  · have hb := onSide_of_adj hT h.symm hab (fun he => hne (he.trans Sym2.eq_swap).symm) hs
    linarith [hg.2, one_le_potential_of_onSide (z := z) h0 h1 fun i hi =>
      (hz i hi).elim (fun e => e.symm ▸ hs) fun e => e.symm ▸ hb]

end Potential

section Action

variable {G : Type*} [Group G] [MulAction G V]

/-- An action by automorphisms of the tree keeps distances. -/
theorem dist_smul (hT : T.IsTree) (hadj : TreeSplitting.PreservesAdj G T) (g : G) (x y : V) :
    T.dist (g • x) (g • y) = T.dist x y := by
  have key : ∀ (g : G) (x y : V), T.dist (g • x) (g • y) ≤ T.dist x y := by
    intro g x y
    obtain ⟨p, hp⟩ := (hT.1.preconnected x y).exists_walk_length_eq_dist
    have h := SimpleGraph.dist_le (p.map ⟨(g • ·), fun {a b} h => hadj g h⟩)
    rw [SimpleGraph.Walk.length_map, hp] at h
    exact h
  refine le_antisymm (key g x y) ?_
  simpa using key g⁻¹ (g • x) (g • y)

/-- The potentials are equivariant. -/
theorem potential_smul {ι : Type*} [Fintype ι] (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj G T) (g : G) (w : ι → ℝ) (z : ι → V) (u v : V) :
    potential T w (fun i => g • z i) (g • u) (g • v) = potential T w z u v := by
  refine sum_congr rfl fun i _ => ?_
  have h : OnSide T (g • u) (g • v) (g • z i) ↔ OnSide T u v (z i) := by
    simp only [OnSide, dist_smul hT hadj]
  by_cases hs : OnSide T u v (z i) <;> simp [signedDist, h, hs, dist_smul hT hadj]

end Action

end Canon.TreePotential
