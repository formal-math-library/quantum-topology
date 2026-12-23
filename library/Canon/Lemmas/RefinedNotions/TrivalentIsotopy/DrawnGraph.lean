import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Planar graphs are drawn from below

A graph is given by the words of ends round its nodes, counterclockwise, and by an involution that
exchanges the two ends of every edge. It is drawn from below when edges are drawn as minima and the
nodes are put one after the other on neighbouring strands. When every flow on the edges is the
difference of heights on the two sides of the edges, the graph can be drawn in this way.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.IsPaired`: ends that are joined in pairs.
* `RefinedNotions.TrivalentIsotopy.HasHeights`: every flow has heights.
* `RefinedNotions.TrivalentIsotopy.Drawn`: the nodes and the open strands of a graph drawn from below.

## Main results

* `RefinedNotions.TrivalentIsotopy.exists_drawn`: a graph whose flows have heights is drawn from below.
-/

namespace RefinedNotions.TrivalentIsotopy

variable {X ν : Type*} {τ : X → X}

/-- All the ends in some words. -/
def ends (W : Multiset (List X)) : Multiset X :=
  W.bind fun w => w

/-- The ends in the words `W` are joined in pairs: each is there once, with its opposite end. -/
structure IsPaired (τ : X → X) (W : Multiset (List X)) : Prop where
  nodup : (ends W).Nodup
  opposite_mem : ∀ x ∈ ends W, τ x ∈ ends W
  opposite_ne : ∀ x ∈ ends W, τ x ≠ x

/-- The heights `g` go with the flow `z` along a word of ends, from the height `a` on. Before the
end `x` comes the height `g x`, and after it that of the opposite end. -/
def Along (τ : X → X) (z g : X → ℚ) : ℚ → List X → Prop
  | _, [] => True
  | a, x :: l => g x = a ∧ g (τ x) = a - z x ∧ Along τ z g (a - z x) l

/-- **Every flow has heights**: a flow on the edges with sum zero round every word is the difference
of heights on the two sides of the edges. -/
def HasHeights (τ : X → X) (W : Multiset (List X)) : Prop :=
  ∀ z : X → ℚ, (∀ x, z (τ x) = -z x) → (∀ w ∈ W, (w.map z).sum = 0) →
    ∃ g, ∀ w ∈ W, ∃ a, Along τ z g a w

variable {z z' g : X → ℚ} {a : ℚ} {l m : List X} {W W' : Multiset (List X)} {x : X} {A B : List X}

@[simp]
theorem mem_ends : x ∈ ends W ↔ ∃ w ∈ W, x ∈ w := by
  simp [ends]

@[simp]
theorem ends_cons : ends (l ::ₘ W) = (l : Multiset X) + ends W :=
  Multiset.cons_bind _ _ _

@[simp]
theorem ends_zero : ends (0 : Multiset (List X)) = 0 :=
  rfl

theorem ends_add : ends (W + W') = ends W + ends W' :=
  Multiset.add_bind _ _ _

theorem along_append :
    Along τ z g a (l ++ m) ↔ Along τ z g a l ∧ Along τ z g (a - (l.map z).sum) m := by
  induction l generalizing a with
  | nil => simp [Along]
  | cons x l ih => simp [Along, ih, and_assoc, sub_sub]

theorem Along.congr (h : Along τ z g a l) (hz : ∀ x ∈ l, z x = z' x) : Along τ z' g a l := by
  induction l generalizing a with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [hz x (by simp)] at h2 h3
    exact ⟨h1, h2, ih h3 fun y hy => hz y (by simp [hy])⟩

/-- Without flow there is one height. -/
theorem Along.eq_of_forall_eq_zero (h : Along τ z g a l) (hz : ∀ x ∈ l, z x = 0) :
    ∀ x ∈ l, g x = a ∧ g (τ x) = a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [hz x (by simp), sub_zero] at h2 h3
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h1, h2⟩
    · exact ih h3 (fun y hy => hz y (by simp [hy])) y hy

/-- The heights round a word can be read from any end on. -/
theorem exists_along_rotate (h : ∃ a, Along τ z g a (l ++ m)) (h0 : ((l ++ m).map z).sum = 0) :
    ∃ a, Along τ z g a (m ++ l) := by
  obtain ⟨a, h⟩ := h
  rw [along_append] at h
  refine ⟨a - (l.map z).sum, along_append.2 ⟨h.2, ?_⟩⟩
  rw [List.map_append, List.sum_append] at h0
  rw [sub_sub, h0, sub_zero]
  exact h.1

theorem IsPaired.of_le (h : IsPaired τ W) (hW : W' ≤ W) (ho : ∀ x ∈ ends W', τ x ∈ ends W') :
    IsPaired τ W' := by
  have hle : ends W' ≤ ends W := by
    obtain ⟨V, rfl⟩ := Multiset.le_iff_exists_add.1 hW
    rw [ends_add]
    exact Multiset.le_add_right _ _
  exact ⟨Multiset.nodup_of_le hle h.nodup, ho, fun x hx =>
    h.opposite_ne x (Multiset.mem_of_le hle hx)⟩

theorem IsPaired.congr (h : IsPaired τ W) (e : ends W' = ends W) : IsPaired τ W' :=
  ⟨e ▸ h.nodup, e ▸ h.opposite_mem, e ▸ h.opposite_ne⟩

/-- Ends without those of one edge. -/
theorem IsPaired.erase (hτ : τ.Involutive) (h : IsPaired τ W)
    (e : ends W = x ::ₘ τ x ::ₘ ends W') : IsPaired τ W' := by
  have hn := h.nodup
  rw [e, Multiset.nodup_cons, Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  have hy' : ∀ y ∈ ends W', y ∈ ends W := fun y hy =>
    e ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)
  refine ⟨hn.2.2, fun y hy => ?_, fun y hy => h.opposite_ne y (hy' y hy)⟩
  have h1 := h.opposite_mem y (hy' y hy)
  rw [e, Multiset.mem_cons, Multiset.mem_cons] at h1
  rcases h1 with h1 | h1 | h1
  · exact absurd (by rwa [← h1, hτ]) hn.2.1
  · exact absurd (by rwa [← hτ x, ← h1, hτ]) hn.1.2
  · exact h1

/-- A part of a graph that is joined to nothing else has heights. -/
theorem HasHeights.of_le (hτ : τ.Involutive) (h : HasHeights τ W) (hp : IsPaired τ W)
    (hW : W' ≤ W) (ho : ∀ x ∈ ends W', τ x ∈ ends W') : HasHeights τ W' := by
  classical
  intro z hz h0
  obtain ⟨V, rfl⟩ := Multiset.le_iff_exists_add.1 hW
  have hd := hp.nodup
  rw [ends_add, Multiset.nodup_add] at hd
  have hiff : ∀ x, τ x ∈ ends W' ↔ x ∈ ends W' := fun x => ⟨fun hx => hτ x ▸ ho _ hx, ho x⟩
  obtain ⟨g, hg⟩ := h (fun x => if x ∈ ends W' then z x else 0) (fun x => by
    simp only [hiff, hz]
    split_ifs <;> simp) fun w hw => by
      rcases Multiset.mem_add.1 hw with hw | hw
      · rw [← h0 w hw]
        exact congrArg List.sum (List.map_congr_left fun x hx => if_pos (mem_ends.2 ⟨w, hw, hx⟩))
      · refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact if_neg fun h => Multiset.disjoint_left.1 hd.2.2 h (mem_ends.2 ⟨w, hw, hx⟩)
  refine ⟨g, fun w hw => ?_⟩
  obtain ⟨a, ha⟩ := hg w (Multiset.mem_add.2 (.inl hw))
  exact ⟨a, ha.congr fun x hx => if_pos (mem_ends.2 ⟨w, hw, hx⟩)⟩

theorem HasHeights.rotate (h : HasHeights τ ((A ++ B) ::ₘ W)) : HasHeights τ ((B ++ A) ::ₘ W) := by
  intro z hz h0
  have h1 : ((A ++ B).map z).sum = 0 := by
    rw [← h0 _ (Multiset.mem_cons_self _ _)]
    simp [add_comm]
  obtain ⟨g, hg⟩ := h z hz fun w hw => by
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · exact h1
    · exact h0 w (Multiset.mem_cons_of_mem hw)
  refine ⟨g, fun w hw => ?_⟩
  rcases Multiset.mem_cons.1 hw with rfl | hw
  · exact exists_along_rotate (hg _ (Multiset.mem_cons_self _ _)) h1
  · exact hg w (Multiset.mem_cons_of_mem hw)

/-! ### Taking an edge away -/

section WithFlow

variable [DecidableEq X] {r : ℚ}

/-- The flow that is `r` on the edge with the end `x`, and `z` on the others. -/
def withFlow (τ : X → X) (z : X → ℚ) (x : X) (r : ℚ) : X → ℚ :=
  Function.update (Function.update z (τ x) (-r)) x r

theorem withFlow_self : withFlow τ z x r x = r := by
  simp [withFlow]

theorem withFlow_opposite (hne : τ x ≠ x) : withFlow τ z x r (τ x) = -r := by
  simp [withFlow, hne]

theorem withFlow_of_ne {y : X} (h : y ≠ x) (h' : y ≠ τ x) : withFlow τ z x r y = z y := by
  simp [withFlow, h, h']

theorem withFlow_neg (hτ : τ.Involutive) (hne : τ x ≠ x) (hz : ∀ x, z (τ x) = -z x) (y : X) :
    withFlow τ z x r (τ y) = -withFlow τ z x r y := by
  by_cases h : y = x
  · subst h
    rw [withFlow_opposite hne, withFlow_self]
  by_cases h' : y = τ x
  · subst h'
    rw [hτ, withFlow_opposite hne, withFlow_self, neg_neg]
  · rw [withFlow_of_ne h h', withFlow_of_ne (fun e => h' (by rw [← e, hτ]))
      fun e => h (by rw [← hτ y, e, hτ]), hz]

theorem sum_withFlow (h : x ∉ l) (h' : τ x ∉ l) :
    (l.map (withFlow τ z x r)).sum = (l.map z).sum :=
  congrArg List.sum (List.map_congr_left fun _ hy =>
    withFlow_of_ne (fun e => h (e ▸ hy)) fun e => h' (e ▸ hy))

theorem Along.of_withFlow (h : Along τ (withFlow τ z x r) g a l) (hx : x ∉ l) (hx' : τ x ∉ l) :
    Along τ z g a l :=
  h.congr fun _ hy => withFlow_of_ne (fun e => hx (e ▸ hy)) fun e => hx' (e ▸ hy)

end WithFlow

/-- The ends of an edge that joins two words are nowhere else. -/
theorem IsPaired.notMem (h : IsPaired τ ((x :: A) ::ₘ (τ x :: B) ::ₘ W)) :
    (x ∉ A ∧ x ∉ B ∧ ∀ w ∈ W, x ∉ w) ∧ τ x ∉ A ∧ τ x ∉ B ∧ ∀ w ∈ W, τ x ∉ w := by
  have h := h.nodup
  rw [ends_cons, ends_cons] at h
  have e : ((x :: A : List X) : Multiset X) + (((τ x :: B : List X) : Multiset X) + ends W) =
      x ::ₘ τ x ::ₘ ((A : Multiset X) + (B + ends W)) := by
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, Multiset.cons_add,
      Multiset.add_cons]
  rw [e, Multiset.nodup_cons, Multiset.nodup_cons] at h
  have h1 := h.1
  have h2 := h.2.1
  simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, mem_ends, not_or, not_exists,
    not_and] at h1 h2
  exact ⟨h1.2, h2⟩

/-- Two words joined by an edge: without the edge they are one word. -/
theorem HasHeights.merge (hτ : τ.Involutive) (h : HasHeights τ ((x :: A) ::ₘ (τ x :: B) ::ₘ W))
    (hp : IsPaired τ ((x :: A) ::ₘ (τ x :: B) ::ₘ W)) : HasHeights τ ((A ++ B) ::ₘ W) := by
  classical
  have hne := hp.opposite_ne x (by simp)
  obtain ⟨⟨hA, hB, hW⟩, hA', hB', hW'⟩ := hp.notMem
  intro z hz h0
  have h1 := h0 _ (Multiset.mem_cons_self _ _)
  rw [List.map_append, List.sum_append] at h1
  obtain ⟨g, hg⟩ := h (withFlow τ z x (-(A.map z).sum)) (withFlow_neg hτ hne hz) fun w hw => by
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · rw [List.map_cons, List.sum_cons, withFlow_self, sum_withFlow hA hA', neg_add_cancel]
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · rw [List.map_cons, List.sum_cons, withFlow_opposite hne, sum_withFlow hB hB', neg_neg, h1]
    · rw [sum_withFlow (hW w hw) (hW' w hw), h0 w (Multiset.mem_cons_of_mem hw)]
  refine ⟨g, fun w hw => ?_⟩
  rcases Multiset.mem_cons.1 hw with rfl | hw
  · obtain ⟨a, e1, e2, ha⟩ := hg _ (Multiset.mem_cons_self _ _)
    obtain ⟨b, e3, e4, hb⟩ := hg _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    refine ⟨_, along_append.2 ⟨ha.of_withFlow hA hA', ?_⟩⟩
    have e : a - withFlow τ z x (-(A.map z).sum) x - (A.map z).sum =
        b - withFlow τ z x (-(A.map z).sum) (τ x) := by
      rw [← e4, hτ, e1, withFlow_self, sub_neg_eq_add, add_sub_cancel_right]
    rw [e]
    exact hb.of_withFlow hB hB'
  · obtain ⟨a, ha⟩ := hg w (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hw))
    exact ⟨a, ha.of_withFlow (hW w hw) (hW' w hw)⟩

/-! ### Strands -/

/-- The ends of a strand in a word are nowhere else in it. -/
theorem IsPaired.notMem_strand (h : IsPaired τ {x :: (A ++ τ x :: B)}) :
    (x ∉ A ∧ x ∉ B) ∧ τ x ∉ A ∧ τ x ∉ B := by
  have h := h.nodup
  rw [← Multiset.cons_zero, ends_cons, ends_zero, add_zero, Multiset.coe_nodup, List.nodup_cons,
    List.mem_append, List.mem_cons, List.nodup_append, List.nodup_cons] at h
  grind

/-- A strand separates the strands on its two sides. -/
theorem HasHeights.opposite_notMem (hτ : τ.Involutive)
    (h : HasHeights τ {x :: (A ++ τ x :: B)}) (hp : IsPaired τ {x :: (A ++ τ x :: B)}) {y : X}
    (hA : y ∈ A) : τ y ∉ B := by
  classical
  intro hB
  have hne := hp.opposite_ne x (by simp)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp.notMem_strand
  have hA0 : ∀ y ∈ A, withFlow τ 0 x 1 y = 0 := fun y hy =>
    withFlow_of_ne (fun e => h1 (e ▸ hy)) fun e => h3 (e ▸ hy)
  have hB0 : ∀ y ∈ B, withFlow τ 0 x 1 y = 0 := fun y hy =>
    withFlow_of_ne (fun e => h2 (e ▸ hy)) fun e => h4 (e ▸ hy)
  have hsum : ∀ l : List X, (∀ y ∈ l, withFlow τ 0 x 1 y = 0) →
      (l.map (withFlow τ 0 x 1)).sum = 0 := fun l hl =>
    List.sum_eq_zero fun r hr => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      exact hl y hy
  obtain ⟨g, hg⟩ := h (withFlow τ 0 x 1) (withFlow_neg hτ hne (by simp)) fun w hw => by
    rw [Multiset.mem_singleton.1 hw, List.map_cons, List.map_append, List.map_cons, List.sum_cons,
      List.sum_append, List.sum_cons, withFlow_self, withFlow_opposite hne, hsum A hA0, hsum B hB0]
    simp
  obtain ⟨a, e1, e2, ha⟩ := hg _ (Multiset.mem_singleton_self _)
  obtain ⟨h5, e3, e4, h6⟩ := along_append.1 ha
  rw [hsum A hA0, withFlow_self, withFlow_opposite hne] at h6
  rw [withFlow_self] at h5
  have e5 := (h5.eq_of_forall_eq_zero hA0 y hA).1
  have e6 := (h6.eq_of_forall_eq_zero hB0 _ hB).2
  rw [hτ, e5] at e6
  norm_num at e6

theorem ends_strand :
    ends {x :: (A ++ τ x :: B)} = x ::ₘ τ x ::ₘ ends (A ::ₘ {B}) := by
  rw [← Multiset.cons_zero, ends_cons, ends_zero, add_zero, ← Multiset.cons_zero, ends_cons,
    ends_cons, ends_zero, add_zero, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.cons_coe,
    Multiset.add_cons]

/-- The parts of a word on the two sides of a strand have heights. -/
theorem HasHeights.split (hτ : τ.Involutive)
    (h : HasHeights τ {x :: (A ++ τ x :: B)}) (hp : IsPaired τ {x :: (A ++ τ x :: B)}) :
    HasHeights τ (A ::ₘ {B}) := by
  classical
  have hne := hp.opposite_ne x (by simp)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp.notMem_strand
  intro z hz h0
  have hA := h0 A (by simp)
  have hB := h0 B (by simp)
  obtain ⟨g, hg⟩ := h (withFlow τ z x 0) (withFlow_neg hτ hne hz) fun w hw => by
    rw [Multiset.mem_singleton.1 hw, List.map_cons, List.map_append, List.map_cons, List.sum_cons,
      List.sum_append, List.sum_cons, withFlow_self, withFlow_opposite hne, sum_withFlow h1 h3,
      sum_withFlow h2 h4, hA, hB]
    simp
  obtain ⟨a, e1, e2, ha⟩ := hg _ (Multiset.mem_singleton_self _)
  obtain ⟨h5, e3, e4, h6⟩ := along_append.1 ha
  refine ⟨g, fun w hw => ?_⟩
  rcases Multiset.mem_cons.1 hw with rfl | hw
  · exact ⟨_, h5.of_withFlow h1 h3⟩
  · rw [Multiset.mem_singleton.1 hw]
    exact ⟨_, h6.of_withFlow h2 h4⟩

/-! ### Graphs drawn from below -/

/-- A graph drawn from below, with the nodes `s`. Its strands lead upwards to the ends in the row:
edges begin as minima, and a node is put on neighbouring strands that lead to its ends. The relation
`C` says on which strands a node may be put. -/
inductive Drawn (τ : X → X) (C : ν → List X → Prop) : Multiset ν → List X → Prop
  | nil : Drawn τ C 0 []
  | edge {s : Multiset ν} {A B : List X} (x : X) :
      Drawn τ C s (A ++ B) → Drawn τ C s (A ++ (x :: τ x :: B))
  | node {s : Multiset ν} {A B M : List X} (v : ν) (h : C v M) :
      Drawn τ C s (A ++ (M ++ B)) → Drawn τ C (v ::ₘ s) (A ++ B)

variable {C : ν → List X → Prop} {N : ν → List X} {s t : Multiset ν}

/-- A graph drawn between the strands of another one. -/
theorem Drawn.insert (h : Drawn τ C s m) (h' : Drawn τ C t (A ++ B)) :
    Drawn τ C (s + t) (A ++ (m ++ B)) := by
  induction h with
  | nil => simpa using h'
  | @edge s A' B' x _ ih =>
    have := (show Drawn τ C (s + t) ((A ++ A') ++ (B' ++ B)) by simpa using ih).edge x
    simpa using this
  | @node s A' B' M v e _ ih =>
    have := Drawn.node (A := A ++ A') (B := B' ++ B) v e (by simpa using ih)
    simpa using this

variable (C) in
/-- Strands whose flows have heights are drawn as minima. -/
theorem drawn_zero (hτ : τ.Involutive) (m : List X) (hp : IsPaired τ {m})
    (h : HasHeights τ {m}) : Drawn τ C 0 m := by
  induction hn : m.length using Nat.strong_induction_on generalizing m with
  | _ n ih =>
  subst hn
  rcases m with _ | ⟨x, t⟩
  · exact .nil
  have hx : τ x ∈ t :=
    (List.mem_cons.1 (by simpa using hp.opposite_mem x (by simp))).resolve_left
      (hp.opposite_ne x (by simp))
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hAB : IsPaired τ (A ::ₘ {B}) := hp.erase hτ ends_strand
  have hh := h.split hτ hp
  have hA : ∀ y ∈ ends ({A} : Multiset (List X)), τ y ∈ ends {A} := by
    intro y hy
    have h1 := hAB.opposite_mem y (by simpa using .inl (by simpa using hy))
    simp only [mem_ends, Multiset.mem_cons, Multiset.mem_singleton, exists_eq_or_imp,
      exists_eq_left] at h1 hy ⊢
    exact h1.resolve_right (h.opposite_notMem hτ hp hy)
  have hB : ∀ y ∈ ends ({B} : Multiset (List X)), τ y ∈ ends {B} := by
    intro y hy
    have h1 := hAB.opposite_mem y (by simpa using .inr (by simpa using hy))
    simp only [mem_ends, Multiset.mem_cons, Multiset.mem_singleton, exists_eq_or_imp,
      exists_eq_left] at h1 hy ⊢
    refine h1.resolve_left fun h2 => h.opposite_notMem hτ hp h2 ?_
    rwa [hτ]
  have hleA : ({A} : Multiset (List X)) ≤ A ::ₘ {B} := by simp
  have hleB : ({B} : Multiset (List X)) ≤ A ::ₘ {B} := Multiset.le_cons_self _ _
  have h1 := ih A.length (by simp; omega) A (hAB.of_le hleA hA) (hh.of_le hτ hAB hleA hA) rfl
  have h2 := ih B.length (by simp; omega) B (hAB.of_le hleB hB) (hh.of_le hτ hAB hleB hB) rfl
  have h3 := h1.insert (A := [x]) (B := τ x :: B) (Drawn.edge (A := []) x h2)
  simpa using h3

/-- **Planar graphs are drawn from below**: a graph with the nodes `s` and strands that lead to the
ends `m`, all of whose flows have heights, is drawn from below. A node `v` may be put on the strands
that lead to the ends `N v`, in counterclockwise order, and for every end of the node there is a
choice whether it comes first or last. -/
theorem exists_drawn (hτ : τ.Involutive) (hC : ∀ v, C v (N v))
    (hC' : ∀ v x M, N v ~r x :: M → C v (x :: M) ∨ C v (M ++ [x])) (s : Multiset ν) (m : List X)
    (hp : IsPaired τ (m ::ₘ s.map N)) (h : HasHeights τ (m ::ₘ s.map N)) : Drawn τ C s m := by
  induction hn : Multiset.card s generalizing s m with
  | zero =>
    obtain rfl := Multiset.card_eq_zero.1 hn
    exact drawn_zero C hτ m (by simpa using hp) (by simpa using h)
  | succ n ih =>
  by_cases hx : ∃ x ∈ m, ∃ v ∈ s, τ x ∈ N v
  · obtain ⟨y, hy, v, hv, hx⟩ := hx
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hv
    obtain ⟨U, V, rfl⟩ := List.append_of_mem hy
    obtain ⟨Y, Z, e⟩ := List.append_of_mem hx
    have hv' := hC' v (τ y) (Z ++ Y) (e ▸ List.isRotated_append)
    rw [Multiset.map_cons, e] at hp h
    have hp1 : IsPaired τ ((y :: (V ++ U)) ::ₘ (τ y :: (Z ++ Y)) ::ₘ s.map N) :=
      hp.congr (by
        simp only [ends_cons]
        refine congrArg₂ (· + ·) ?_ (congrArg (· + _) ?_) <;>
          exact Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := _ :: _)))
    have h1 := h.rotate
    rw [Multiset.cons_swap] at h1
    have h2 := h1.rotate
    rw [Multiset.cons_swap] at h2
    have h3 := HasHeights.merge hτ h2 hp1
    have he : ends ((y :: (V ++ U)) ::ₘ (τ y :: (Z ++ Y)) ::ₘ s.map N) =
        y ::ₘ τ y ::ₘ ends ((U ++ (Z ++ Y) ++ V) ::ₘ s.map N) := by
      simp only [ends_cons, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.cons_add,
        Multiset.add_cons]
      rw [Multiset.cons_swap]
      congr 2
      abel
    have h4 := ih s (U ++ (Z ++ Y) ++ V) (hp1.erase hτ he)
      (HasHeights.rotate (A := V) (B := U ++ (Z ++ Y)) (by simpa using h3)) (by simpa using hn)
    rcases hv' with hv' | hv'
    · have h5 := (show Drawn τ C s (U ++ ((Z ++ Y) ++ V)) by simpa using h4).edge y
      simpa using Drawn.node (A := U ++ [y]) (B := V) v hv' (by simpa using h5)
    · have h5 := h4.edge (τ y)
      rw [hτ] at h5
      exact .node v hv' (by simpa using h5)
  · obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card s)
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hv
    have hm : ∀ x ∈ ends ({m} : Multiset (List X)), τ x ∈ ends {m} := by
      intro x hx'
      have h1 := hp.opposite_mem x (by simpa using .inl (by simpa using hx'))
      simp only [ends_cons, Multiset.mem_add, Multiset.mem_coe, mem_ends, Multiset.mem_singleton,
        exists_eq_left] at h1 hx' ⊢
      refine h1.resolve_right fun ⟨w, hw, h2⟩ => hx ⟨x, hx', ?_⟩
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
      exact ⟨v, hv, h2⟩
    have hs : ∀ x ∈ ends ((v ::ₘ s).map N), τ x ∈ ends ((v ::ₘ s).map N) := by
      intro x hx'
      have h1 := hp.opposite_mem x (by rw [ends_cons]; exact Multiset.mem_add.2 (.inr hx'))
      rw [ends_cons, Multiset.mem_add] at h1
      refine h1.resolve_left fun h2 => hx ⟨_, h2, ?_⟩
      obtain ⟨w, hw, h3⟩ := mem_ends.1 hx'
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
      exact ⟨v, hv, by rwa [hτ]⟩
    have hlem : ({m} : Multiset (List X)) ≤ m ::ₘ (v ::ₘ s).map N := by simp
    have hles : (v ::ₘ s).map N ≤ m ::ₘ (v ::ₘ s).map N := Multiset.le_cons_self _ _
    have h0 := drawn_zero C hτ m (hp.of_le hlem hm) (h.of_le hτ hp hlem hm)
    have hp' := hp.of_le hles hs
    have h' := h.of_le hτ hp hles hs
    rw [Multiset.map_cons] at hp' h'
    have h1 := ih s _ hp' h' (by simpa using hn)
    have h2 := Drawn.node (A := []) (B := []) v (hC v) (by simpa using h1)
    simpa using h0.insert (A := []) (B := []) (by simpa using h2)

end RefinedNotions.TrivalentIsotopy
