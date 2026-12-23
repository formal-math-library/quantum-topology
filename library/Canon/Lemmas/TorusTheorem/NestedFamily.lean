/-
The tree of a nested family of sets invariant under a group.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The tree of a nested family

A family of nonempty sets of a set, closed under complements and under a group, nested, and with
finitely many members separating any two points, has a dual tree.  A vertex is the set of members
that hold at one end of a member, and a second kind of vertex is a member with its complement, so
that the group acts without inversion.

Route: Dunwoody's construction of a tree from a nested family of cuts.

## Main definitions

* `TorusTheorem.IsNestedFamily`: the families that have a tree.
* `TorusTheorem.IsNestedFamily.tree`, `TorusTheorem.IsNestedFamily.mulAction`: the tree and the
  action on it.

## Main results

* `TorusTheorem.IsNestedFamily.isTree`
* `TorusTheorem.IsNestedFamily.exists_fixed`: the stabiliser of a point fixes a vertex.
* `TorusTheorem.IsNestedFamily.exists_smul_ne`: no vertex is fixed by the whole group, if no
  member is and there is no invariant choice of sides almost agreeing with a point.
* `TorusTheorem.IsNestedFamily.exists_mem_forall_smul_eq`: a member fixed with an edge.
-/

open Set
open scoped Pointwise

universe u v

namespace TorusTheorem

variable {W : Type u} {G : Type v} [Group G] [MulAction G W] {F : Set (Set W)} {E j k i : Set W}

variable (G) in
/-- A family of nonempty sets invariant under the group and under complements, nested, with
finitely many members separating any two points. -/
structure IsNestedFamily (F : Set (Set W)) : Prop where
  smul_mem : ∀ (g : G), ∀ E ∈ F, g • E ∈ F
  compl_mem : ∀ E ∈ F, Eᶜ ∈ F
  nonempty : ∀ E ∈ F, E.Nonempty
  nested : ∀ E ∈ F, ∀ E' ∈ F, E ⊆ E' ∨ E' ⊆ E ∨ Disjoint E E' ∨ E ∪ E' = univ
  finite_separating : ∀ w w' : W, {E ∈ F | w ∈ E ∧ w' ∉ E}.Finite

namespace NestedFamily

/-- The members that hold at the head of the member `k`. -/
def head (F : Set (Set W)) (k : Set W) : Set (Set W) := {j | j ∈ F ∧ (k ⊆ j ∨ jᶜ ⊂ k)}

/-- A member holds at its head. -/
theorem self_mem_head (hk : k ∈ F) : k ∈ head F k := ⟨hk, .inl subset_rfl⟩

/-- What contains a member that holds, holds. -/
theorem head_mono (hj : j ∈ head F k) (hi : i ∈ F) (h : j ⊆ i) : i ∈ head F k :=
  ⟨hi, hj.2.imp (fun e => e.trans h) fun e =>
    (compl_subset_compl.2 h).trans_ssubset e⟩

/-- The heads of opposite members differ in these members only. -/
theorem mem_head_compl_iff (hj : j ∈ F) (h₁ : j ≠ k) (h₂ : j ≠ kᶜ) :
    j ∈ head F kᶜ ↔ j ∈ head F k := by
  constructor
  · rintro ⟨-, h | h⟩
    · exact ⟨hj, .inr ((compl_subset_comm.1 h).ssubset_of_ne fun e =>
        h₂ (by rw [← e, compl_compl]))⟩
    · exact ⟨hj, .inl (compl_subset_compl.1 h.subset)⟩
  · rintro ⟨-, h | h⟩
    · exact ⟨hj, .inr ((compl_subset_compl.2 h).ssubset_of_ne fun e => h₁ (compl_injective e))⟩
    · exact ⟨hj, .inl (compl_subset_comm.1 h.subset)⟩

/-- A vertex at the end of a member. -/
@[ext]
structure Ends (F : Set (Set W)) : Type u where
  /-- The members that hold at the vertex. -/
  sides : Set (Set W)
  /-- It is the head of a member. -/
  exists_side : ∃ k ∈ F, sides = head F k

/-- A vertex in the middle of a member. -/
@[ext]
structure Walls (F : Set (Set W)) : Type u where
  /-- The member with its complement. -/
  sides : Set (Set W)
  /-- It is made of a member and its complement. -/
  exists_side : ∃ k ∈ F, sides = {k, kᶜ}

/-- The vertices of the dual tree. -/
abbrev Vertex (F : Set (Set W)) : Type u := Ends F ⊕ Walls F

/-- An end is next to the wall of each member that has its head there. -/
def Next : Vertex F → Vertex F → Prop
  | .inl U, .inr w => ∃ k ∈ F, U.sides = head F k ∧ w.sides = {k, kᶜ}
  | _, _ => False

/-- The end at the head of a member. -/
def endOf (hk : k ∈ F) : Vertex F := .inl ⟨head F k, k, hk, rfl⟩

/-- The wall of a member. -/
def wallOf (hk : k ∈ F) : Vertex F := .inr ⟨{k, kᶜ}, k, hk, rfl⟩

end NestedFamily

namespace IsNestedFamily

open NestedFamily

/-- The dual tree. -/
def tree (_hF : IsNestedFamily G F) : SimpleGraph (Vertex F) :=
  SimpleGraph.fromRel (Next (F := F))

variable (hF : IsNestedFamily G F)
include hF

/-- A member and its complement are not empty. -/
theorem nonempty_compl (hk : k ∈ F) : kᶜ.Nonempty :=
  hF.nonempty _ (hF.compl_mem _ hk)

/-- Translation by an element carries the family onto itself. -/
theorem smul_mem_iff (g : G) : g • E ∈ F ↔ E ∈ F :=
  ⟨fun h => by simpa using hF.smul_mem g⁻¹ _ h, hF.smul_mem g E⟩

/-- Translation commutes with complements and carries heads to heads. -/
theorem smul_head (g : G) (k : Set W) : g • head F k = head F (g • k) := by
  have key : ∀ (g : G) (k : Set W), g • head F k ⊆ head F (g • k) := by
    rintro g k _ ⟨j, ⟨hj, h⟩, rfl⟩
    refine ⟨hF.smul_mem g j hj, h.imp (fun e => smul_set_mono e) fun e => ?_⟩
    show (g • j)ᶜ ⊂ g • k
    rw [← smul_set_compl]
    exact (MulAction.injective g).image_strictMono e
  refine (key g k).antisymm ?_
  have h := smul_set_mono (a := g) (key g⁻¹ (g • k))
  rwa [inv_smul_smul, smul_inv_smul] at h

/-- Of two opposite members one holds at a head, and only one. -/
theorem mem_head_iff (hk : k ∈ F) (hj : j ∈ F) : j ∈ head F k ↔ jᶜ ∉ head F k := by
  obtain ⟨x, hx⟩ := hF.nonempty k hk
  obtain ⟨y, hy⟩ := hF.nonempty_compl hk
  constructor
  · rintro ⟨-, h⟩ ⟨-, h'⟩
    rw [compl_compl] at h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact h' hx (h hx)
    · exact h'.not_subset h
    · exact h.not_subset h'
    · rcases em (y ∈ j) with hyj | hyj
      exacts [hy (h'.subset hyj), hy (h.subset hyj)]
  · intro h
    have h' : ¬(k ⊆ jᶜ ∨ j ⊂ k) := fun e => h ⟨hF.compl_mem j hj, by rwa [compl_compl]⟩
    push Not at h'
    refine ⟨hj, ?_⟩
    rcases hF.nested k hk j hj with e | e | e | e
    · exact .inl e
    · exact .inl (not_not.1 fun hne => h'.2 ⟨e, hne⟩)
    · exact absurd (subset_compl_iff_disjoint_right.2 e) h'.1
    · have : jᶜ ⊆ k := fun z hz => ((eq_univ_iff_forall.1 e z).resolve_right hz)
      rcases eq_or_ne jᶜ k with rfl | hne
      · exact absurd subset_rfl h'.1
      · exact .inr (this.ssubset_of_ne hne)

/-- A head is the head of each least member that holds at it. -/
theorem head_eq (hk : k ∈ F) (hj : j ∈ head F k) (hmin : ∀ i ∈ head F k, ¬ i ⊂ j) :
    head F k = head F j := by
  have sub : head F j ⊆ head F k := fun i hi => by
    rcases hi.2 with h | h
    · exact head_mono hj hi.1 h
    · exact (hF.mem_head_iff hk hi.1).2 fun e => hmin _ e h
  exact Subset.antisymm (fun i hi => (hF.mem_head_iff hj.1 hi.1).2 fun e =>
    (hF.mem_head_iff hk hi.1).1 hi (sub e)) sub

/-- Finitely many members have two points on different sides. -/
theorem finite_not_iff (a b : W) : {j ∈ F | ¬(a ∈ j ↔ b ∈ j)}.Finite :=
  ((hF.finite_separating a b).union (hF.finite_separating b a)).subset fun j ⟨hj, h⟩ => by
    by_cases ha : a ∈ j
    exacts [.inl ⟨hj, ha, fun hb => h (iff_of_true ha hb)⟩,
      .inr ⟨hj, by_contra fun hb => h (iff_of_false ha hb), ha⟩]

/-- A head differs finitely from the members at any point. -/
theorem finite_head_diff (hk : k ∈ F) (a : W) :
    {j ∈ F | ¬(j ∈ head F k ↔ a ∈ j)}.Finite := by
  obtain ⟨q, hq⟩ := hF.nonempty k hk
  obtain ⟨q', hq'⟩ := hF.nonempty_compl hk
  refine ((hF.finite_not_iff q q').union (hF.finite_not_iff q a)).subset ?_
  rintro j ⟨hj, h⟩
  by_cases hqa : q ∈ j ↔ a ∈ j
  · refine .inl ⟨hj, fun e => h (Iff.trans ?_ hqa)⟩
    constructor
    · rintro ⟨-, h1 | h1⟩
      exacts [h1 hq, e.2 (not_not.1 fun hn => hq' (h1.subset hn))]
    · intro hqj
      refine (hF.mem_head_iff hk hj).2 fun ⟨_, h1⟩ => ?_
      rw [compl_compl] at h1
      rcases h1 with h1 | h1
      exacts [h1 hq hqj, hq' (h1.subset (e.1 hqj))]
  · exact .inr ⟨hj, hqa⟩

/-- Two heads differ in finitely many members. -/
theorem finite_head_sdiff (hk : k ∈ F) (hi : i ∈ F) : (head F k \ head F i).Finite := by
  obtain ⟨a, -⟩ := hF.nonempty k hk
  refine ((hF.finite_head_diff hk a).union (hF.finite_head_diff hi a)).subset ?_
  intro j ⟨hj, hj'⟩
  by_cases h : a ∈ j
  · exact .inr ⟨hj.1, fun e => hj' (e.2 h)⟩
  · exact .inl ⟨hj.1, fun e => h (e.1 hj)⟩

/-- The members at a point are those of a head. -/
theorem exists_head_eq (hne : F.Nonempty) (w : W) :
    ∃ k ∈ F, head F k = {j ∈ F | w ∈ j} := by
  obtain ⟨E, hE, hwE⟩ : ∃ E ∈ F, w ∈ E := by
    obtain ⟨E, hE⟩ := hne
    by_cases h : w ∈ E
    exacts [⟨E, hE, h⟩, ⟨Eᶜ, hF.compl_mem E hE, h⟩]
  obtain ⟨u, hu⟩ := hF.nonempty_compl hE
  have hfin : {j ∈ F | w ∈ j ∧ j ⊆ E}.Finite :=
    (hF.finite_separating w u).subset fun j hj => ⟨hj.1, hj.2.1, fun h => hu (hj.2.2 h)⟩
  obtain ⟨m, ⟨hm, hwm, hmE⟩, hmin⟩ := hfin.exists_minimal ⟨E, hE, hwE, subset_rfl⟩
  have hmin' : ∀ j ∈ F, w ∈ j → ¬ j ⊂ m := fun j hj hwj hjm =>
    hjm.not_subset (hmin ⟨hj, hwj, hjm.subset.trans hmE⟩ hjm.subset)
  have sub : ∀ j ∈ head F m, w ∈ j := fun j hj => hj.2.elim (fun h => h hwm) fun h =>
    by_contra fun hn => hmin' jᶜ (hF.compl_mem j hj.1) hn h
  exact ⟨m, hm, Subset.antisymm (fun j hj => ⟨hj.1, sub j hj⟩) fun j hj =>
    (hF.mem_head_iff hm hj.1).2 fun e => sub _ e hj.2⟩

/-- The action of the group on the vertices. -/
@[implicit_reducible]
def mulAction : MulAction G (Vertex F) where
  smul g := Sum.map
    (fun U => ⟨g • U.sides, by
      obtain ⟨k, hk, h⟩ := U.exists_side
      exact ⟨g • k, hF.smul_mem g k hk, by rw [h, hF.smul_head]⟩⟩)
    fun w => ⟨g • w.sides, by
      obtain ⟨k, hk, h⟩ := w.exists_side
      exact ⟨g • k, hF.smul_mem g k hk,
        by rw [h, smul_set_insert, smul_set_singleton, smul_set_compl]⟩⟩
  one_smul := by
    rintro (U | w)
    exacts [congrArg Sum.inl (Ends.ext (one_smul _ _)),
      congrArg Sum.inr (Walls.ext (one_smul _ _))]
  mul_smul g h := by
    rintro (U | w)
    exacts [congrArg Sum.inl (Ends.ext (mul_smul _ _ _)),
      congrArg Sum.inr (Walls.ext (mul_smul _ _ _))]

/-- An end and a wall are adjacent at a member with its head at the end. -/
theorem adj_inl_inr {U : Ends F} {w : Walls F} :
    hF.tree.Adj (.inl U) (.inr w) ↔ ∃ k ∈ F, U.sides = head F k ∧ w.sides = {k, kᶜ} := by
  simp [tree, SimpleGraph.fromRel_adj, Next, Vertex]

/-- Two ends are not adjacent. -/
theorem not_adj_inl (U U' : Ends F) : ¬ hF.tree.Adj (.inl U) (.inl U') := by
  simp [tree, SimpleGraph.fromRel_adj, Next, Vertex]

/-- Two walls are not adjacent. -/
theorem not_adj_inr (w w' : Walls F) : ¬ hF.tree.Adj (.inr w) (.inr w') := by
  simp [tree, SimpleGraph.fromRel_adj, Next, Vertex]

/-- The head of a member is adjacent to its wall. -/
theorem adj_endOf_wallOf (hk : k ∈ F) : hF.tree.Adj (endOf hk) (wallOf hk) :=
  hF.adj_inl_inr.2 ⟨k, hk, rfl, rfl⟩

/-- All ends are joined. -/
theorem reachable_endOf {k i : Set W} (hk : k ∈ F) (hi : i ∈ F) :
    hF.tree.Reachable (endOf hk) (endOf hi) := by
  suffices ∀ n, ∀ {k} (hk : k ∈ F), (head F k \ head F i).ncard = n →
      hF.tree.Reachable (endOf hk) (endOf hi) from this _ hk rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hn
    rcases (head F k \ head F i).eq_empty_or_nonempty with he | hne
    · have hsub := Set.sdiff_eq_empty.1 he
      rw [show endOf hk = endOf hi from congrArg Sum.inl (Ends.ext (hsub.antisymm fun j hj =>
        (hF.mem_head_iff hk hj.1).2 fun e => (hF.mem_head_iff hi hj.1).1 hj (hsub e)))]
    · obtain ⟨m, hm⟩ := (hF.finite_head_sdiff hk hi).exists_minimal hne
      have hmin : ∀ j ∈ head F k, ¬ j ⊂ m := fun j hj hjm => hjm.not_subset (hm.le_of_le
        ⟨hj, fun e => hm.prop.2 (head_mono e hm.prop.1.1 hjm.subset)⟩ hjm.subset)
      have heq := hF.head_eq hk hm.prop.1 hmin
      have hms : m ∈ F := hm.prop.1.1
      have hmc := hF.compl_mem m hms
      have hflip : head F mᶜ \ head F i ⊆ (head F k \ head F i) \ {m} := by
        rintro j ⟨hj, hji⟩
        have hjm : j ≠ m := fun e => by
          subst e
          exact (hF.mem_head_iff hmc hms).1 hj (self_mem_head hmc)
        have hjm' : j ≠ mᶜ := fun e => hji (e ▸ not_not.1 fun e' =>
          hm.prop.2 ((hF.mem_head_iff hi hms).2 e'))
        rw [mem_head_compl_iff hj.1 hjm hjm', ← heq] at hj
        exact ⟨⟨hj, hji⟩, hjm⟩
      have hfin := hF.finite_head_sdiff hk hi
      have hlt : (head F mᶜ \ head F i).ncard < n := hn ▸
        (ncard_le_ncard hflip hfin.sdiff).trans_lt (ncard_sdiff_singleton_lt_of_mem hm.prop hfin)
      rw [show endOf hk = endOf hms from congrArg Sum.inl (Ends.ext heq)]
      refine (hF.adj_endOf_wallOf hms).reachable.trans ?_
      rw [show wallOf hms = wallOf hmc from
        congrArg Sum.inr (Walls.ext (by simp [Set.pair_comm]))]
      exact (hF.adj_endOf_wallOf hmc).symm.reachable.trans (ih _ hlt hmc rfl)

/-- The dual graph is a tree. -/
theorem isTree (hne : F.Nonempty) : hF.tree.IsTree := by
  obtain ⟨E, hE⟩ := hne
  refine ⟨{ nonempty := ⟨endOf hE⟩, preconnected := ?_ }, ?_⟩
  · have key : ∀ v : Vertex F, hF.tree.Reachable v (endOf hE) := by
      rintro (⟨_, k, hk, rfl⟩ | ⟨_, k, hk, rfl⟩)
      exacts [hF.reachable_endOf hk hE,
        (hF.adj_endOf_wallOf hk).symm.reachable.trans (hF.reachable_endOf hk hE)]
    exact fun u v => (key u).trans (key v).symm
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  suffices ∀ {k} (hk : k ∈ F), hF.tree.IsBridge s(endOf hk, wallOf hk) by
    intro u v h
    rcases u with U | w <;> rcases v with U' | w'
    · exact absurd h (hF.not_adj_inl _ _)
    · obtain ⟨k, hk, h1, h2⟩ := hF.adj_inl_inr.1 h
      rw [show (.inl U : Vertex F) = endOf hk from congrArg Sum.inl (Ends.ext h1),
        show (.inr w' : Vertex F) = wallOf hk from congrArg Sum.inr (Walls.ext h2)]
      exact this hk
    · obtain ⟨k, hk, h1, h2⟩ := hF.adj_inl_inr.1 h.symm
      rw [Sym2.eq_swap, show (.inl U' : Vertex F) = endOf hk from congrArg Sum.inl (Ends.ext h1),
        show (.inr w : Vertex F) = wallOf hk from congrArg Sum.inr (Walls.ext h2)]
      exact this hk
    · exact absurd h (hF.not_adj_inr _ _)
  intro k hk
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  have hkc := hF.compl_mem k hk
  -- the member `k` holds at the vertices on one side of the edge
  let f : Vertex F → Prop := fun v => v.elim (fun U => k ∈ U.sides)
    fun w => ∀ i ∈ w.sides, k ∈ head F i
  have hstep : ∀ x y, (hF.tree.deleteEdges {s(endOf hk, wallOf hk)}).Adj x y → (f x ↔ f y) := by
    suffices ∀ (U : Ends F) (w : Walls F), hF.tree.Adj (.inl U) (.inr w) →
        s((.inl U : Vertex F), .inr w) ≠ s(endOf hk, wallOf hk) → (f (.inl U) ↔ f (.inr w)) by
      rintro (U | w) (U' | w') h <;> rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff] at h <;>
        obtain ⟨hxy, hne⟩ := h
      · exact absurd hxy (hF.not_adj_inl _ _)
      · exact this U w' hxy hne
      · exact (this U' w hxy.symm (by rwa [Sym2.eq_swap])).symm
      · exact absurd hxy (hF.not_adj_inr _ _)
    intro U w h hne
    obtain ⟨i, hi, hU, hw⟩ := hF.adj_inl_inr.1 h
    simp only [f, Sum.elim_inl, Sum.elim_inr, hU, hw, mem_insert_iff, mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    by_cases hik : i = k
    · subst hik
      exact absurd (congrArg₂ (fun a b => s(a, b)) (show (.inl U : Vertex F) = endOf hk from
        congrArg Sum.inl (Ends.ext hU)) (show (.inr w : Vertex F) = wallOf hk from
        congrArg Sum.inr (Walls.ext hw))) hne
    by_cases hik' : i = kᶜ
    · subst hik'
      have : k ∉ head F kᶜ := fun e => (hF.mem_head_iff hkc hk).1 e (self_mem_head hkc)
      tauto
    rw [mem_head_compl_iff hk (Ne.symm hik) fun e => hik' (by rw [e, compl_compl]), and_self]
  have hconst : ∀ x y, (hF.tree.deleteEdges {s(endOf hk, wallOf hk)}).Walk x y →
      (f x ↔ f y) := fun x y p => by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hstep _ _ h).trans (ih)
  have hfalse : ¬ f (wallOf hk) := fun h =>
    (hF.mem_head_iff hkc hk).1 (h kᶜ (by simp)) (self_mem_head hkc)
  obtain ⟨p⟩ := hreach
  exact hfalse ((hconst _ _ p).1 (self_mem_head hk))

/-- The group carries edges to edges. -/
theorem adj_smul (g : G) {x y : Vertex F} (h : hF.tree.Adj x y) :
    letI := hF.mulAction
    hF.tree.Adj (g • x) (g • y) := by
  let _ := hF.mulAction
  have key : ∀ (U : Ends F) (w : Walls F), hF.tree.Adj (.inl U) (.inr w) →
      hF.tree.Adj (g • (.inl U : Vertex F)) (g • (.inr w : Vertex F)) := fun U w h => by
    obtain ⟨k, hk, hU, hw⟩ := hF.adj_inl_inr.1 h
    refine hF.adj_inl_inr.2 ⟨g • k, hF.smul_mem g k hk, ?_, ?_⟩
    · show g • U.sides = _
      rw [hU, hF.smul_head]
    · show g • w.sides = _
      rw [hw, smul_set_insert, smul_set_singleton, smul_set_compl]
  rcases x with U | w <;> rcases y with U' | w'
  exacts [absurd h (hF.not_adj_inl _ _), key U w' h, (key U' w h.symm).symm,
    absurd h (hF.not_adj_inr _ _)]

/-- The group does not turn an edge round. -/
theorem smul_ne_of_adj (g : G) {x y : Vertex F} (h : hF.tree.Adj x y) :
    letI := hF.mulAction
    g • x ≠ y := by
  let _ := hF.mulAction
  rcases x with U | w <;> rcases y with U' | w'
  exacts [absurd h (hF.not_adj_inl _ _), Sum.inl_ne_inr, Sum.inr_ne_inl,
    absurd h (hF.not_adj_inr _ _)]

/-- The stabiliser of a point fixes a vertex. -/
theorem exists_fixed (hne : F.Nonempty) (w : W) :
    letI := hF.mulAction
    ∃ v : Vertex F, ∀ g ∈ MulAction.stabilizer G w, g • v = v := by
  let _ := hF.mulAction
  obtain ⟨k, hk, he⟩ := hF.exists_head_eq hne w
  refine ⟨endOf hk, fun g hg => congrArg Sum.inl (Ends.ext ?_)⟩
  show g • head F k = head F k
  rw [he]
  ext j
  have hg' : g • w = w := hg
  simp only [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, hF.smul_mem_iff]
  rw [inv_inv, hg']

/-- No vertex is fixed by the whole group when no member is and no choice of sides that almost
agrees with a point is invariant. -/
theorem exists_smul_ne (hmove : ∀ E ∈ F, ∃ g : G, g • E ≠ E ∧ g • E ≠ Eᶜ)
    (hfree : ∀ s ⊆ F, (∀ E ∈ F, E ∈ s ↔ Eᶜ ∉ s) → (∀ E ∈ s, ∀ E' ∈ F, E ⊆ E' → E' ∈ s) →
      (∀ g : G, ∀ E ∈ s, g • E ∈ s) → (∀ w, {E ∈ s | w ∉ E}.Finite) → False)
    (v : Vertex F) :
    letI := hF.mulAction
    ∃ g : G, g • v ≠ v := by
  let _ := hF.mulAction
  by_contra hall
  push Not at hall
  rcases v with ⟨_, k, hk, rfl⟩ | ⟨_, k, hk, rfl⟩
  · refine hfree (head F k) (fun j hj => hj.1) (fun j hj => hF.mem_head_iff hk hj)
      (fun j hj i hi h => head_mono hj hi h) (fun g j hj => ?_)
      fun w => (hF.finite_head_diff hk w).subset fun j hj => ⟨hj.1.1, fun e => hj.2 (e.1 hj.1)⟩
    have h : g • head F k = head F k := congrArg Ends.sides (Sum.inl_injective (hall g))
    exact h ▸ smul_mem_smul_set hj
  · obtain ⟨g, hg₁, hg₂⟩ := hmove k hk
    have h : g • ({k, kᶜ} : Set (Set W)) = {k, kᶜ} :=
      congrArg Walls.sides (Sum.inr_injective (hall g))
    have : g • k ∈ ({k, kᶜ} : Set (Set W)) := h ▸ smul_mem_smul_set (mem_insert k _)
    rcases this with e | e
    exacts [hg₁ e, hg₂ e]

/-- An element fixing both ends of an edge fixes its member. -/
theorem exists_mem_forall_smul_eq {x y : Vertex F} (h : hF.tree.Adj x y) :
    letI := hF.mulAction
    ∃ E ∈ F, ∀ g : G, g • x = x → g • y = y → g • E = E := by
  let _ := hF.mulAction
  have key : ∀ (U : Ends F) (w : Walls F), hF.tree.Adj (.inl U) (.inr w) →
      ∃ E ∈ F, ∀ g : G, g • (.inl U : Vertex F) = .inl U → g • (.inr w : Vertex F) = .inr w →
        g • E = E := fun U w h => by
    obtain ⟨k, hk, hU, hw⟩ := hF.adj_inl_inr.1 h
    refine ⟨k, hk, fun g hx hy => ?_⟩
    have hs : g • U.sides = U.sides := congrArg Ends.sides (Sum.inl_injective hx)
    have ht : g • w.sides = w.sides := congrArg Walls.sides (Sum.inr_injective hy)
    rw [hU] at hs
    rw [hw] at ht
    have h1 : g • k ∈ head F k := hs ▸ smul_mem_smul_set (self_mem_head hk)
    have : g • k ∈ ({k, kᶜ} : Set (Set W)) := ht ▸ smul_mem_smul_set (mem_insert k _)
    rcases this with e | e
    · exact e
    · exact absurd (e ▸ h1) ((hF.mem_head_iff hk hk).1 (self_mem_head hk))
  rcases x with U | w <;> rcases y with U' | w'
  · exact absurd h (hF.not_adj_inl _ _)
  · exact key U w' h
  · exact (key U' w h.symm).imp fun E hE => ⟨hE.1, fun g hx hy => hE.2 g hy hx⟩
  · exact absurd h (hF.not_adj_inr _ _)

end IsNestedFamily

end TorusTheorem
