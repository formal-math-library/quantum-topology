/-
The tree of a nested family on the ends of its members.
-/
import Canon.Lemmas.TorusTheorem.NestedFamily

/-!
# The tree on the ends of a nested family

When no translate of a member is its complement, the walls of the dual tree of a nested family can
be left out: the heads of a member and of its complement are adjacent, and the group still acts
without inversion.  The side of a member is constant along every other edge.

## Main definitions

* `TorusTheorem.IsNestedFamily.endsTree`: the tree on the ends.

## Main results

* `TorusTheorem.IsNestedFamily.isTree_endsTree`
* `TorusTheorem.IsNestedFamily.eq_of_adj_endsTree`: the member of an edge is unique.
* `TorusTheorem.IsNestedFamily.exists_ends_eq`: the members at a point are those at an end.
-/

open Set
open scoped Pointwise

universe u v

namespace TorusTheorem

namespace IsNestedFamily

open NestedFamily

variable {W : Type u} {G : Type v} [Group G] [MulAction G W] {F : Set (Set W)} {k i : Set W}

/-- The graph on the ends: the heads of a member and of its complement are adjacent. -/
def endsTree (_hF : IsNestedFamily G F) : SimpleGraph (Ends F) :=
  SimpleGraph.fromRel fun U U' => ∃ k ∈ F, U.sides = head F k ∧ U'.sides = head F kᶜ

/-- The end at the head of a member. -/
def headEnd (hk : k ∈ F) : Ends F :=
  ⟨head F k, k, hk, rfl⟩

variable (hF : IsNestedFamily G F)
include hF

/-- The heads of opposite members differ. -/
theorem head_compl_ne (hk : k ∈ F) : head F k ≠ head F kᶜ := fun e =>
  (hF.mem_head_iff (hF.compl_mem k hk) hk).1 (e ▸ self_mem_head hk)
    (self_mem_head (hF.compl_mem k hk))

/-- The edges are those of the members. -/
theorem endsTree_adj {U U' : Ends F} :
    hF.endsTree.Adj U U' ↔ ∃ k ∈ F, U.sides = head F k ∧ U'.sides = head F kᶜ := by
  simp only [endsTree, SimpleGraph.fromRel_adj]
  refine ⟨?_, fun ⟨k, hk, h, h'⟩ => ⟨fun e => hF.head_compl_ne hk (h ▸ h' ▸ e ▸ rfl),
    .inl ⟨k, hk, h, h'⟩⟩⟩
  rintro ⟨-, h | ⟨k, hk, h, h'⟩⟩
  exacts [h, ⟨kᶜ, hF.compl_mem k hk, h', by rw [compl_compl]; exact h⟩]

/-- The head of a member is adjacent to that of its complement. -/
theorem endsTree_adj_headEnd (hk : k ∈ F) :
    hF.endsTree.Adj (headEnd hk) (headEnd (hF.compl_mem k hk)) :=
  hF.endsTree_adj.2 ⟨k, hk, rfl, rfl⟩

/-- A member is told by its edge. -/
theorem eq_of_adj_endsTree (hk : k ∈ F) (hi : i ∈ F) (h : head F k = head F i)
    (h' : head F kᶜ = head F iᶜ) : k = i := by
  have hki : k ∈ head F i := h ▸ self_mem_head hk
  have hki' : k ∉ head F iᶜ := fun e =>
    (hF.mem_head_iff (hF.compl_mem k hk) hk).1 (h' ▸ e) (self_mem_head (hF.compl_mem k hk))
  by_contra hne
  rcases eq_or_ne k iᶜ with e | e
  · exact (hF.mem_head_iff hi hi).1 (self_mem_head hi) (e ▸ hki)
  · exact hki' ((mem_head_compl_iff hk hne e).2 hki)

/-- A member holds at both ends of every other edge, or at neither. -/
theorem mem_sides_iff (hk : k ∈ F) {U U' : Ends F}
    (h : hF.endsTree.Adj U U') (hne : ¬ (U = headEnd hk ∧ U' = headEnd (hF.compl_mem k hk)))
    (hne' : ¬ (U' = headEnd hk ∧ U = headEnd (hF.compl_mem k hk))) :
    k ∈ U.sides ↔ k ∈ U'.sides := by
  obtain ⟨i, hi, hU, hU'⟩ := hF.endsTree_adj.1 h
  rw [hU, hU']
  refine (mem_head_compl_iff hk (fun e => hne ?_) fun e => hne' ?_).symm
  · subst e
    exact ⟨Ends.ext hU, Ends.ext hU'⟩
  · subst e
    exact ⟨Ends.ext (hU'.trans rfl),
      Ends.ext (hU.trans (congrArg (head F) (compl_compl i)).symm)⟩

/-- The graph on the ends is a tree. -/
theorem isTree_endsTree (hne : F.Nonempty) : hF.endsTree.IsTree := by
  obtain ⟨E, hE⟩ := hne
  refine ⟨{ nonempty := ⟨headEnd hE⟩, preconnected := fun U U' => ?_ }, ?_⟩
  · -- forget the walls of the tree with walls
    let π : Vertex F → Ends F :=
      Sum.elim id fun w => headEnd w.exists_side.choose_spec.1
    have hstep : ∀ (U : Ends F) (w : Walls F), hF.tree.Adj (.inl U) (.inr w) →
        hF.endsTree.Reachable U (π (.inr w)) := by
      intro U w h
      obtain ⟨k, hk, hU, hw⟩ := hF.adj_inl_inr.1 h
      suffices ∀ c (hc : c ∈ F), w.sides = {c, cᶜ} → hF.endsTree.Reachable U (headEnd hc) from
        this _ w.exists_side.choose_spec.1 w.exists_side.choose_spec.2
      intro c hc he
      have hck : c = k ∨ c = kᶜ := by
        have : c ∈ w.sides := he ▸ mem_insert c _
        rw [hw] at this
        exact this
      rcases hck with rfl | rfl
      · rw [show headEnd hc = U from Ends.ext hU.symm]
      · exact (hF.endsTree_adj.2 ⟨k, hk, hU, rfl⟩).reachable
    have hwalk : ∀ x y, hF.tree.Walk x y → hF.endsTree.Reachable (π x) (π y) := by
      intro x y p
      induction p with
      | nil => rfl
      | @cons x y _ h _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases x with U | w <;> rcases y with V | w'
        exacts [absurd h (hF.not_adj_inl _ _), hstep U w' h, (hstep V w h.symm).symm,
          absurd h (hF.not_adj_inr _ _)]
    obtain ⟨p⟩ := (hF.isTree ⟨E, hE⟩).connected.preconnected (.inl U) (.inl U')
    exact hwalk _ _ p
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  suffices ∀ {k} (hk : k ∈ F),
      hF.endsTree.IsBridge s(headEnd hk, headEnd (hF.compl_mem k hk)) by
    intro U U' h
    obtain ⟨k, hk, hU, hU'⟩ := hF.endsTree_adj.1 h
    rw [show U = headEnd hk from Ends.ext hU,
      show U' = headEnd (hF.compl_mem k hk) from Ends.ext hU']
    exact this hk
  intro k hk
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  obtain ⟨p⟩ := hreach
  have hconst : ∀ x y,
      (hF.endsTree.deleteEdges {s(headEnd hk, headEnd (hF.compl_mem k hk))}).Walk x y →
        (k ∈ x.sides ↔ k ∈ y.sides) := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons x y _ h _ ih =>
      rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff] at h
      refine (hF.mem_sides_iff hk h.1 (fun e => h.2 ?_) fun e => h.2 ?_).trans ih
      · rw [e.1, e.2]
      · rw [e.1, e.2, Sym2.eq_swap]
  exact (hF.mem_head_iff (hF.compl_mem k hk) hk).1 ((hconst _ _ p).1 (self_mem_head hk))
    (self_mem_head (hF.compl_mem k hk))

/-- The members at a point are those at an end. -/
theorem exists_ends_eq (hne : F.Nonempty) (w : W) :
    ∃ U : Ends F, U.sides = {j ∈ F | w ∈ j} := by
  obtain ⟨k, hk, h⟩ := hF.exists_head_eq hne w
  exact ⟨headEnd hk, h⟩

/-- The action of the group on the ends. -/
@[implicit_reducible]
def endsAction : MulAction G (Ends F) where
  smul g U := ⟨g • U.sides, by
    obtain ⟨k, hk, h⟩ := U.exists_side
    exact ⟨g • k, hF.smul_mem g k hk, by rw [h, hF.smul_head]⟩⟩
  one_smul U := Ends.ext (one_smul _ _)
  mul_smul g h U := Ends.ext (mul_smul _ _ _)

/-- The group carries edges to edges. -/
theorem endsTree_adj_smul (g : G) {U U' : Ends F} (h : hF.endsTree.Adj U U') :
    letI := hF.endsAction
    hF.endsTree.Adj (g • U) (g • U') := by
  let _ := hF.endsAction
  obtain ⟨k, hk, hU, hU'⟩ := hF.endsTree_adj.1 h
  refine hF.endsTree_adj.2 ⟨g • k, hF.smul_mem g k hk, ?_, ?_⟩
  · show g • U.sides = _
    rw [hU, hF.smul_head]
  · show g • U'.sides = _
    rw [hU', hF.smul_head, smul_set_compl]

/-- An element that fixes an edge fixes its member, and one that turns it round sends the member
to its complement. -/
theorem smul_eq_of_smul_ends (g : G) (hk : k ∈ F) (hi : i ∈ F)
    (h : g • head F k = head F i) (h' : g • head F kᶜ = head F iᶜ) : g • k = i := by
  refine hF.eq_of_adj_endsTree (hF.smul_mem g k hk) hi (by rw [← hF.smul_head, h]) ?_
  rw [← h', ← smul_set_compl, hF.smul_head]

end IsNestedFamily

end TorusTheorem
