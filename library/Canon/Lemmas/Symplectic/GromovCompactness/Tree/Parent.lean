/-
Rooted trees given by parent maps.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Card

/-!
# Rooted trees given by parent maps

The bubble tree of a sequence of curves is found from its root: every vertex but the root has a
parent, nearer to the root.  This file makes a tree of such data and describes the two sides of an
edge, over which the energies of a limit are summed.

## Main definitions

* `Symplectic.GromovCompactness.IsRootedBy parent root rank`: the data.
* `Symplectic.GromovCompactness.parentGraph parent root`: the graph.
* `Symplectic.GromovCompactness.IsBelow parent root c v`: `v` is in the branch at `c`.

## Main results

* `IsRootedBy.isTree`, `IsRootedBy.connected_induce`: the graph is a tree, and a set of vertices
  with the root that is closed under parents spans a subtree.
* `IsRootedBy.reachable_child_iff`, `IsRootedBy.reachable_parent_iff`: the two sides of an edge.
* `IsRootedBy.sum_below`, `IsRootedBy.eq_sum_below`: branch sums and the recursion that they solve.
-/

namespace Symplectic.GromovCompactness

variable {V : Type*}

/-- Every vertex other than `root` has a parent of smaller rank. -/
def IsRootedBy (parent : V → V) (root : V) (rank : V → ℕ) : Prop :=
  ∀ v, v ≠ root → rank (parent v) < rank v

/-- The graph in which each vertex other than the root is joined to its parent. -/
def parentGraph (parent : V → V) (root : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w => v ≠ root ∧ parent v = w

/-- The vertex `v` lies in the branch at `c`: its ancestors, itself included, contain `c`. -/
def IsBelow (parent : V → V) (root c v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ≠ root ∧ parent a = b) v c

variable {parent : V → V} {root : V} {rank : V → ℕ} {c v w : V}

/-- A parent is not its child. -/
theorem IsRootedBy.parent_ne (h : IsRootedBy parent root rank) (hv : v ≠ root) : parent v ≠ v :=
  fun he => lt_irrefl (rank v) (by simpa [he] using h v hv)

/-- Neighbours are parent and child. -/
theorem IsRootedBy.adj_iff (h : IsRootedBy parent root rank) :
    (parentGraph parent root).Adj v w ↔
      v ≠ root ∧ parent v = w ∨ w ≠ root ∧ parent w = v := by
  rw [parentGraph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp ?_
  rintro (⟨hv, rfl⟩ | ⟨hw, rfl⟩)
  · exact (h.parent_ne hv).symm
  · exact h.parent_ne hw

/-- A vertex other than the root is joined to its parent. -/
theorem IsRootedBy.adj_parent (h : IsRootedBy parent root rank) (hv : v ≠ root) :
    (parentGraph parent root).Adj v (parent v) :=
  h.adj_iff.2 (Or.inl ⟨hv, rfl⟩)

/-- Below `c` the ranks are at least that of `c`. -/
theorem IsBelow.rank_le (hb : IsBelow parent root c v) (h : IsRootedBy parent root rank) :
    rank c ≤ rank v := by
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head a b hab _ ih => exact ih.trans (hab.2 ▸ (h a hab.1).le)

/-- A vertex lies in its own branch. -/
theorem isBelow_refl (c : V) : IsBelow parent root c c :=
  Relation.ReflTransGen.refl

/-- A child of a vertex below `c` is below `c`. -/
theorem IsBelow.of_parent (hv : v ≠ root) (hb : IsBelow parent root c (parent v)) :
    IsBelow parent root c v :=
  Relation.ReflTransGen.head ⟨hv, rfl⟩ hb

/-- A vertex below `c` is `c` or has its parent below `c`. -/
theorem IsBelow.eq_or_parent (hb : IsBelow parent root c v) :
    v = c ∨ v ≠ root ∧ IsBelow parent root c (parent v) :=
  (Relation.ReflTransGen.cases_head hb).imp id fun ⟨_, hab, hbc⟩ => ⟨hab.1, hab.2 ▸ hbc⟩

/-- The parent of `c` is not below `c`. -/
theorem IsRootedBy.not_isBelow_parent (h : IsRootedBy parent root rank) (hc : c ≠ root) :
    ¬IsBelow parent root c (parent c) := fun hb => (hb.rank_le h).not_gt (h c hc)

/-- The root is below no other vertex. -/
theorem not_isBelow_root (hc : c ≠ root) : ¬IsBelow parent root c root := fun hb =>
  hb.eq_or_parent.elim (fun he => hc he.symm) fun h => h.1 rfl

/-- Every vertex is below the root. -/
theorem IsRootedBy.isBelow_root (h : IsRootedBy parent root rank) (v : V) :
    IsBelow parent root root v := by
  induction hk : rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rcases eq_or_ne v root with rfl | hv
    · exact isBelow_refl _
    · exact .of_parent hv (ih _ (hk ▸ h v hv) _ rfl)

/-- From a vertex below `c` one reaches `c` without the edge above `c`. -/
theorem IsBelow.reachable_deleteEdges (hb : IsBelow parent root c v)
    (h : IsRootedBy parent root rank) (hc : c ≠ root) :
    ((parentGraph parent root).deleteEdges {s(c, parent c)}).Reachable v c := by
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl => exact .rfl
  | @head a b hab hbc ih =>
    rcases eq_or_ne a c with rfl | hac
    · exact .rfl
    · refine (SimpleGraph.Adj.reachable ?_).trans ih
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨h.adj_iff.2 (Or.inl hab), fun he => ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hac h1
      · have h3 : rank b < rank a := hab.2 ▸ h a hab.1
        exact lt_asymm h3 (h1 ▸ h2 ▸ h c hc)

/-- Without the edge above `c` one does not leave the branch at `c`. -/
theorem IsRootedBy.isBelow_of_walk (h : IsRootedBy parent root rank) {x y : V}
    (p : ((parentGraph parent root).deleteEdges {s(c, parent c)}).Walk x y)
    (hx : IsBelow parent root c x) : IsBelow parent root c y := by
  induction p with
  | nil => exact hx
  | @cons a b _ hadj _ ih =>
    refine ih ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
    rcases h.adj_iff.1 hadj.1 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · refine hx.eq_or_parent.elim (fun he => absurd ?_ hadj.2) And.right
      rw [he]
    · exact .of_parent hb hx

/-- The side of the edge above `c` that contains `c` is the branch at `c`. -/
theorem IsRootedBy.reachable_child_iff (h : IsRootedBy parent root rank) (hc : c ≠ root) :
    ((parentGraph parent root).deleteEdges {s(parent c, c)}).Reachable c v ↔
      IsBelow parent root c v := by
  rw [Sym2.eq_swap]
  exact ⟨fun ⟨p⟩ => h.isBelow_of_walk p (isBelow_refl c),
    fun hb => (hb.reachable_deleteEdges h hc).symm⟩

/-- A vertex outside the branch at `c` reaches the root without the edge above `c`. -/
theorem IsRootedBy.reachable_root_of_not_isBelow (h : IsRootedBy parent root rank) (v : V)
    (hv : ¬IsBelow parent root c v) :
    ((parentGraph parent root).deleteEdges {s(c, parent c)}).Reachable v root := by
  induction hk : rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rcases eq_or_ne v root with rfl | hvr
    · exact .rfl
    · have hvc : v ≠ c := fun he => hv (he ▸ isBelow_refl v)
      have hpv : ¬IsBelow parent root c (parent v) := fun hb => hv (.of_parent hvr hb)
      refine (SimpleGraph.Adj.reachable ?_).trans (ih _ (hk ▸ h v hvr) _ hpv rfl)
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨h.adj_parent hvr, fun he => ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hvc h1
      · exact hpv (h2 ▸ isBelow_refl (parent v))

/-- The side of the edge above `c` that contains the parent is the rest of the tree. -/
theorem IsRootedBy.reachable_parent_iff (h : IsRootedBy parent root rank) (hc : c ≠ root) :
    ((parentGraph parent root).deleteEdges {s(c, parent c)}).Reachable (parent c) v ↔
      ¬IsBelow parent root c v := by
  refine ⟨fun ⟨p⟩ hb => h.not_isBelow_parent hc (h.isBelow_of_walk p.reverse hb), fun hv => ?_⟩
  exact (h.reachable_root_of_not_isBelow _ (h.not_isBelow_parent hc)).trans
    (h.reachable_root_of_not_isBelow v hv).symm

/-- The graph of parents is a tree. -/
theorem IsRootedBy.isTree (h : IsRootedBy parent root rank) :
    (parentGraph parent root).IsTree := by
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, ⟨root⟩⟩,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 ?_⟩
  · have key : ∀ x, (parentGraph parent root).Reachable x root := fun x => by
      induction hk : rank x using Nat.strong_induction_on generalizing x with
      | _ k ih =>
        rcases eq_or_ne x root with rfl | hx
        · exact .rfl
        · exact (h.adj_parent hx).reachable.trans (ih _ (hk ▸ h x hx) _ rfl)
    exact (key v).trans (key w).symm
  · intro v w hvw
    rw [SimpleGraph.isBridge_iff]
    rcases h.adj_iff.1 hvw with ⟨hv, rfl⟩ | ⟨hw, rfl⟩
    · exact fun hr => (h.reachable_parent_iff hv).1 hr.symm (isBelow_refl v)
    · rw [Sym2.eq_swap]
      exact fun hr => (h.reachable_parent_iff hw).1 hr (isBelow_refl w)

/-- A set with the root that is closed under parents spans a connected subgraph. -/
theorem IsRootedBy.connected_induce (h : IsRootedBy parent root rank) {A : Set V}
    (hroot : root ∈ A) (hA : ∀ v ∈ A, v ≠ root → parent v ∈ A) :
    ((parentGraph parent root).induce A).Connected := by
  have key : ∀ x : A, ((parentGraph parent root).induce A).Reachable x ⟨root, hroot⟩ := fun x => by
    induction hk : rank x.1 using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      obtain ⟨x, hx⟩ := x
      rcases eq_or_ne x root with rfl | hxr
      · exact .rfl
      · refine (SimpleGraph.Adj.reachable (G := (parentGraph parent root).induce A)
          (v := ⟨parent x, hA x hx hxr⟩) ?_).trans (ih _ (hk ▸ h x hxr) _ rfl)
        simpa using h.adj_parent hxr
  exact (SimpleGraph.connected_iff _).2
    ⟨fun v w => (key v).trans (key w).symm, ⟨⟨root, hroot⟩⟩⟩

/-- The neighbours of the root are its children. -/
theorem IsRootedBy.neighborSet_root (h : IsRootedBy parent root rank) :
    (parentGraph parent root).neighborSet root = {w | w ≠ root ∧ parent w = root} := by
  ext w
  simp [h.adj_iff]

/-- The neighbours of another vertex are its parent and its children. -/
theorem IsRootedBy.neighborSet_of_ne (h : IsRootedBy parent root rank) (hv : v ≠ root) :
    (parentGraph parent root).neighborSet v =
      insert (parent v) {w | w ≠ root ∧ parent w = v} := by
  ext w
  simp [h.adj_iff, hv, eq_comm]

/-- A vertex other than the root has one neighbour more than it has children. -/
theorem IsRootedBy.ncard_neighborSet [Finite V] (h : IsRootedBy parent root rank)
    (hv : v ≠ root) :
    ((parentGraph parent root).neighborSet v).ncard =
      {w | w ≠ root ∧ parent w = v}.ncard + 1 := by
  rw [h.neighborSet_of_ne hv, Set.ncard_insert_of_notMem ?_ (Set.toFinite _)]
  rintro ⟨hp, he⟩
  have := h (parent v) hp
  rw [he] at this
  exact lt_asymm (h v hv) this

section Sum

variable [Fintype V] {R : Type*} [AddCommMonoid R]

open Classical in
/-- **A branch sum** is the value at the vertex and the sums over the branches of its children. -/
theorem IsRootedBy.sum_below (h : IsRootedBy parent root rank) (f : V → R) (v : V) :
    ∑ x with IsBelow parent root v x, f x =
      f v + ∑ w with w ≠ root ∧ parent w = v, ∑ x with IsBelow parent root w x, f x := by
  set K : Finset V := Finset.univ.filter fun w => w ≠ root ∧ parent w = v with hK
  have hK' : ∀ w, w ∈ K ↔ w ≠ root ∧ parent w = v := fun w => by simp [hK]
  have hdisj : (K : Set V).PairwiseDisjoint
      fun w => Finset.univ.filter (IsBelow parent root w) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, hK'] at ha hb
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
    have key : ∀ a b : V, a ≠ root → b ≠ root → parent a = parent b →
        IsBelow parent root b a → a = b := fun a b _ hb' he hba =>
      hba.eq_or_parent.resolve_right fun h' => h.not_isBelow_parent hb' (he ▸ h'.2)
    rcases Relation.ReflTransGen.total_of_right_unique
      (fun _ _ _ h1 h2 => h1.2.symm.trans h2.2) hxa hxb with hab' | hab'
    · exact hab (key a b ha.1 hb.1 (ha.2.trans hb.2.symm) hab')
    · exact hab (key b a hb.1 ha.1 (hb.2.trans ha.2.symm) hab').symm
  have hnot : v ∉ K.biUnion fun w => Finset.univ.filter (IsBelow parent root w) := by
    simp only [Finset.mem_biUnion, hK', Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨w, ⟨hw, rfl⟩, hb⟩
    exact h.not_isBelow_parent hw hb
  have hset : Finset.univ.filter (IsBelow parent root v) =
      insert v (K.biUnion fun w => Finset.univ.filter (IsBelow parent root w)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, hK']
    refine ⟨fun hb => ?_, ?_⟩
    · induction hb using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl rfl
      | @head a b hab _ ih =>
        refine Or.inr ?_
        rcases ih with rfl | ⟨w, hw, hwb⟩
        · exact ⟨a, ⟨hab.1, hab.2⟩, isBelow_refl a⟩
        · exact ⟨w, hw, .of_parent hab.1 (hab.2 ▸ hwb)⟩
    · rintro (rfl | ⟨w, ⟨hw, rfl⟩, hwx⟩)
      · exact isBelow_refl _
      · exact Relation.ReflTransGen.tail hwx ⟨hw, rfl⟩
  rw [hset, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]

open Classical in
/-- A function that satisfies the recursion of branch sums is the branch sum. -/
theorem IsRootedBy.eq_sum_below (h : IsRootedBy parent root rank) (f g : V → R)
    (hg : ∀ v, g v = f v + ∑ w with w ≠ root ∧ parent w = v, g w) (v : V) :
    g v = ∑ x with IsBelow parent root v x, f x := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ x, rank x ≤ N :=
    ⟨Finset.univ.sup rank, fun x => Finset.le_sup (Finset.mem_univ x)⟩
  induction hk : N - rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [hg v, h.sum_below f v]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hwr, hwv⟩ := (Finset.mem_filter.1 hw).2
    have h1 := h w hwr
    have h2 := hN w
    rw [hwv] at h1
    exact ih _ (by omega) w rfl

end Sum

end Symplectic.GromovCompactness
