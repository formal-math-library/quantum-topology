import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.SetLegs
import Mathlib.Tactic.Abel

/-!
# Reversing some strands of Jacobi diagrams

Reversing the orientation of chosen sites, intervals or circles, reads their legs in the opposite
order and changes the sign once for every such leg; this respects STU.

## Main definitions and results

* `SkeinStructure.LoopExpansion.reverseSites`: the linear map.
* `SkeinStructure.LoopExpansion.reverseSites_of`: its value on a diagram.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {S : Type} [Fintype S]

/-- The diagram with the orders of the legs reversed at the sites `r`. -/
def reverseDiagram (r : S → Bool) (D : TangleDiagram S) : TangleDiagram S where
  V := D.V
  L := D.L
  graph := D.graph
  legs s := if r s then (D.legs s).reverse else D.legs s
  legs_nodup s := by
    split
    · exact List.nodup_reverse.2 (D.legs_nodup s)
    · exact D.legs_nodup s
  legs_disjoint s t hst := fun l h h' => D.legs_disjoint s t hst
    (by split at h <;> simpa using h) (by split at h' <;> simpa using h')
  legs_cover l := by
    obtain ⟨s, hs⟩ := D.legs_cover l
    refine ⟨s, ?_⟩
    split <;> simpa using hs
  linked_leg := D.linked_leg

/-- The number of legs at the reversed sites. -/
def reversedLegs (r : S → Bool) (D : TangleDiagram S) : ℕ :=
  ∑ s, if r s then (D.legs s).length else 0

/-- Reversed, two lists in the same order of a kind are in the same order. -/
theorem sameLegs_reverse {α : Type*} {c : SiteKind} {l l' : List α} (h : c.SameLegs l l') :
    c.SameLegs l.reverse l'.reverse := by
  cases c
  all_goals first
    | exact congrArg List.reverse h
    | exact List.IsRotated.reverse h
    | exact ((List.reverse_perm l).trans h).trans (List.reverse_perm l').symm

variable (k : Type*) [CommRing k] {κ : S → SiteKind} {r : S → Bool}

/-- Identified diagrams have identified reversals, with their signs. -/
theorem reverse_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    ((-1 : k) ^ reversedLegs r E) • of k κ (reverseDiagram r E) =
      ((-1 : k) ^ reversedLegs r D) • of k κ (reverseDiagram r D) := by
  obtain ⟨fV, g, hgraph, hlegs⟩ := h
  have hn : reversedLegs r E = reversedLegs r D := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(hlegs s).perm.length_eq, List.length_map]
  rw [hn]
  refine congrArg (fun z => ((-1 : k) ^ reversedLegs r D) • z)
    (of_iso ⟨fV, g, hgraph, fun s => ?_⟩)
  show (κ s).SameLegs (if r s then _ else _)
    ((if r s then (D.legs s).reverse else D.legs s).map g)
  by_cases hs : r s = true
  · rw [if_pos hs, if_pos hs, List.map_reverse]
    exact sameLegs_reverse (hlegs s)
  · rw [if_neg hs, if_neg hs]
    exact hlegs s

omit [Fintype S] in
/-- Exchanging two neighbouring legs and then removing one of them is removing it. -/
theorem removeLeg_map_swap (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂) (t : S) :
    ((D.legs t).map (Equiv.swap p q)).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
      (D.legs t).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) := by
  classical
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup s
  by_cases ht : t = s
  · subst ht
    have hfix : ∀ x, x ∈ l₁ ∨ x ∈ l₂ → Equiv.swap p q x = x := by
      intro x hx
      obtain ⟨-, h2, hdis⟩ := List.nodup_append.mp hnd
      rw [List.nodup_cons, List.nodup_cons] at h2
      rcases hx with hx | hx
      · exact Equiv.swap_apply_of_ne_of_ne (hdis x hx p (by simp)) (hdis x hx q (by simp))
      · exact Equiv.swap_apply_of_ne_of_ne
          (fun e => h2.1 (List.mem_cons_of_mem _ (e ▸ hx))) (fun e => h2.2.1 (e ▸ hx))
    have h1 : l₁.map (Equiv.swap p q) = l₁ :=
      (List.map_congr_left fun x hx => hfix x (Or.inl hx)).trans (List.map_id' l₁)
    have h2 : l₂.map (Equiv.swap p q) = l₂ :=
      (List.map_congr_left fun x hx => hfix x (Or.inr hx)).trans (List.map_id' l₂)
    rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, h1, h2]
    simp [hpq]
  · refine congrArg (List.filterMap _) ((List.map_congr_left fun x hx => ?_).trans
      (List.map_id' _))
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => D.legs_disjoint t s ht (e ▸ hx) (by rw [hl]; simp))
      fun e => D.legs_disjoint t s ht (e ▸ hx) (by rw [hl]; simp)

/-- Reversal turns STU at a reversed site into STU, because one leg is lost. -/
theorem reverse_stu (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    ((-1 : k) ^ reversedLegs r (D.fuse p q hpq)) • of k κ (reverseDiagram r (D.fuse p q hpq)) =
      ((-1 : k) ^ reversedLegs r D) • of k κ (reverseDiagram r D) -
        ((-1 : k) ^ reversedLegs r (D.permLegs (Equiv.swap p q))) •
          of k κ (reverseDiagram r (D.permLegs (Equiv.swap p q))) := by
  classical
  have hperm : reversedLegs r (D.permLegs (Equiv.swap p q)) = reversedLegs r D := by
    refine Finset.sum_congr rfl fun t _ => ?_
    exact congrArg (fun n => if r t then n else 0) (List.length_map (Equiv.swap p q))
  have hlen : ∀ t, ((D.fuse p q hpq).legs t).length + (if t = s then 1 else 0) =
      (D.legs t).length := by
    intro t
    have e : ((D.fuse p q hpq).legs t).length = ((D.legs t).filter fun l => l ≠ q).length := by
      show ((D.legs t).filterMap _).length = _
      show ((D.legs t).filterMap fun l =>
        if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).length = _
      induction D.legs t with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a = q
        · rw [List.filterMap_cons_none (by simp [ha]), List.filter_cons_of_neg (by simp [ha]), ih]
        · rw [List.filterMap_cons_some (dif_pos ha), List.filter_cons_of_pos (by simp [ha]),
            List.length_cons, List.length_cons, ih]
    rw [e]
    have hcount : ((D.legs t).filter fun l => l ≠ q).length + (D.legs t).count q =
        (D.legs t).length := by
      induction D.legs t with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a = q
        · subst ha; simp [← ih]; omega
        · simp [ha, ← ih]; omega
    rw [← hcount]
    congr 1
    by_cases ht : t = s
    · subst ht
      rw [if_pos rfl, List.count_eq_one_of_mem (D.legs_nodup t) (by rw [hl]; simp)]
    · rw [if_neg ht, List.count_eq_zero_of_not_mem]
      exact fun hm => D.legs_disjoint t s ht hm (by rw [hl]; simp)
  have hfuse : reversedLegs r D = reversedLegs r (D.fuse p q hpq) + if r s then 1 else 0 := by
    rw [reversedLegs, reversedLegs,
      ← Finset.sum_ite_eq' Finset.univ s (fun t => if r t then 1 else 0)
      |>.trans (if_pos (Finset.mem_univ s)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hlen t
    by_cases ht : t = s
    · subst ht
      rw [if_pos rfl] at this ⊢
      split <;> omega
    · rw [if_neg ht] at this ⊢
      split <;> omega
  rw [hperm]
  by_cases h : r s = true
  · rw [hfuse, if_pos h, pow_succ, mul_smul, mul_smul, neg_smul, neg_smul, one_smul, one_smul,
      ← smul_sub]
    refine congrArg (fun z => ((-1 : k) ^ reversedLegs r (D.fuse p q hpq)) • z) ?_
    have hl' : (reverseDiagram r (D.permLegs (Equiv.swap p q))).legs s =
        (l₂.reverse.map (Equiv.swap p q)) ++ p :: q :: (l₁.reverse.map (Equiv.swap p q)) := by
      refine (if_pos h).trans ((congrArg (fun l => (l.map (Equiv.swap p q)).reverse) hl).trans ?_)
      simp [List.map_reverse]
    have e := of_stu (k := k) (reverseDiagram r (D.permLegs (Equiv.swap p q))) hpq hs hl'
    have e1 : (reverseDiagram r (D.permLegs (Equiv.swap p q))).permLegs (Equiv.swap p q) =
        reverseDiagram r D := by
      refine mk_legs_congr _ (funext fun t => ?_) ..
      show (if r t then ((D.legs t).map (Equiv.swap p q)).reverse
          else (D.legs t).map (Equiv.swap p q)).map (Equiv.swap p q) = _
      by_cases ht : r t = true <;>
        simp [ht, List.map_reverse, List.map_map, Function.comp_def, Equiv.swap_apply_self]
    have e2 : of k κ ((reverseDiagram r (D.permLegs (Equiv.swap p q))).fuse p q hpq) =
        of k κ (reverseDiagram r (D.fuse p q hpq)) := by
      refine congrArg (of k κ) (mk_legs_congr _ (funext fun t => ?_) ..)
      show (if r t then ((D.legs t).map (Equiv.swap p q)).reverse
          else (D.legs t).map (Equiv.swap p q)).filterMap
            (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
        if r t then ((D.legs t).filterMap
            fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).reverse
          else (D.legs t).filterMap
            fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none
      rw [← removeLeg_map_swap D s l₁ l₂ p q hpq hl t]
      by_cases ht : r t = true <;> simp [ht, List.filterMap_reverse]
    rw [← e2, e, e1]
    abel
  · rw [hfuse, if_neg h, Nat.add_zero, ← smul_sub]
    refine congrArg (fun z => ((-1 : k) ^ reversedLegs r (D.fuse p q hpq)) • z) ?_
    have hl' : (reverseDiagram r D).legs s = l₁ ++ p :: q :: l₂ := by
      show (if r s then _ else D.legs s) = _
      rw [if_neg h, hl]
    have e := of_stu (k := k) (reverseDiagram r D) hpq hs hl'
    have e1 : (reverseDiagram r D).permLegs (Equiv.swap p q) =
        reverseDiagram r (D.permLegs (Equiv.swap p q)) := by
      refine mk_legs_congr _ (funext fun t => ?_) ..
      show (if r t then (D.legs t).reverse else D.legs t).map (Equiv.swap p q) = _
      by_cases ht : r t = true <;> simp [ht, TangleDiagram.permLegs, List.map_reverse]
    have e2 : (reverseDiagram r D).fuse p q hpq = reverseDiagram r (D.fuse p q hpq) := by
      refine mk_legs_congr _ (funext fun t => ?_) ..
      show (if r t then (D.legs t).reverse else D.legs t).filterMap
          (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) = _
      by_cases ht : r t = true <;>
        simp [ht, TangleDiagram.fuse, List.filterMap_reverse]
    rw [← e2, e, e1]

/-- The linear map that reverses the sites `r`, with a sign for each of their legs. -/
def reverseSites (κ : S → SiteKind) (r : S → Bool)
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  TangleSpace.lift (fun D => ((-1 : k) ^ reversedLegs r D) • of k κ (reverseDiagram r D))
    (fun _ _ h => reverse_iso k h)
    (fun D v i j hij => by
      rw [← smul_neg]
      exact congrArg (fun z => ((-1 : k) ^ reversedLegs r D) • z)
        (of_swapSlots (reverseDiagram r D) v hij))
    (fun D v w hD hvw => by
      refine Eq.trans ?_ (smul_add _ _ _)
      exact congrArg (fun z => ((-1 : k) ^ reversedLegs r D) • z)
        (of_ihx (reverseDiagram r D) hD hvw))
    (fun D s l₁ l₂ p q hpq hs hl => reverse_stu k D s l₁ l₂ p q hpq hs hl)
    (fun _ s _ hs _ => absurd hs (hκ s))

/-- The value of the reversal on a diagram. -/
theorem reverseSites_of (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (D : TangleDiagram S) :
    reverseSites k κ r hκ (of k κ D) =
      ((-1 : k) ^ reversedLegs r D) • of k κ (reverseDiagram r D) :=
  lift_of _ _ _ _ _ _ D

end SkeinStructure.LoopExpansion
