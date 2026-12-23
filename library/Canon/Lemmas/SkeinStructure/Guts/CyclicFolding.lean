/-
Finite folded graphs with cyclic image in the free group.
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Finite folded graphs with cyclic image

A finite graph labelled by the letters of a free group, so that at a vertex each letter leads to
one vertex at most, reads closed reduced walks as reduced words.  If every vertex has two letters
and the closed walks at a vertex lie in a cyclic subgroup, then that vertex has only two letters.

## Main results

* `SkeinStructure.Guts.exists_closed_walk`: every letter starts a closed reduced walk.
* `SkeinStructure.Guts.eq_or_eq_of_closed_walks_mem_zpowers`: at most two letters at a vertex.
-/

open FreeGroup

namespace SkeinStructure.Guts

variable {V α : Type*}

/-- Closed reduced walks start with every letter at a vertex, when every vertex has two. -/
theorem exists_closed_walk [Finite V] {step : V → α × Bool → Option V}
    (hsymm : ∀ v w l, step v l = some w → step w (l.1, !l.2) = some v)
    (htwo : ∀ v, ∃ l l', l ≠ l' ∧ (step v l).isSome ∧ (step v l').isSome)
    {v : V} {l : α × Bool} (hl : (step v l).isSome) :
    ∃ L, IsReduced (l :: L) ∧ (l :: L).foldlM step v = some v := by
  classical
  -- a walk without backtracking
  have hnext : ∀ e : V × (α × Bool), ∃ l', l' ≠ (e.2.1, !e.2.2) ∧ (step e.1 l').isSome := by
    rintro ⟨w, a⟩
    obtain ⟨l₁, l₂, hne, h1, h2⟩ := htwo w
    by_cases h : l₁ = (a.1, !a.2)
    · exact ⟨l₂, fun h' => hne (h.trans h'.symm), h2⟩
    · exact ⟨l₁, h, h1⟩
  choose next hnext₁ hnext₂ using hnext
  let e : ℕ → {e : V × (α × Bool) // (step e.1 e.2).isSome} := fun k => Nat.rec ⟨(v, l), hl⟩
    (fun _ p => ⟨((step p.1.1 p.1.2).get p.2, next ((step p.1.1 p.1.2).get p.2, p.1.2)),
      hnext₂ ((step p.1.1 p.1.2).get p.2, p.1.2)⟩) k
  let u : ℕ → V := fun k => (e k).1.1
  let a : ℕ → α × Bool := fun k => (e k).1.2
  have hstep : ∀ k, step (u k) (a k) = some (u (k + 1)) := fun k => (Option.some_get (e k).2).symm
  have hback : ∀ k, a (k + 1) ≠ ((a k).1, !(a k).2) := fun k => hnext₁ _
  -- its first return
  have hex : ∃ j, ∃ i < j, u i = u j := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite u
    rcases hij.lt_or_gt with h' | h'
    exacts [⟨j, i, h', h⟩, ⟨i, j, h', h.symm⟩]
  obtain ⟨i, hij, hui⟩ := Nat.find_spec hex
  set j := Nat.find hex
  have hinj : ∀ p q, p < q → q < j → u p ≠ u q := fun p q hpq hq h =>
    Nat.find_min hex hq ⟨p, hpq, h⟩
  have hfwd : ∀ n, ((List.range n).map a).foldlM step v = some (u n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, List.foldlM_append, ih, hstep]
  have hbwd : ∀ n, (invRev ((List.range n).map a)).foldlM step (u n) = some v := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa [List.range_succ, invRev, hsymm _ _ _ (hstep n)] using ih
  have hred : ∀ n, IsReduced ((List.range n).map a) := fun n => by
    refine List.isChain_iff_getElem.2 fun k hk h1 => ?_
    simp only [List.getElem_map, List.getElem_range] at h1 ⊢
    by_contra h2
    refine hback k (Prod.ext h1.symm ?_)
    revert h2
    cases (a k).2 <;> cases (a (k + 1)).2 <;> simp
  have hW : IsReduced ((List.range j).map a ++ invRev ((List.range i).map a)) := by
    refine List.isChain_append.2 ⟨hred j, isReduced_iff_reduce_eq.2 (by
      rw [reduce_invRev, (hred i).reduce_eq]), ?_⟩
    intro x hx y hy h1
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hij.ne_bot
    rw [hj'] at hx hui
    obtain _ | i' := i
    · simp [invRev] at hy
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat,
      Option.mem_def, Option.some.injEq, invRev, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.head?_cons] at hx hy
    subst hx hy
    by_contra h2
    have hae : a j' = a i' := Prod.ext h1 (by
      revert h2
      cases (a j').2 <;> cases (a i').2 <;> simp)
    have := hsymm _ _ _ (hstep i')
    rw [hui, ← hae, hsymm _ _ _ (hstep j'), Option.some.injEq] at this
    exact hinj i' j' (by omega) (by omega) this.symm
  refine ⟨(List.range (j - 1)).map (fun k => a (k + 1)) ++ invRev ((List.range i).map a), ?_⟩
  have heq : l :: ((List.range (j - 1)).map fun k => a (k + 1)) = (List.range j).map a := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, List.range_succ_eq_map]
    simp [a, e, Function.comp_def]
  rw [← List.cons_append, heq]
  refine ⟨hW, ?_⟩
  rw [List.foldlM_append, hfwd]
  simp [← hui, hbwd]

/-- A positive power of a word begins as the word does. -/
theorem head?_toWord_pow [DecidableEq α] (g : FreeGroup α) (n : ℕ) :
    (g ^ (n + 1)).toWord.head? = g.toWord.head? := by
  rw [toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
  conv_rhs => rw [← reduceCyclically.conj_conjugator_reduceCyclically g.toWord]
  rw [List.head?_append, List.head?_append, List.head?_append, List.head?_append,
    List.head?_flatten_replicate (by simp)]

/-- **A vertex whose closed walks have cyclic image has two letters only.** -/
theorem eq_or_eq_of_closed_walks_mem_zpowers [Finite V] {step : V → α × Bool → Option V}
    (hsymm : ∀ v w l, step v l = some w → step w (l.1, !l.2) = some v)
    (htwo : ∀ v, ∃ l l', l ≠ l' ∧ (step v l).isSome ∧ (step v l').isSome)
    {v : V} {g : FreeGroup α}
    (hcyc : ∀ L, IsReduced L → L.foldlM step v = some v → FreeGroup.mk L ∈ Subgroup.zpowers g)
    {l₁ l₂ l₃ : α × Bool} (h₁ : (step v l₁).isSome) (h₂ : (step v l₂).isSome)
    (h₃ : (step v l₃).isSome) : l₁ = l₂ ∨ l₁ = l₃ ∨ l₂ = l₃ := by
  classical
  have key : ∀ {l}, (step v l).isSome →
      g.toWord.head? = some l ∨ g⁻¹.toWord.head? = some l := by
    intro l hl
    obtain ⟨L, hL, hw⟩ := exists_closed_walk hsymm htwo hl
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hcyc _ hL hw)
    have hword : (g ^ n).toWord = l :: L := by rw [hn, toWord_mk, hL.reduce_eq]
    rcases n with (_ | n) | n
    · simp at hword
    · left
      have := congrArg List.head? hword
      rwa [Int.ofNat_eq_natCast, zpow_natCast, head?_toWord_pow] at this
    · right
      have := congrArg List.head? hword
      rwa [zpow_negSucc, ← inv_pow, head?_toWord_pow] at this
  rcases key h₁ with a | a <;> rcases key h₂ with b | b <;> rcases key h₃ with c | c <;>
    simp_all

end SkeinStructure.Guts
