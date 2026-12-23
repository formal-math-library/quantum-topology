/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic

/-!
# Walks of a finite multigraph given by darts

A multigraph is given by a type `D` of darts with two maps `src` and `tgt` to the vertices; a
walk is a vertex together with a list of darts, each of which starts where the previous one
ends.  This file has the end of a walk, concatenation, the finite sets of walks of a given
length and the decompositions of sums over them.

## Main definitions

* `DartWalk.endV`: the vertex at which a list of darts ends.
* `DartWalk.IsWalk`: the lists of darts that form a walk from a vertex.
* `DartWalk.walks`, `DartWalk.walksTo`: the walks of a given length, without and with a given
  end.
* `DartWalk.revWalk`: a walk traversed backwards.
-/

namespace DartWalk

variable {V D : Type*} (src tgt : D → V)

/-- The vertex reached from `v` along a list of darts: the target of the last dart, and `v` for
the empty list. -/
def endV (v : V) (l : List D) : V :=
  l.foldl (fun _ d => tgt d) v

/-- The list `l` is a walk from `v`: each dart starts where the one before it ends. -/
def IsWalk : V → List D → Prop
  | _, [] => True
  | v, d :: l => src d = v ∧ IsWalk (tgt d) l

variable {src tgt}

/-- The empty list ends where it starts. -/
@[simp] theorem endV_nil (v : V) : endV tgt v [] = v := rfl

/-- The end of a list with a first dart is the end of the rest from the target of that dart. -/
@[simp] theorem endV_cons (v : V) (d : D) (l : List D) :
    endV tgt v (d :: l) = endV tgt (tgt d) l := rfl

/-- The end of a concatenation. -/
@[simp] theorem endV_append (v : V) (a b : List D) :
    endV tgt v (a ++ b) = endV tgt (endV tgt v a) b := by
  simp [endV]

/-- The empty list is a walk from every vertex. -/
@[simp] theorem isWalk_nil (v : V) : IsWalk src tgt v [] := trivial

/-- A list with a first dart is a walk iff that dart starts at the vertex and the rest is a walk
from its target. -/
@[simp] theorem isWalk_cons (v : V) (d : D) (l : List D) :
    IsWalk src tgt v (d :: l) ↔ src d = v ∧ IsWalk src tgt (tgt d) l := Iff.rfl

/-- A concatenation is a walk iff the first part is one and the second is one from its end. -/
@[simp] theorem isWalk_append (v : V) (a b : List D) :
    IsWalk src tgt v (a ++ b) ↔ IsWalk src tgt v a ∧ IsWalk src tgt (endV tgt v a) b := by
  induction a generalizing v with
  | nil => simp
  | cons d a ih => simp [ih, and_assoc]

/-- Being a walk is decidable when vertices have decidable equality. -/
instance decidableIsWalk [DecidableEq V] : (v : V) → (l : List D) →
    Decidable (IsWalk src tgt v l)
  | _, [] => isTrue trivial
  | _, d :: l => @instDecidableAnd _ _ _ (decidableIsWalk (tgt d) l)

/-! ### Walks backwards -/

/-- A list of darts traversed backwards, `rev` sending a dart to the opposite one. -/
def revWalk (rev : D → D) (l : List D) : List D :=
  (l.map rev).reverse

/-- The backwards list of the empty list. -/
@[simp] theorem revWalk_nil (rev : D → D) : revWalk rev ([] : List D) = [] := rfl

/-- The backwards list of a list with a first dart ends in the opposite of that dart. -/
@[simp] theorem revWalk_cons (rev : D → D) (d : D) (l : List D) :
    revWalk rev (d :: l) = revWalk rev l ++ [rev d] := by
  simp [revWalk]

/-- The backwards list of a concatenation. -/
theorem revWalk_append (rev : D → D) (a b : List D) :
    revWalk rev (a ++ b) = revWalk rev b ++ revWalk rev a := by
  simp [revWalk]

/-- The backwards list has the same length. -/
@[simp] theorem length_revWalk (rev : D → D) (l : List D) :
    (revWalk rev l).length = l.length := by
  simp [revWalk]

/-- Going backwards twice gives the list back, when `rev` is an involution. -/
theorem revWalk_revWalk {rev : D → D} (h : Function.Involutive rev) (l : List D) :
    revWalk rev (revWalk rev l) = l := by
  simp [revWalk, List.map_reverse, h.comp_self]

/-- A walk traversed backwards is a walk from its end to its start. -/
theorem isWalk_revWalk {rev : D → D} (hs : ∀ d, src (rev d) = tgt d)
    (ht : ∀ d, tgt (rev d) = src d) {v : V} {l : List D} (h : IsWalk src tgt v l) :
    IsWalk src tgt (endV tgt v l) (revWalk rev l) ∧
      endV tgt (endV tgt v l) (revWalk rev l) = v := by
  induction l generalizing v with
  | nil => simp
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := (isWalk_cons v d l).mp h
    obtain ⟨h1, h2⟩ := ih hl
    simp [h1, h2, hs, ht, hd]

/-! ### Finite sets of walks -/

section Finite

variable [Fintype D] [DecidableEq D]

/-- All lists of darts of length `n`. -/
def lists : ℕ → Finset (List D)
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun d => (lists n).image (d :: ·)

/-- A list is among the lists of length `n` iff that is its length. -/
@[simp] theorem mem_lists {n : ℕ} {l : List D} : l ∈ lists n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [lists]
  | succ n ih => cases l <;> simp [lists, ih]

/-- A sum over the lists of length `n + 1`, split at the first dart. -/
theorem sum_lists_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List D → M) :
    ∑ l ∈ lists (n + 1), f l = ∑ d, ∑ l ∈ lists n, f (d :: l) := by
  rw [lists, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun d _ =>
      Finset.sum_image fun a _ b _ h => (List.cons_eq_cons.mp h).2
  · intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨y, -, rfl⟩ ⟨z, -, hz⟩
    exact hab (List.cons_eq_cons.mp hz).1.symm

variable [DecidableEq V] (src tgt)

/-- The walks of length `n` from `v`. -/
def walks (v : V) (n : ℕ) : Finset (List D) :=
  (lists n).filter (IsWalk src tgt v)

/-- The walks of length `n` from `v` to `w`. -/
def walksTo (v w : V) (n : ℕ) : Finset (List D) :=
  (walks src tgt v n).filter fun l => endV tgt v l = w

variable {src tgt}

/-- Membership in the walks of length `n`. -/
@[simp] theorem mem_walks {v : V} {n : ℕ} {l : List D} :
    l ∈ walks src tgt v n ↔ l.length = n ∧ IsWalk src tgt v l := by
  simp [walks]

/-- Membership in the walks of length `n` with a given end. -/
@[simp] theorem mem_walksTo {v w : V} {n : ℕ} {l : List D} :
    l ∈ walksTo src tgt v w n ↔ l.length = n ∧ IsWalk src tgt v l ∧ endV tgt v l = w := by
  simp [walksTo, and_assoc]

/-- A sum over the walks of length `0`. -/
theorem sum_walks_zero {M : Type*} [AddCommMonoid M] (v : V) (f : List D → M) :
    ∑ l ∈ walks src tgt v 0, f l = f [] := by
  simp [walks, lists, Finset.filter_singleton]

/-- A sum over the walks of length `n + 1`, split at the first dart. -/
theorem sum_walks_succ {M : Type*} [AddCommMonoid M] (v : V) (n : ℕ) (f : List D → M) :
    ∑ l ∈ walks src tgt v (n + 1), f l =
      ∑ d with src d = v, ∑ l ∈ walks src tgt (tgt d) n, f (d :: l) := by
  rw [walks, Finset.sum_filter, sum_lists_succ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [walks]
  split_ifs with h
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => by simp [h]
  · exact Finset.sum_eq_zero fun l _ => by simp [h]

end Finite

end DartWalk
