/-
The group of a graph of groups inside an ambient group, and its normal words.
-/
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
# Graphs of groups with vertex groups in one ambient group

The vertex groups of a graph of groups are given as subgroups of one group `K`, which has no
other meaning: a product of the vertex groups will do, or a group acting on a tree with its
stabilisers.  An edge in either direction is a dart, with a subgroup of the group at its start
and a map of it onto the subgroup of the opposite dart.  The group of the graph has the elements
of the vertex groups and the darts as generators, with the relations `a * d = d * tr d a` and
with the darts of a chosen rooted spanning tree set to the identity.

A word from a vertex is a list of steps, each a representative of a coset followed by a dart,
and a last element.  A normal word has no step that undoes the one before it.  The vertex groups
and the darts move normal words, which gives an action of the group of the graph on the normal
words from the root.

## Main definitions

* `LowDimensionalTopology.GraphGroup`, `LowDimensionalTopology.GraphGroup.Group`.
* `LowDimensionalTopology.GraphGroup.act`: an element moved along a word.
* `LowDimensionalTopology.GraphGroup.IsNormal`: normal words.

## Main results

* `LowDimensionalTopology.GraphGroup.act_mul`, `LowDimensionalTopology.GraphGroup.isNormal_act`.
* `LowDimensionalTopology.GraphGroup.push_push`: a dart and its opposite undo each other on normal words.
-/

noncomputable section

namespace LowDimensionalTopology

universe u

/-- A graph of groups with its vertex groups in one group, with a rooted spanning tree. -/
structure GraphGroup (K : Type u) [Group K] (V D : Type) where
  /-- The start of a dart. -/
  src : D → V
  /-- The opposite dart. -/
  rev : D → D
  /-- The opposite of the opposite. -/
  rev_rev : ∀ d, rev (rev d) = d
  /-- A dart is not its opposite. -/
  rev_ne : ∀ d, rev d ≠ d
  /-- The group of a vertex. -/
  grp : V → Subgroup K
  /-- The subgroup of a dart in the group at its start. -/
  edge : D → Subgroup K
  /-- It lies there. -/
  edge_le : ∀ d, edge d ≤ grp (src d)
  /-- The gluing along a dart. -/
  tr : D → K → K
  /-- It goes to the subgroup of the opposite dart. -/
  tr_mem : ∀ d, ∀ a ∈ edge d, tr d a ∈ edge (rev d)
  /-- It is multiplicative there. -/
  tr_mul : ∀ d, ∀ a ∈ edge d, ∀ b ∈ edge d, tr d (a * b) = tr d a * tr d b
  /-- The opposite dart undoes it. -/
  tr_rev : ∀ d, ∀ a ∈ edge d, tr (rev d) (tr d a) = a
  /-- The root. -/
  root : V
  /-- The height in the spanning tree. -/
  rank : V → ℕ
  /-- The dart of the spanning tree that ends at a vertex. -/
  parent : (v : V) → v ≠ root → D
  /-- It ends there. -/
  src_rev_parent : ∀ v h, src (rev (parent v h)) = v
  /-- It comes from below. -/
  rank_parent : ∀ v h, rank (src (parent v h)) < rank v

namespace GraphGroup

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- The end of a dart. -/
abbrev tgt (d : D) : V := Γ.src (Γ.rev d)

/-- The end of the opposite dart is the start. -/
@[simp] theorem tgt_rev (d : D) : Γ.tgt (Γ.rev d) = Γ.src d := by rw [tgt, Γ.rev_rev]

/-- The start of the opposite dart is the end. -/
theorem src_rev (d : D) : Γ.src (Γ.rev d) = Γ.tgt d := rfl

/-- The gluing maps the identity to itself. -/
@[simp] theorem tr_one (d : D) : Γ.tr d 1 = 1 := by
  have h := Γ.tr_mul d 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact right_eq_mul.1 h

/-- The glued element lies in the group at the end. -/
theorem tr_mem_grp {d : D} {a : K} (ha : a ∈ Γ.edge d) : Γ.tr d a ∈ Γ.grp (Γ.tgt d) :=
  Γ.edge_le _ (Γ.tr_mem d a ha)

/-- The relations of the group of the graph. -/
def relations : Set (FreeGroup ((Σ v, Γ.grp v) ⊕ D)) :=
  {r | ∃ v, ∃ a b : Γ.grp v,
      r = FreeGroup.of (.inl ⟨v, a⟩) * FreeGroup.of (.inl ⟨v, b⟩) *
        (FreeGroup.of (.inl ⟨v, a * b⟩))⁻¹} ∪
    {r | ∃ d, r = FreeGroup.of (.inr d) * FreeGroup.of (.inr (Γ.rev d))} ∪
    {r | ∃ d, ∃ a : K, ∃ ha : a ∈ Γ.edge d,
      r = FreeGroup.of (.inl ⟨Γ.src d, a, Γ.edge_le d ha⟩) * FreeGroup.of (.inr d) *
        (FreeGroup.of (.inr d) * FreeGroup.of (.inl ⟨Γ.tgt d, Γ.tr d a, Γ.tr_mem_grp ha⟩))⁻¹} ∪
    {r | ∃ v h, r = FreeGroup.of (.inr (Γ.parent v h))}

/-- **The group of the graph of groups.** -/
abbrev Group : Type u := PresentedGroup Γ.relations

open Classical in
/-- The chosen representative of a coset of the subgroup of a dart, the identity for the subgroup
itself. -/
def rep (d : D) (g : K) : K :=
  if g ∈ Γ.edge d then 1 else ((QuotientGroup.mk g : K ⧸ Γ.edge d)).out

/-- An element differs from its representative by the subgroup. -/
theorem rep_inv_mul (d : D) (g : K) : (Γ.rep d g)⁻¹ * g ∈ Γ.edge d := by
  unfold rep
  split
  · simpa
  · exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

/-- The representative depends on the coset only. -/
theorem rep_mul (d : D) (g : K) {a : K} (ha : a ∈ Γ.edge d) : Γ.rep d (g * a) = Γ.rep d g := by
  unfold rep
  rw [show g * a ∈ Γ.edge d ↔ g ∈ Γ.edge d from mul_mem_cancel_right ha,
    show (QuotientGroup.mk (g * a) : K ⧸ Γ.edge d) = QuotientGroup.mk g from
      QuotientGroup.eq.2 (by simpa using inv_mem ha)]

/-- The identity represents the subgroup. -/
theorem rep_of_mem {d : D} {g : K} (hg : g ∈ Γ.edge d) : Γ.rep d g = 1 := if_pos hg

/-- Only the subgroup is represented by the identity. -/
theorem mem_of_rep_eq_one {d : D} {g : K} (h : Γ.rep d g = 1) : g ∈ Γ.edge d := by
  simpa [h] using Γ.rep_inv_mul d g

/-- A representative represents itself. -/
theorem rep_rep (d : D) (g : K) : Γ.rep d (Γ.rep d g) = Γ.rep d g := by
  conv_rhs => rw [show g = Γ.rep d g * ((Γ.rep d g)⁻¹ * g) by simp,
      Γ.rep_mul d _ (Γ.rep_inv_mul d g)]

/-- A representative of an element of the group at the start lies there. -/
theorem rep_mem {d : D} {g : K} (hg : g ∈ Γ.grp (Γ.src d)) : Γ.rep d g ∈ Γ.grp (Γ.src d) := by
  rw [show Γ.rep d g = g * ((Γ.rep d g)⁻¹ * g)⁻¹ by group]
  exact mul_mem hg (inv_mem (Γ.edge_le d (Γ.rep_inv_mul d g)))

/-- The element left over when `g` passes the step `p`. -/
def carry (g : K) (p : K × D) : K := Γ.tr p.2 ((Γ.rep p.2 (g * p.1))⁻¹ * (g * p.1))

/-- An element moved along the steps of a word: the new steps and what is left at the end. -/
def act : K → List (K × D) → List (K × D) × K
  | g, [] => ([], g)
  | g, p :: l => ((Γ.rep p.2 (g * p.1), p.2) :: (act (Γ.carry g p) l).1, (act (Γ.carry g p) l).2)

/-- The last vertex of a list of steps from a vertex. -/
def endPoint : V → List (K × D) → V
  | v, [] => v
  | _, p :: l => endPoint (Γ.tgt p.2) l

/-- The steps start at the vertex, use representatives and never turn back at once. -/
def IsReducedPath : V → List (K × D) → Prop
  | _, [] => True
  | v, p :: l => Γ.src p.2 = v ∧ p.1 ∈ Γ.grp v ∧ Γ.rep p.2 p.1 = p.1 ∧
      IsReducedPath (Γ.tgt p.2) l ∧ ∀ q ∈ l.head?, q.2 = Γ.rev p.2 → q.1 ≠ 1

/-- A normal word from a vertex: reduced steps and an element at their end. -/
def IsNormal (v : V) (w : List (K × D) × K) : Prop :=
  Γ.IsReducedPath v w.1 ∧ w.2 ∈ Γ.grp (Γ.endPoint v w.1)

/-- Moving keeps reduced steps and the last element in the groups. -/
theorem isReducedPath_act {v : V} {g : K} (hg : g ∈ Γ.grp v) {l : List (K × D)}
    (hl : Γ.IsReducedPath v l) :
    Γ.IsReducedPath v (Γ.act g l).1 ∧ Γ.endPoint v (Γ.act g l).1 = Γ.endPoint v l ∧
      (Γ.act g l).2 ∈ Γ.grp (Γ.endPoint v l) := by
  induction l generalizing v g with
  | nil => exact ⟨trivial, rfl, hg⟩
  | cons p l ih =>
    obtain ⟨hsrc, hp, hrep, hl', hback⟩ := hl
    subst hsrc
    have hgp : g * p.1 ∈ Γ.grp (Γ.src p.2) := mul_mem hg hp
    have hc : Γ.carry g p ∈ Γ.edge (Γ.rev p.2) := Γ.tr_mem _ _ (Γ.rep_inv_mul _ _)
    obtain ⟨h1, h2, h3⟩ := ih (Γ.edge_le _ hc) hl'
    refine ⟨⟨rfl, Γ.rep_mem hgp, Γ.rep_rep _ _, h1, fun q hq hqd => ?_⟩, h2, h3⟩
    cases l with
    | nil => simp [act] at hq
    | cons r l =>
      simp only [act, List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      subst hq
      obtain ⟨-, -, hr, -, -⟩ := hl'
      refine fun he => hback r rfl hqd ?_
      have h := Γ.mem_of_rep_eq_one he
      rw [show r.2 = Γ.rev p.2 from hqd] at h hr
      rw [← hr, Γ.rep_of_mem ((mul_mem_cancel_left hc).1 h)]

/-- Moving keeps normal words. -/
theorem isNormal_act {v : V} {g : K} (hg : g ∈ Γ.grp v) {w : List (K × D) × K}
    (hw : Γ.IsNormal v w) : Γ.IsNormal v ((Γ.act g w.1).1, (Γ.act g w.1).2 * w.2) := by
  obtain ⟨h1, h2, h3⟩ := Γ.isReducedPath_act hg hw.1
  exact ⟨h1, by rw [h2]; exact mul_mem h3 hw.2⟩

/-- Moving twice is moving by the product. -/
theorem act_mul {v : V} {g h : K} (hg : g ∈ Γ.grp v) (hh : h ∈ Γ.grp v) {l : List (K × D)}
    (hl : Γ.IsReducedPath v l) :
    Γ.act (g * h) l = ((Γ.act g (Γ.act h l).1).1, (Γ.act g (Γ.act h l).1).2 * (Γ.act h l).2) := by
  induction l generalizing v g h with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hsrc, hp, -, hl', -⟩ := hl
    subst hsrc
    have hb := Γ.rep_inv_mul p.2 (h * p.1)
    set b := (Γ.rep p.2 (h * p.1))⁻¹ * (h * p.1) with hb'
    have he : g * h * p.1 = g * Γ.rep p.2 (h * p.1) * b := by rw [hb']; group
    have hrep : Γ.rep p.2 (g * h * p.1) = Γ.rep p.2 (g * Γ.rep p.2 (h * p.1)) := by
      rw [he, Γ.rep_mul _ _ hb]
    have hc : Γ.carry (g * h) p = Γ.carry g (Γ.rep p.2 (h * p.1), p.2) * Γ.carry h p := by
      have ha := Γ.rep_inv_mul p.2 (g * Γ.rep p.2 (h * p.1))
      simp only [carry]
      rw [hrep, he, ← Γ.tr_mul _ _ ha _ hb]
      congr 1
      group
    simp only [act]
    have hmem : ∀ x q, Γ.carry x q ∈ Γ.grp (Γ.tgt q.2) := fun _ _ =>
      Γ.tr_mem_grp (Γ.rep_inv_mul _ _)
    rw [hrep, hc, ih (hmem g (Γ.rep p.2 (h * p.1), p.2)) (hmem h p) hl']

/-- The identity moves nothing. -/
theorem act_one {v : V} {l : List (K × D)} (hl : Γ.IsReducedPath v l) :
    Γ.act 1 l = (l, 1) := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨-, -, hrep, hl', -⟩ := hl
    have hc : Γ.carry 1 p = 1 := by simp [carry, hrep]
    simp [act, hc, ih hl', hrep]

open Classical in
/-- A dart in front of a word: it cancels an opposite first step without a representative, else
it is a new step. -/
def push (d : D) : List (K × D) × K → List (K × D) × K
  | ([], k) => ([(1, d)], k)
  | (p :: l, k) => if p = (1, Γ.rev d) then (l, k) else ((1, d) :: p :: l, k)

/-- Pushing keeps normal words. -/
theorem isNormal_push {d : D} {w : List (K × D) × K} (hw : Γ.IsNormal (Γ.tgt d) w) :
    Γ.IsNormal (Γ.src d) (Γ.push d w) := by
  obtain ⟨l, k⟩ := w
  obtain ⟨hl, hk⟩ := hw
  cases l with
  | nil => exact ⟨⟨rfl, one_mem _, Γ.rep_of_mem (one_mem _), trivial, by simp⟩, hk⟩
  | cons p l =>
    simp only [push]
    split
    · rename_i hp
      subst hp
      exact ⟨by simpa using hl.2.2.2.1, by simpa [endPoint] using hk⟩
    · rename_i hp
      refine ⟨⟨rfl, one_mem _, Γ.rep_of_mem (one_mem _), hl, ?_⟩, hk⟩
      rintro q ⟨⟩ hq h1
      exact hp (Prod.ext h1 hq)

/-- **A dart and its opposite undo each other.** -/
theorem push_push {d : D} {w : List (K × D) × K} (hw : Γ.IsNormal (Γ.src d) w) :
    Γ.push d (Γ.push (Γ.rev d) w) = w := by
  obtain ⟨l, k⟩ := w
  cases l with
  | nil => simp [push]
  | cons p l =>
    by_cases hp : p = (1, d)
    · subst hp
      rw [show Γ.push (Γ.rev d) ((1, d) :: l, k) = (l, k) by simp [push, Γ.rev_rev]]
      cases l with
      | nil => rfl
      | cons q l =>
        have hq : q ≠ (1, Γ.rev d) := fun e => hw.1.2.2.2.2 q rfl (by rw [e]) (by rw [e])
        simp [push, hq]
    · simp [push, Γ.rev_rev, hp]

/-- **The relation of an edge on normal words.** -/
theorem act_push {d : D} {a : K} (ha : a ∈ Γ.edge d) {w : List (K × D) × K}
    (hw : Γ.IsNormal (Γ.tgt d) w) :
    ((Γ.act a (Γ.push d w).1).1, (Γ.act a (Γ.push d w).1).2 * (Γ.push d w).2) =
      Γ.push d ((Γ.act (Γ.tr d a) w.1).1, (Γ.act (Γ.tr d a) w.1).2 * w.2) := by
  have hb : Γ.tr d a ∈ Γ.edge (Γ.rev d) := Γ.tr_mem d a ha
  obtain ⟨l, k⟩ := w
  cases l with
  | nil => simp [push, act, carry, Γ.rep_of_mem ha]
  | cons p l =>
    by_cases hp : p = (1, Γ.rev d)
    · subst hp
      simp [push, act, carry, Γ.rep_of_mem hb, Γ.tr_rev d a ha]
    · have hne : ¬ ((Γ.rep p.2 (Γ.tr d a * p.1), p.2) : K × D) = (1, Γ.rev d) := fun e => hp <| by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
        have h3 := Γ.mem_of_rep_eq_one h1
        have h2' : p.2 = Γ.rev d := h2
        rw [h2'] at h3
        refine Prod.ext ?_ h2
        rw [← hw.1.2.2.1, h2', Γ.rep_of_mem ((mul_mem_cancel_left hb).1 h3)]
      simp [push, act, carry, Γ.rep_of_mem ha, hp, hne]

end GraphGroup

end LowDimensionalTopology
