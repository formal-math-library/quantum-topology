/-
Triangulations of a polygon as trees, and their flips.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Triangulations of a polygon as binary trees

A triangulated polygon with a marked bottom side is a binary tree whose leaves are the other
sides: the root is the triangle on the bottom side.  Flipping a diagonal is rotating the tree at
one node, and every flip of the set of triangles of a tree arises this way.

## Main definitions

* `SpineCalculus.PolygonFlips.PolygonTree`, `PolygonTree.tris`: trees and their sets of triangles.
* `SpineCalculus.PolygonFlips.Rot`: rotation at one node.

## Main results

* `SpineCalculus.PolygonFlips.Rot.isFlip`: rotations give flips.
* `SpineCalculus.PolygonFlips.exists_rot_of_isFlip`: flips come from rotations.
* `SpineCalculus.PolygonFlips.tris_injective`: a tree is determined by its triangles.
-/

open Finset

namespace SpineCalculus.PolygonFlips

/-- A triangulated polygon over a marked bottom side, as the tree of its triangles. -/
inductive PolygonTree : Type
  /-- A single side of the polygon. -/
  | side
  /-- A triangle with what lies over its other two sides. -/
  | join (l r : PolygonTree)

namespace PolygonTree

/-- The number of sides other than the bottom one. -/
def leaves : PolygonTree → ℕ
  | side => 1
  | join l r => l.leaves + r.leaves

/-- A tree has at least one leaf. -/
theorem leaves_pos : ∀ t : PolygonTree, 0 < t.leaves
  | side => Nat.one_pos
  | join l _ => Nat.add_pos_left l.leaves_pos _

variable {ι : Type*} [DecidableEq ι]

/-- The triangles of a tree whose first vertex is the vertex with number `a`. -/
def tris (e : ℕ → ι) : PolygonTree → ℕ → Triangles ι
  | side, _ => ∅
  | join l r, a =>
    insert {e a, e (a + l.leaves), e (a + l.leaves + r.leaves)}
      (l.tris e a ∪ r.tris e (a + l.leaves))

/-- The triangles of a tree have their vertices among the vertices of the tree. -/
theorem subset_image_of_mem_tris {e : ℕ → ι} {t : PolygonTree} {a : ℕ} {s : Finset ι}
    (h : s ∈ t.tris e a) : s ⊆ (Icc a (a + t.leaves)).image e := by
  induction t generalizing a with
  | side => simp [tris] at h
  | join l r ihl ihr =>
    simp only [tris, mem_insert, mem_union] at h
    simp only [leaves]
    obtain rfl | h | h := h
    · simp only [insert_subset_iff, singleton_subset_iff]
      refine ⟨mem_image_of_mem e ?_, mem_image_of_mem e ?_, mem_image_of_mem e ?_⟩ <;>
        simp only [mem_Icc] <;> omega
    · exact (ihl h).trans (image_subset_image (Icc_subset_Icc le_rfl (by omega)))
    · exact (ihr h).trans (image_subset_image (Icc_subset_Icc (by omega) (by omega)))

end PolygonTree

open PolygonTree

variable {ι : Type*} [DecidableEq ι] {e : ℕ → ι} {n : ℕ}

omit [DecidableEq ι] in
/-- Different numbers give different vertices. -/
theorem vertex_ne (he : Set.InjOn e (Set.Iic n)) {i j : ℕ} (hij : i ≠ j) (hi : i ≤ n)
    (hj : j ≤ n) : e i ≠ e j :=
  fun h => hij (he hi hj h)

/-- A triangle of a tree has three vertices. -/
theorem card_of_mem_tris (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {a : ℕ}
    (ht : a + t.leaves ≤ n) {s : Finset ι} (h : s ∈ t.tris e a) : #(s) = 3 := by
  induction t generalizing a with
  | side => simp [tris] at h
  | join l r ihl ihr =>
    simp only [leaves, ← add_assoc] at ht
    simp only [tris, mem_insert, mem_union] at h
    have := l.leaves_pos
    have := r.leaves_pos
    obtain rfl | h | h := h
    · exact card_eq_three.2 ⟨_, _, _, vertex_ne he (by omega) (by omega) (by omega),
        vertex_ne he (by omega) (by omega) (by omega),
        vertex_ne he (by omega) (by omega) (by omega), rfl⟩
    · exact ihl (by omega) h
    · exact ihr (by omega) h

/-- Triangles among vertices of which only the ends belong to a tree are not triangles of it. -/
theorem disjoint_tris (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {b : ℕ}
    (ht : b + t.leaves ≤ n) {V : Finset ℕ} (hn : ∀ i ∈ V, i ≤ n)
    (hV : ∀ i ∈ V, i ≤ b ∨ b + t.leaves ≤ i) {S : Triangles ι}
    (hS : ∀ s ∈ S, s ⊆ V.image e) : Disjoint (t.tris e b) S := by
  rw [disjoint_left]
  intro s hs hsS
  have hsub : s ⊆ ({e b, e (b + t.leaves)} : Finset ι) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (subset_image_of_mem_tris hs hx)
    obtain ⟨j, hj, hij⟩ := mem_image.1 (hS s hsS hx)
    rw [mem_Icc] at hi
    obtain rfl : j = i := he (hn j hj) (Set.mem_Iic.2 (by omega)) hij
    obtain h | h := hV j hj
    · simp [show j = b by omega]
    · simp [show j = b + t.leaves by omega]
  have h₂ := (card_le_card hsub).trans card_le_two
  rw [card_of_mem_tris he ht hs] at h₂
  omega

/-- Trees over parts of the boundary that follow each other have no common triangle. -/
theorem disjoint_tris_tris (he : Set.InjOn e (Set.Iic n)) {t u : PolygonTree} {b c : ℕ}
    (ht : b + t.leaves ≤ n) (hu : c + u.leaves ≤ n)
    (h : b + t.leaves ≤ c ∨ c + u.leaves ≤ b) : Disjoint (t.tris e b) (u.tris e c) :=
  disjoint_tris he ht (fun i hi => by rw [mem_Icc] at hi; omega)
    (fun i hi => by rw [mem_Icc] at hi; omega) fun _ hs => subset_image_of_mem_tris hs

/-- A triangle spanning a tree together with a vertex not in it is not a triangle of it. -/
theorem disjoint_tris_singleton (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {b : ℕ}
    (ht : b + t.leaves ≤ n) {x y z : ℕ} (hn : x ≤ n ∧ y ≤ n ∧ z ≤ n)
    (h : (x ≤ b ∨ b + t.leaves ≤ x) ∧ (y ≤ b ∨ b + t.leaves ≤ y) ∧
      (z ≤ b ∨ b + t.leaves ≤ z)) : Disjoint (t.tris e b) {{e x, e y, e z}} :=
  disjoint_tris he ht (V := {x, y, z}) (by simpa using hn) (by simpa using h)
    (by simp [image_insert])

/-- The two triangles of the quadrilateral `a`, `p`, `q`, `z` on the diagonal from `p` to `z`. -/
def quadBefore (e : ℕ → ι) (a p q z : ℕ) : Triangles ι :=
  {{e p, e q, e z}, {e p, e z, e a}}

/-- The two triangles of the quadrilateral `a`, `p`, `q`, `z` on the diagonal from `a` to `q`. -/
def quadAfter (e : ℕ → ι) (a p q z : ℕ) : Triangles ι :=
  {{e p, e q, e a}, {e q, e z, e a}}

/-- Changing the diagonal of a quadrilateral is a flip. -/
theorem isFlip_quad (he : Set.InjOn e (Set.Iic n)) {a p q z : ℕ} (h₁ : a < p) (h₂ : p < q)
    (h₃ : q < z) (hz : z ≤ n) : IsFlip (quadBefore e a p q z) (quadAfter e a p q z) := by
  refine ⟨e p, e q, e z, e a, ∅, ?_, disjoint_empty_left _, (union_empty _).symm,
    (union_empty _).symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact vertex_ne he (by omega) (by omega) (by omega)

/-- A tree meets the triangles of a quadrilateral around it in none of its triangles. -/
theorem disjoint_tris_quad (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {b a p q z : ℕ}
    (ht : b + t.leaves ≤ n) (hn : a ≤ n ∧ p ≤ n ∧ q ≤ n ∧ z ≤ n)
    (ha : a ≤ b ∨ b + t.leaves ≤ a) (hp : p ≤ b ∨ b + t.leaves ≤ p)
    (hq : q ≤ b ∨ b + t.leaves ≤ q) (hz : z ≤ b ∨ b + t.leaves ≤ z) :
    Disjoint (t.tris e b) (quadBefore e a p q z ∪ quadAfter e a p q z) :=
  disjoint_tris he ht (V := {a, p, q, z}) (by simpa using hn)
    (by simp [ha, hp, hq, hz]) fun s hs => by
    simp only [quadBefore, quadAfter, mem_union, mem_insert, mem_singleton] at hs
    obtain (rfl | rfl) | (rfl | rfl) := hs <;> simp [image_insert, insert_subset_iff]

/-- A triangle does not depend on the vertex it is read from. -/
theorem triple_rotate (x y z : ι) : ({x, y, z} : Finset ι) = {y, z, x} := by
  ext
  simp only [mem_insert, mem_singleton]
  tauto

/-- The triangles of a tree whose right child is branched. -/
theorem tris_join_right (L M R : PolygonTree) (a : ℕ) :
    (join L (join M R)).tris e a =
      L.tris e a ∪ M.tris e (a + L.leaves) ∪ R.tris e (a + L.leaves + M.leaves) ∪
        quadBefore e a (a + L.leaves) (a + L.leaves + M.leaves)
          (a + L.leaves + M.leaves + R.leaves) := by
  ext s
  simp only [tris, leaves, quadBefore, ← add_assoc, mem_insert, mem_union, mem_singleton,
    triple_rotate (e a)]
  tauto

/-- The triangles of a tree whose left child is branched. -/
theorem tris_join_left (L M R : PolygonTree) (a : ℕ) :
    (join (join L M) R).tris e a =
      L.tris e a ∪ M.tris e (a + L.leaves) ∪ R.tris e (a + L.leaves + M.leaves) ∪
        quadAfter e a (a + L.leaves) (a + L.leaves + M.leaves)
          (a + L.leaves + M.leaves + R.leaves) := by
  ext s
  simp only [tris, leaves, quadAfter, ← add_assoc, mem_insert, mem_union, mem_singleton,
    triple_rotate (e a)]
  tauto

/-- The triangles of a tree, one child at a time. -/
theorem tris_join_union (l r : PolygonTree) (a : ℕ) :
    (join l r).tris e a = l.tris e a ∪
      ({{e a, e (a + l.leaves), e (a + l.leaves + r.leaves)}} ∪ r.tris e (a + l.leaves)) := by
  ext s
  simp only [tris, mem_insert, mem_union, mem_singleton]
  tauto

/-- A left child shares no triangle with the rest of the tree. -/
theorem disjoint_tris_left (he : Set.InjOn e (Set.Iic n)) {l r : PolygonTree} {a : ℕ}
    (h : a + l.leaves + r.leaves ≤ n) : Disjoint (l.tris e a)
      ({{e a, e (a + l.leaves), e (a + l.leaves + r.leaves)}} ∪ r.tris e (a + l.leaves)) := by
  rw [disjoint_union_right]
  exact ⟨disjoint_tris_singleton he (by omega) (by omega) (by omega),
    disjoint_tris_tris he (by omega) h (.inl le_rfl)⟩

/-- A right child shares no triangle with the rest of the tree. -/
theorem disjoint_tris_right (he : Set.InjOn e (Set.Iic n)) {l r : PolygonTree} {a : ℕ}
    (h : a + l.leaves + r.leaves ≤ n) : Disjoint (r.tris e (a + l.leaves))
      (l.tris e a ∪ {{e a, e (a + l.leaves), e (a + l.leaves + r.leaves)}}) := by
  rw [disjoint_union_right]
  exact ⟨disjoint_tris_tris he h (by omega) (.inr le_rfl),
    disjoint_tris_singleton he h (by omega) (by omega)⟩

/-- Rotation of a tree at one node. -/
inductive Rot : PolygonTree → PolygonTree → Prop
  /-- To the left at the root. -/
  | root (L M R : PolygonTree) : Rot (join L (join M R)) (join (join L M) R)
  /-- To the right at the root. -/
  | rootRev (L M R : PolygonTree) : Rot (join (join L M) R) (join L (join M R))
  /-- Inside the left child. -/
  | left {A B : PolygonTree} (R : PolygonTree) : Rot A B → Rot (join A R) (join B R)
  /-- Inside the right child. -/
  | right (L : PolygonTree) {A B : PolygonTree} : Rot A B → Rot (join L A) (join L B)

namespace Rot

/-- A rotation keeps the number of leaves. -/
theorem leaves_eq {A B : PolygonTree} (h : Rot A B) : A.leaves = B.leaves := by
  induction h <;> simp_all [leaves, add_assoc]

/-- A rotation flips a diagonal. -/
theorem isFlip {A B : PolygonTree} (he : Set.InjOn e (Set.Iic n)) (h : Rot A B) {a : ℕ}
    (ha : a + A.leaves ≤ n) : IsFlip (A.tris e a) (B.tris e a) := by
  induction h generalizing a with
  | root L M R =>
    simp only [leaves, ← add_assoc] at ha
    have := L.leaves_pos
    have := M.leaves_pos
    have := R.leaves_pos
    rw [tris_join_right, tris_join_left, union_comm, union_comm _ (quadAfter e _ _ _ _)]
    refine (isFlip_quad he (by omega) (by omega) (by omega) (by omega)).union ?_
    rw [disjoint_comm]
    simp only [disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply disjoint_tris_quad he <;> omega
  | rootRev L M R =>
    simp only [leaves, ← add_assoc] at ha
    have := L.leaves_pos
    have := M.leaves_pos
    have := R.leaves_pos
    rw [tris_join_right, tris_join_left, union_comm, union_comm _ (quadBefore e _ _ _ _)]
    refine (isFlip_quad he (by omega) (by omega) (by omega) (by omega)).symm.union ?_
    rw [union_comm, disjoint_comm]
    simp only [disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply disjoint_tris_quad he <;> omega
  | @left A B R h ih =>
    simp only [leaves, ← add_assoc] at ha
    rw [tris_join_union, tris_join_union, ← h.leaves_eq]
    refine (ih (by omega)).union ?_
    rw [disjoint_union_left]
    refine ⟨disjoint_tris_left he ha, ?_⟩
    rw [h.leaves_eq]
    exact disjoint_tris_left he (by rw [← h.leaves_eq]; omega)
  | @right L A B h ih =>
    simp only [leaves, ← add_assoc] at ha
    rw [tris_join_union, tris_join_union, ← h.leaves_eq, ← union_assoc, ← union_assoc,
      union_comm _ (A.tris e _), union_comm _ (B.tris e _)]
    refine (ih (by omega)).union ?_
    rw [disjoint_union_left]
    refine ⟨disjoint_tris_right he (by omega), ?_⟩
    rw [h.leaves_eq]
    exact disjoint_tris_right he (by rw [← h.leaves_eq]; omega)

end Rot

/-- A triangle on the bottom side of a tree is its root. -/
theorem eq_root_of_mem_tris (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {a : ℕ}
    (ht : a + t.leaves ≤ n) {s : Finset ι} (h : s ∈ t.tris e a) (ha : e a ∈ s)
    (hz : e (a + t.leaves) ∈ s) :
    ∃ l r, t = join l r ∧ s = {e a, e (a + l.leaves), e (a + l.leaves + r.leaves)} := by
  cases t with
  | side => simp [tris] at h
  | join l r =>
    simp only [leaves, ← add_assoc] at ht hz
    simp only [tris, mem_insert, mem_union] at h
    have := l.leaves_pos
    have := r.leaves_pos
    obtain h | h | h := h
    · exact ⟨l, r, rfl, h⟩
    · obtain ⟨i, hi, hie⟩ := mem_image.1 (subset_image_of_mem_tris h hz)
      rw [mem_Icc] at hi
      exact absurd hie (vertex_ne he (by omega) (by omega) (by omega))
    · obtain ⟨i, hi, hie⟩ := mem_image.1 (subset_image_of_mem_tris h ha)
      rw [mem_Icc] at hi
      exact absurd hie (vertex_ne he (by omega) (by omega) (by omega))

/-- A tree is determined by its triangles. -/
theorem tris_injective (he : Set.InjOn e (Set.Iic n)) {t u : PolygonTree} {a : ℕ}
    (ht : a + t.leaves ≤ n) (hl : t.leaves = u.leaves) (h : t.tris e a = u.tris e a) : t = u := by
  induction t generalizing u a with
  | side =>
    cases u with
    | side => rfl
    | join l r => exact absurd h.symm (insert_ne_empty _ _)
  | join l r ihl ihr =>
    cases u with
    | side => simp [tris] at h
    | join l' r' =>
      simp only [leaves, ← add_assoc] at hl ht
      have := l.leaves_pos
      have := r.leaves_pos
      have := l'.leaves_pos
      have := r'.leaves_pos
      have hroot : ({e a, e (a + l.leaves), e (a + l.leaves + r.leaves)} : Finset ι) ∈
          (join l' r').tris e a := by rw [← h]; simp [tris]
      obtain ⟨l₂, r₂, he₂, hs⟩ := eq_root_of_mem_tris he (by simp only [leaves]; omega) hroot
        (by simp) (by simp [leaves, ← hl, add_assoc])
      obtain ⟨rfl, rfl⟩ := PolygonTree.join.inj he₂
      have hm : l.leaves = l'.leaves := by
        have : e (a + l.leaves) ∈
            ({e a, e (a + l'.leaves), e (a + l'.leaves + r'.leaves)} : Finset ι) := by
          rw [← hs]; simp
        simp only [mem_insert, mem_singleton] at this
        obtain h' | h' | h' := this <;>
          have := he (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h' <;> omega
      rw [tris_join_union, tris_join_union, ← hm, show r'.leaves = r.leaves by omega] at h
      have d₁ := disjoint_tris_left he (r := r) ht
      have d₂ := disjoint_tris_left he (l := l') (r := r') (a := a) (by omega)
      rw [← hm, show r'.leaves = r.leaves by omega] at d₂
      have d₃ := disjoint_tris_right he (l := l) (r := r') (a := a) (by omega)
      have d₄ := disjoint_tris_right he (r := r) ht
      rw [show r'.leaves = r.leaves by omega] at d₃
      have key : ∀ s, (s ∈ l.tris e a ↔ s ∈ l'.tris e a) ∧
          (s ∈ r.tris e (a + l.leaves) ↔ s ∈ r'.tris e (a + l.leaves)) := by
        have x₁ := disjoint_tris_tris he (t := l) (u := r') (b := a) (c := a + l.leaves)
          (by omega) (by omega) (.inl le_rfl)
        have x₂ := disjoint_tris_tris he (t := l') (u := r) (b := a) (c := a + l.leaves)
          (by omega) (by omega) (by omega)
        intro s
        have hs' := congrArg (s ∈ ·) h
        simp only [mem_union, eq_iff_iff] at hs'
        simp only [disjoint_union_right] at d₁ d₂ d₃ d₄
        rw [disjoint_left] at x₁ x₂
        simp only [disjoint_left] at d₁ d₂ d₃ d₄
        grind
      rw [ihl (by omega) hm (ext fun s => (key s).1),
        ihr (by omega) (by omega) (ext fun s => (key s).2)]

/-- A flip of two triangles alone is found from the two triangles. -/
theorem IsFlip.flipPair_pair {s t : Finset ι} {B : Triangles ι} (h : IsFlip {s, t} B) :
    flipPair {s, t} s t = B := by
  obtain ⟨x, hx, y, hy, hne, -, rfl⟩ := h.exists_eq_flipPair
  simp only [mem_insert, mem_singleton] at hx hy
  obtain rfl | rfl := hx <;> obtain rfl | rfl := hy
  all_goals first
    | exact absurd rfl hne
    | rfl
    | exact flipPair_comm _ _ _

/-- Every flip of the triangles of a tree is a rotation of the tree. -/
theorem exists_rot_of_flipPair (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {a : ℕ}
    (ht : a + t.leaves ≤ n) {s u : Finset ι} (hs : s ∈ t.tris e a) (hu : u ∈ t.tris e a)
    (hne : s ≠ u) (hc : 2 ≤ #(s ∩ u)) :
    ∃ t', Rot t t' ∧ t'.tris e a = flipPair (t.tris e a) s u := by
  induction t generalizing a with
  | side => simp [tris] at hs
  | join l r ihl ihr =>
    simp only [leaves, ← add_assoc] at ht
    have hlp := l.leaves_pos
    have hrp := r.leaves_pos
    set R : Finset ι := {e a, e (a + l.leaves), e (a + l.leaves + r.leaves)} with hR
    simp only [tris, mem_insert, mem_union, ← hR] at hs hu
    -- a triangle of the left child meeting the root in a side
    have rootLeft : ∀ x ∈ l.tris e a, 2 ≤ #(x ∩ R) →
        ∃ t', Rot (join l r) t' ∧ t'.tris e a = flipPair ((join l r).tris e a) x R := by
      intro x hx hc
      have hsub : x ∩ R ⊆ {e a, e (a + l.leaves)} := by
        intro y hy
        rw [mem_inter] at hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (subset_image_of_mem_tris hx hy.1)
        rw [mem_Icc] at hi
        simp only [hR, mem_insert, mem_singleton] at hy
        obtain h | h | h := hy.2
        · simp [h]
        · simp [h]
        · exact absurd h (vertex_ne he (by omega) (by omega) (by omega))
      have heq := eq_of_subset_of_card_le hsub (card_le_two.trans hc)
      obtain ⟨P, Q, rfl, rfl⟩ := eq_root_of_mem_tris he (by omega) hx
        (mem_inter.1 (heq ▸ mem_insert_self _ _)).1
        (mem_inter.1 (heq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      refine ⟨join P (join Q r), .rootRev P Q r, ?_⟩
      simp only [leaves, ← add_assoc] at ht
      have := P.leaves_pos
      have := Q.leaves_pos
      have hq := (isFlip_quad he (a := a) (p := a + P.leaves) (q := a + P.leaves + Q.leaves)
        (z := a + P.leaves + Q.leaves + r.leaves) (by omega) (by omega) (by omega) (by omega)).symm
      have h1 : ({e a, e (a + P.leaves), e (a + P.leaves + Q.leaves)} : Finset ι) =
          {e (a + P.leaves), e (a + P.leaves + Q.leaves), e a} := triple_rotate _ _ _
      have h2 : R = {e (a + P.leaves + Q.leaves), e (a + P.leaves + Q.leaves + r.leaves), e a} := by
        rw [hR]
        simp only [leaves, ← add_assoc]
        exact triple_rotate _ _ _
      have hd : Disjoint (quadAfter e a (a + P.leaves) (a + P.leaves + Q.leaves)
          (a + P.leaves + Q.leaves + r.leaves))
          (P.tris e a ∪ Q.tris e (a + P.leaves) ∪ r.tris e (a + P.leaves + Q.leaves)) := by
        refine Disjoint.mono_left (subset_union_right
          (s₁ := quadBefore e a (a + P.leaves) (a + P.leaves + Q.leaves)
            (a + P.leaves + Q.leaves + r.leaves))) ?_
        rw [disjoint_comm]
        simp only [disjoint_union_left]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply disjoint_tris_quad he <;> omega
      rw [tris_join_left, tris_join_right, union_comm, union_comm _ (quadAfter e _ _ _ _),
        flipPair_union (by simp [quadAfter, h1]) (by simp [quadAfter, h2]) hd]
      congr 1
      rw [h1, h2]
      exact hq.flipPair_pair.symm
    -- a triangle of the right child meeting the root in a side
    have rootRight : ∀ x ∈ r.tris e (a + l.leaves), 2 ≤ #(x ∩ R) →
        ∃ t', Rot (join l r) t' ∧ t'.tris e a = flipPair ((join l r).tris e a) x R := by
      intro x hx hc
      have hsub : x ∩ R ⊆ {e (a + l.leaves), e (a + l.leaves + r.leaves)} := by
        intro y hy
        rw [mem_inter] at hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (subset_image_of_mem_tris hx hy.1)
        rw [mem_Icc] at hi
        simp only [hR, mem_insert, mem_singleton] at hy
        obtain h | h | h := hy.2
        · exact absurd h (vertex_ne he (by omega) (by omega) (by omega))
        · simp [h]
        · simp [h]
      have heq := eq_of_subset_of_card_le hsub (card_le_two.trans hc)
      obtain ⟨P, Q, rfl, rfl⟩ := eq_root_of_mem_tris he ht hx
        (mem_inter.1 (heq ▸ mem_insert_self _ _)).1
        (mem_inter.1 (heq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      refine ⟨join (join l P) Q, .root l P Q, ?_⟩
      simp only [leaves, ← add_assoc] at ht
      have := P.leaves_pos
      have := Q.leaves_pos
      have hq := isFlip_quad he (a := a) (p := a + l.leaves) (q := a + l.leaves + P.leaves)
        (z := a + l.leaves + P.leaves + Q.leaves) (by omega) (by omega) (by omega) (by omega)
      have h2 : R = {e (a + l.leaves), e (a + l.leaves + P.leaves + Q.leaves), e a} := by
        rw [hR]
        simp only [leaves, ← add_assoc]
        exact triple_rotate _ _ _
      have hd : Disjoint (quadBefore e a (a + l.leaves) (a + l.leaves + P.leaves)
          (a + l.leaves + P.leaves + Q.leaves))
          (l.tris e a ∪ P.tris e (a + l.leaves) ∪ Q.tris e (a + l.leaves + P.leaves)) := by
        refine Disjoint.mono_left (subset_union_left
          (s₂ := quadAfter e a (a + l.leaves) (a + l.leaves + P.leaves)
            (a + l.leaves + P.leaves + Q.leaves))) ?_
        rw [disjoint_comm]
        simp only [disjoint_union_left]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply disjoint_tris_quad he <;> omega
      rw [tris_join_left, tris_join_right, union_comm, union_comm _ (quadBefore e _ _ _ _),
        flipPair_union (by simp [quadBefore]) (by simp [quadBefore, h2]) hd]
      congr 1
      rw [h2]
      exact hq.flipPair_pair.symm
    -- a triangle of each child: at most one common vertex
    have across : ∀ x ∈ l.tris e a, ∀ y ∈ r.tris e (a + l.leaves), #(x ∩ y) ≤ 1 := by
      intro x hx y hy
      refine (card_le_card (t := {e (a + l.leaves)}) fun v hv => ?_).trans (card_singleton _).le
      rw [mem_inter] at hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (subset_image_of_mem_tris hx hv.1)
      obtain ⟨j, hj, hji⟩ := mem_image.1 (subset_image_of_mem_tris hy hv.2)
      rw [mem_Icc] at hi hj
      have := he (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hji
      simp [show i = a + l.leaves by omega]
    obtain rfl | hs | hs := hs <;> obtain rfl | hu | hu := hu
    · exact absurd rfl hne
    · rw [flipPair_comm]
      exact rootLeft u hu (by rwa [inter_comm])
    · rw [flipPair_comm]
      exact rootRight u hu (by rwa [inter_comm])
    · exact rootLeft s hs hc
    · obtain ⟨l', hl', hl''⟩ := ihl (by omega) hs hu
      refine ⟨join l' r, .left r hl', ?_⟩
      rw [tris_join_union, tris_join_union, hl'', ← hl'.leaves_eq,
        flipPair_union hs hu (disjoint_tris_left he ht)]
    · have := across s hs u hu
      omega
    · exact rootRight s hs hc
    · have := across u hu s hs
      rw [inter_comm] at this
      omega
    · obtain ⟨r', hr', hr''⟩ := ihr (by omega) hs hu
      refine ⟨join l r', .right l hr', ?_⟩
      rw [tris_join_union, tris_join_union, hr'', ← hr'.leaves_eq, ← union_assoc, ← union_assoc,
        union_comm _ (flipPair _ _ _), union_comm _ (r.tris e _),
        flipPair_union hs hu (disjoint_tris_right he ht)]

/-- A flip of the triangles of a tree gives the triangles of a rotated tree. -/
theorem exists_rot_of_isFlip (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {a : ℕ}
    (ht : a + t.leaves ≤ n) {B : Triangles ι} (h : IsFlip (t.tris e a) B) :
    ∃ t', Rot t t' ∧ t'.tris e a = B := by
  obtain ⟨s, hs, u, hu, hne, hc, rfl⟩ := h.exists_eq_flipPair
  exact exists_rot_of_flipPair he ht hs hu hne hc

end SpineCalculus.PolygonFlips
