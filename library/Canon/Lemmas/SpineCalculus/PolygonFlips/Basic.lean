/-
Flips, squares and pentagons in sets of triangles, and homotopy of flip sequences.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Relation

/-!
# Flips of triangle sets and homotopies of flip sequences

A flip exchanges the two triangles of a quadrilateral on one diagonal for those on the other.  Two
sequences of flips are homotopic when they differ by going back and forth along a flip, by
exchanging two flips of disjoint pairs of triangles, and by the relation of the pentagon.

## Main definitions

* `SpineCalculus.PolygonFlips.IsFlip`, `IsSquare`, `IsPentagon`.
* `SpineCalculus.PolygonFlips.FlipHomotopic`: homotopy of sequences of triangle sets.
-/

open Finset

namespace SpineCalculus.PolygonFlips

variable {ι : Type*} [DecidableEq ι]

/-- Sets of triangles, each given by its set of vertices. -/
abbrev Triangles (ι : Type*) : Type _ :=
  Finset (Finset ι)

/-- `B` is `A` with the diagonal of a quadrilateral flipped. -/
def IsFlip (A B : Triangles ι) : Prop :=
  ∃ (a b c d : ι) (X : Triangles ι), [a, b, c, d].Nodup ∧
    Disjoint X ({{a, b, c}, {a, c, d}, {a, b, d}, {b, c, d}} : Triangles ι) ∧
    A = {{a, b, c}, {a, c, d}} ∪ X ∧ B = {{a, b, d}, {b, c, d}} ∪ X

/-- `A`, `B`, `C`, `D` are the four sets of two flips of disjoint parts, `A` and `D` opposite. -/
def IsSquare (A B C D : Triangles ι) : Prop :=
  ∃ P P' Q Q' : Triangles ι, IsFlip P P' ∧ IsFlip Q Q' ∧ Disjoint (P ∪ P') (Q ∪ Q') ∧
    A = P ∪ Q ∧ B = P' ∪ Q ∧ C = P ∪ Q' ∧ D = P' ∪ Q'

/-- The three triangles at the first vertex of a pentagon. -/
def fan (a b c d e : ι) : Triangles ι :=
  {{a, b, c}, {a, c, d}, {a, d, e}}

/-- `A`, `B`, `C` and `A`, `D`, `E`, `C` are the two ways around a pentagon. -/
def IsPentagon (A B C D E : Triangles ι) : Prop :=
  ∃ (a b c d e : ι) (X : Triangles ι), [a, b, c, d, e].Nodup ∧
    Disjoint X (fan a b c d e ∪ fan d e a b c ∪ fan b c d e a ∪ fan c d e a b ∪ fan e a b c d) ∧
    A = fan a b c d e ∪ X ∧ B = fan d e a b c ∪ X ∧ C = fan b c d e a ∪ X ∧
      D = fan c d e a b ∪ X ∧ E = fan e a b c d ∪ X

/-- The set after flipping the diagonal common to the triangles `s` and `t`. -/
def flipPair (A : Triangles ι) (s t : Finset ι) : Triangles ι :=
  (s ∩ t).image (fun x => (s ∪ t).erase x) ∪ (A \ {s, t})

/-- The order of the two triangles of a flip does not matter. -/
theorem flipPair_comm (A : Triangles ι) (s t : Finset ι) : flipPair A s t = flipPair A t s := by
  rw [flipPair, flipPair, inter_comm, union_comm s t, pair_comm]

/-- A flip commutes with adding disjoint triangles. -/
theorem flipPair_union {A Y : Triangles ι} {s t : Finset ι} (hs : s ∈ A) (ht : t ∈ A)
    (h : Disjoint A Y) : flipPair (A ∪ Y) s t = flipPair A s t ∪ Y := by
  rw [flipPair, flipPair, union_sdiff_distrib, union_assoc]
  congr 2
  refine sdiff_eq_self_of_disjoint ?_
  rw [disjoint_right]
  intro x hx hxY
  simp only [mem_insert, mem_singleton] at hx
  obtain rfl | rfl := hx
  exacts [disjoint_left.1 h hs hxY, disjoint_left.1 h ht hxY]

/-- Four distinct points: the two triangles on a diagonal determine those on the other. -/
theorem flipPair_quad {a b c d : ι} {X : Triangles ι} (h : [a, b, c, d].Nodup)
    (hX : Disjoint X ({{a, b, c}, {a, c, d}} : Triangles ι)) :
    flipPair ({{a, b, c}, {a, c, d}} ∪ X) {a, b, c} {a, c, d} =
      {{a, b, d}, {b, c, d}} ∪ X := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := h
  have hi : ({a, b, c} : Finset ι) ∩ {a, c, d} = {a, c} := by
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    grind
  have h1 : (({a, b, c} : Finset ι) ∪ {a, c, d}).erase a = {b, c, d} := by
    ext x
    simp only [mem_erase, mem_union, mem_insert, mem_singleton]
    grind
  have h2 : (({a, b, c} : Finset ι) ∪ {a, c, d}).erase c = {a, b, d} := by
    ext x
    simp only [mem_erase, mem_union, mem_insert, mem_singleton]
    grind
  rw [flipPair, hi, image_insert, image_singleton, h1, h2, union_sdiff_distrib,
    sdiff_self, bot_eq_empty, empty_union, sdiff_eq_self_of_disjoint hX, pair_comm]

/-- A flip backwards is a flip. -/
theorem IsFlip.symm {A B : Triangles ι} (h : IsFlip A B) : IsFlip B A := by
  obtain ⟨a, b, c, d, X, hn, hX, rfl, rfl⟩ := h
  have e1 : ({b, d, a} : Finset ι) = {a, b, d} := by ext x; simp; tauto
  have e2 : ({b, c, a} : Finset ι) = {a, b, c} := by ext x; simp; tauto
  have e3 : ({c, d, a} : Finset ι) = {a, c, d} := by ext x; simp; tauto
  refine ⟨b, c, d, a, X, ?_, ?_, ?_, ?_⟩
  · exact (List.rotate_perm [a, b, c, d] 1).nodup_iff.2 hn
  · rw [e1, e2, e3]
    simp only [disjoint_insert_right, disjoint_singleton_right] at hX ⊢
    tauto
  · rw [e1, pair_comm]
  · rw [e2, e3]

/-- Flips are flips after adding a set of other triangles. -/
theorem IsFlip.union {A B : Triangles ι} (h : IsFlip A B) {Y : Triangles ι}
    (hY : Disjoint (A ∪ B) Y) : IsFlip (A ∪ Y) (B ∪ Y) := by
  obtain ⟨a, b, c, d, X, hn, hX, rfl, rfl⟩ := h
  refine ⟨a, b, c, d, X ∪ Y, hn, ?_, union_assoc _ _ _, union_assoc _ _ _⟩
  simp only [disjoint_union_left, disjoint_insert_right, disjoint_singleton_right,
    disjoint_insert_left, disjoint_singleton_left, mem_union] at hX hY ⊢
  tauto

/-- A flip exchanges the triangles on one diagonal for the others. -/
theorem IsFlip.exists_eq_flipPair {A B : Triangles ι} (h : IsFlip A B) :
    ∃ s ∈ A, ∃ t ∈ A, s ≠ t ∧ 2 ≤ #(s ∩ t) ∧ B = flipPair A s t := by
  obtain ⟨a, b, c, d, X, hn, hX, rfl, rfl⟩ := h
  have hne := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hne
  refine ⟨{a, b, c}, by simp, {a, c, d}, by simp, fun e => ?_, ?_, (flipPair_quad hn ?_).symm⟩
  · have : b ∈ ({a, c, d} : Finset ι) := e ▸ by simp
    simp at this
    grind
  · refine le_trans ?_ (card_le_card (show ({a, c} : Finset ι) ⊆ _ by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; simp; tauto))
    rw [card_pair (by grind)]
  · refine hX.mono_right fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto

/-- The sides of a square may be exchanged. -/
theorem IsSquare.symm {A B C D : Triangles ι} (h : IsSquare A B C D) : IsSquare A C B D := by
  obtain ⟨P, P', Q, Q', hP, hQ, hd, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨Q, Q', P, P', hQ, hP, hd.symm, union_comm _ _, union_comm _ _, union_comm _ _,
    union_comm _ _⟩

/-- Squares are squares after adding a set of other triangles. -/
theorem IsSquare.union {A B C D : Triangles ι} (h : IsSquare A B C D) {Y : Triangles ι}
    (hY : Disjoint (A ∪ D) Y) : IsSquare (A ∪ Y) (B ∪ Y) (C ∪ Y) (D ∪ Y) := by
  obtain ⟨P, P', Q, Q', hP, hQ, hd, rfl, rfl, rfl, rfl⟩ := h
  simp only [disjoint_union_left] at hY hd
  refine ⟨P, P', Q ∪ Y, Q' ∪ Y, hP, hQ.union ?_, ?_, union_assoc _ _ _, union_assoc _ _ _,
    union_assoc _ _ _, union_assoc _ _ _⟩
  · simp only [disjoint_union_left]
    tauto
  · simp only [disjoint_union_left, disjoint_union_right] at hd ⊢
    tauto

/-- Pentagons are pentagons after adding a set of other triangles. -/
theorem IsPentagon.union {A B C D E : Triangles ι} (h : IsPentagon A B C D E) {Y : Triangles ι}
    (hY : Disjoint (A ∪ B ∪ C ∪ D ∪ E) Y) :
    IsPentagon (A ∪ Y) (B ∪ Y) (C ∪ Y) (D ∪ Y) (E ∪ Y) := by
  obtain ⟨a, b, c, d, e, X, hn, hX, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨a, b, c, d, e, X ∪ Y, hn, ?_, union_assoc _ _ _, union_assoc _ _ _, union_assoc _ _ _,
    union_assoc _ _ _, union_assoc _ _ _⟩
  simp only [disjoint_union_left, disjoint_union_right] at hX hY ⊢
  simp only [disjoint_comm (b := Y)] at hY
  tauto

/-- One step of a homotopy: going back and forth along a flip is left out, two flips of disjoint
parts change their order, or one way around a pentagon is replaced by the other. -/
inductive HomotopyStep : List (Triangles ι) → List (Triangles ι) → Prop
  /-- Back and forth along a flip. -/
  | back {A B : Triangles ι} (l r : List (Triangles ι)) :
      IsFlip A B → HomotopyStep (l ++ A :: B :: A :: r) (l ++ A :: r)
  /-- Two flips of disjoint parts in the other order. -/
  | square {A B C D : Triangles ι} (l r : List (Triangles ι)) :
      IsSquare A B C D → HomotopyStep (l ++ A :: B :: D :: r) (l ++ A :: C :: D :: r)
  /-- The other way around a pentagon. -/
  | pentagon {A B C D E : Triangles ι} (l r : List (Triangles ι)) :
      IsPentagon A B C D E → HomotopyStep (l ++ A :: B :: C :: r) (l ++ A :: D :: E :: C :: r)

/-- Two sequences of flips are homotopic. -/
def FlipHomotopic : List (Triangles ι) → List (Triangles ι) → Prop :=
  Relation.EqvGen HomotopyStep

namespace FlipHomotopic

/-- Homotopy of flip sequences is reflexive. -/
@[refl]
theorem refl (p : List (Triangles ι)) : FlipHomotopic p p :=
  Relation.EqvGen.refl p

/-- Homotopy of flip sequences is symmetric. -/
@[symm]
theorem symm {p q : List (Triangles ι)} (h : FlipHomotopic p q) : FlipHomotopic q p :=
  Relation.EqvGen.symm _ _ h

/-- Homotopy of flip sequences is transitive. -/
theorem trans {p q r : List (Triangles ι)} (h : FlipHomotopic p q) (h' : FlipHomotopic q r) :
    FlipHomotopic p r :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Homotopic sequences stay so behind a common sequence. -/
theorem append_left (u : List (Triangles ι)) {p q : List (Triangles ι)} (h : FlipHomotopic p q) :
    FlipHomotopic (u ++ p) (u ++ q) := by
  induction h with
  | rel p q h =>
    refine Relation.EqvGen.rel _ _ ?_
    cases h with
    | back l r h => simpa [List.append_assoc] using HomotopyStep.back (u ++ l) r h
    | square l r h => simpa [List.append_assoc] using HomotopyStep.square (u ++ l) r h
    | pentagon l r h => simpa [List.append_assoc] using HomotopyStep.pentagon (u ++ l) r h
  | refl p => exact .refl _
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- Homotopic sequences stay so before a common sequence. -/
theorem append_right (u : List (Triangles ι)) {p q : List (Triangles ι)} (h : FlipHomotopic p q) :
    FlipHomotopic (p ++ u) (q ++ u) := by
  induction h with
  | rel p q h =>
    refine Relation.EqvGen.rel _ _ ?_
    cases h with
    | back l r h => simpa [List.append_assoc] using HomotopyStep.back l (r ++ u) h
    | square l r h => simpa [List.append_assoc] using HomotopyStep.square l (r ++ u) h
    | pentagon l r h => simpa [List.append_assoc] using HomotopyStep.pentagon l (r ++ u) h
  | refl p => exact .refl _
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- Homotopic sequences stay so behind a common first term. -/
theorem cons (A : Triangles ι) {p q : List (Triangles ι)} (h : FlipHomotopic p q) :
    FlipHomotopic (A :: p) (A :: q) :=
  h.append_left [A]

/-- Going back and forth along a flip is homotopic to staying. -/
theorem back {A B : Triangles ι} (h : IsFlip A B) (r : List (Triangles ι)) :
    FlipHomotopic (A :: B :: A :: r) (A :: r) :=
  Relation.EqvGen.rel _ _ (.back [] r h)

/-- The two orders of two flips of disjoint parts are homotopic. -/
theorem square {A B C D : Triangles ι} (h : IsSquare A B C D) (r : List (Triangles ι)) :
    FlipHomotopic (A :: B :: D :: r) (A :: C :: D :: r) :=
  Relation.EqvGen.rel _ _ (.square [] r h)

/-- The two ways around a pentagon are homotopic. -/
theorem pentagon {A B C D E : Triangles ι} (h : IsPentagon A B C D E) (r : List (Triangles ι)) :
    FlipHomotopic (A :: B :: C :: r) (A :: D :: E :: C :: r) :=
  Relation.EqvGen.rel _ _ (.pentagon [] r h)

/-- A sequence of flips followed by its reverse is homotopic to staying. -/
theorem append_reverse_tail {A : Triangles ι} {p : List (Triangles ι)}
    (h : List.IsChain IsFlip (A :: p)) :
    FlipHomotopic ((A :: p) ++ (A :: p).reverse.tail) [A] := by
  induction p generalizing A with
  | nil => rfl
  | cons B p ih =>
    rw [List.isChain_cons_cons] at h
    have e : (A :: B :: p).reverse.tail = (B :: p).reverse.tail ++ [A] := by
      rw [List.reverse_cons, List.tail_append_of_ne_nil (by simp)]
    rw [e, List.cons_append, ← List.append_assoc]
    exact (((ih h.2).append_right [A]).cons A).trans (back h.1 [])

end FlipHomotopic

end SpineCalculus.PolygonFlips
