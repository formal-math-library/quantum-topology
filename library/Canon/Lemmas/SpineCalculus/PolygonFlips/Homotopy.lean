/-
Any two flip sequences between two triangulations of a polygon are homotopic.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Trees

/-!
# Simple connectivity of the flip graph of a polygon

Any two sequences of flips from one triangulation of a polygon to another differ by going back
and forth, exchanging flips of disjoint quadrilaterals and the relations of pentagons.

The proof retracts every sequence onto the rotations of the left spine: each such rotation
decreases a measure, two of them commute, and any other rotation is carried past one of them by a
square or a pentagon.

## Main results

* `SpineCalculus.PolygonFlips.flipHomotopic_of_isChain`: two flip sequences with common ends from
  a triangulation of a polygon are homotopic.
-/

open Finset

namespace SpineCalculus.PolygonFlips

open PolygonTree

/-- Rotation to the left on the left spine of a tree. -/
inductive Turn : PolygonTree → PolygonTree → Prop
  /-- At the root. -/
  | root (L M R : PolygonTree) : Turn (join L (join M R)) (join (join L M) R)
  /-- Further down the left spine. -/
  | left {A B : PolygonTree} (R : PolygonTree) : Turn A B → Turn (join A R) (join B R)

/-- How many turns a tree is away from the fan at its last vertex. -/
def PolygonTree.turns : PolygonTree → ℕ
  | side => 0
  | join l r => l.turns + (r.leaves - 1)

namespace Turn

/-- A turn is a rotation. -/
theorem rot {A B : PolygonTree} (h : Turn A B) : Rot A B := by
  induction h with
  | root L M R => exact .root L M R
  | left R _ ih => exact .left R ih

/-- A turn brings the tree nearer to the fan. -/
theorem turns_lt {A B : PolygonTree} (h : Turn A B) : B.turns < A.turns := by
  induction h with
  | root L M R =>
    have := M.leaves_pos
    have := R.leaves_pos
    simp only [turns, leaves]
    omega
  | left R _ ih =>
    simp only [turns]
    omega

end Turn

variable {ι : Type*} [DecidableEq ι] {e : ℕ → ι} {n : ℕ}

/-- A rotation inside a part around a quadrilateral and the flip of the quadrilateral commute. -/
theorem isSquare_quad (he : Set.InjOn e (Set.Iic n)) {u u' : PolygonTree} (h : Rot u u') {b : ℕ}
    (hu : b + u.leaves ≤ n) {a p q z : ℕ} (h₁ : a < p) (h₂ : p < q) (h₃ : q < z) (hz : z ≤ n)
    (hV : (a ≤ b ∨ b + u.leaves ≤ a) ∧ (p ≤ b ∨ b + u.leaves ≤ p) ∧
      (q ≤ b ∨ b + u.leaves ≤ q) ∧ (z ≤ b ∨ b + u.leaves ≤ z))
    {Y : Triangles ι} (hY : Disjoint Y (quadBefore e a p q z ∪ quadAfter e a p q z))
    (hY' : Disjoint Y (u.tris e b ∪ u'.tris e b)) :
    IsSquare (u.tris e b ∪ Y ∪ quadBefore e a p q z) (u'.tris e b ∪ Y ∪ quadBefore e a p q z)
      (u.tris e b ∪ Y ∪ quadAfter e a p q z) (u'.tris e b ∪ Y ∪ quadAfter e a p q z) := by
  obtain ⟨ha, hp, hq, hz'⟩ := hV
  have he' := h.leaves_eq
  have sq : IsSquare (u.tris e b ∪ quadBefore e a p q z) (u'.tris e b ∪ quadBefore e a p q z)
      (u.tris e b ∪ quadAfter e a p q z) (u'.tris e b ∪ quadAfter e a p q z) := by
    refine ⟨_, _, _, _, h.isFlip he hu, isFlip_quad he h₁ h₂ h₃ hz, ?_, rfl, rfl, rfl, rfl⟩
    rw [disjoint_union_left]
    constructor <;> apply disjoint_tris_quad he <;> omega
  simp only [union_right_comm _ Y]
  refine sq.union ?_
  rw [disjoint_comm]
  simp only [disjoint_union_right] at hY hY' ⊢
  tauto

/-- A turn at the root and a rotation of the first part commute. -/
theorem isSquare_first (he : Set.InjOn e (Set.Iic n)) {L L' : PolygonTree} (h : Rot L L')
    (M R : PolygonTree) {a : ℕ} (ha : a + (join L (join M R)).leaves ≤ n) :
    IsSquare ((join L (join M R)).tris e a) ((join L' (join M R)).tris e a)
      ((join (join L M) R).tris e a) ((join (join L' M) R).tris e a) := by
  simp only [leaves, ← add_assoc] at ha
  have := L.leaves_pos
  have := M.leaves_pos
  have := R.leaves_pos
  have he' := h.leaves_eq
  simp only [tris_join_right, tris_join_left, ← he', union_assoc _ (M.tris e _) (R.tris e _)]
  refine isSquare_quad he h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_
  · rw [disjoint_union_left]
    constructor <;> apply disjoint_tris_quad he <;> omega
  · simp only [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply disjoint_tris_tris he <;> omega

/-- A turn at the root and a rotation of the middle part commute. -/
theorem isSquare_middle (he : Set.InjOn e (Set.Iic n)) (L : PolygonTree) {M M' : PolygonTree}
    (h : Rot M M') (R : PolygonTree) {a : ℕ} (ha : a + (join L (join M R)).leaves ≤ n) :
    IsSquare ((join L (join M R)).tris e a) ((join L (join M' R)).tris e a)
      ((join (join L M) R).tris e a) ((join (join L M') R).tris e a) := by
  simp only [leaves, ← add_assoc] at ha
  have := L.leaves_pos
  have := M.leaves_pos
  have := R.leaves_pos
  have he' := h.leaves_eq
  simp only [tris_join_right, tris_join_left, ← he', union_comm (L.tris e a) (M.tris e _),
    union_comm (L.tris e a) (M'.tris e _), union_assoc _ (L.tris e a) (R.tris e _)]
  refine isSquare_quad he h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_
  · rw [disjoint_union_left]
    constructor <;> apply disjoint_tris_quad he <;> omega
  · simp only [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply disjoint_tris_tris he <;> omega

/-- A turn at the root and a rotation of the last part commute. -/
theorem isSquare_last (he : Set.InjOn e (Set.Iic n)) (L M : PolygonTree) {R R' : PolygonTree}
    (h : Rot R R') {a : ℕ} (ha : a + (join L (join M R)).leaves ≤ n) :
    IsSquare ((join L (join M R)).tris e a) ((join L (join M R')).tris e a)
      ((join (join L M) R).tris e a) ((join (join L M) R').tris e a) := by
  simp only [leaves, ← add_assoc] at ha
  have := L.leaves_pos
  have := M.leaves_pos
  have := R.leaves_pos
  have he' := h.leaves_eq
  simp only [tris_join_right, tris_join_left, ← he',
    union_comm (L.tris e a ∪ M.tris e _) (R.tris e _),
    union_comm (L.tris e a ∪ M.tris e _) (R'.tris e _)]
  refine isSquare_quad he h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_
  · rw [disjoint_union_left]
    constructor <;> apply disjoint_tris_quad he <;> omega
  · simp only [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply disjoint_tris_tris he <;> omega

/-- The first two vertices of a triangle can be exchanged. -/
theorem triple_swap_left (x y z : ι) : ({y, x, z} : Finset ι) = {x, y, z} :=
  insert_comm y x {z}

/-- The last two vertices of a triangle can be exchanged. -/
theorem triple_swap_right (x y z : ι) : ({x, z, y} : Finset ι) = {x, y, z} := by
  rw [pair_comm]

/-- The vertices of a triangle can be read backwards. -/
theorem triple_reverse (x y z : ι) : ({z, y, x} : Finset ι) = {x, y, z} := by
  rw [triple_swap_left, triple_swap_right, triple_swap_left]

/-- The trees of a pentagon around four parts. -/
theorem isPentagon_trees (he : Set.InjOn e (Set.Iic n)) (L P Q N : PolygonTree) {a : ℕ}
    (ha : a + (join L (join (join P Q) N)).leaves ≤ n) :
    IsPentagon ((join L (join (join P Q) N)).tris e a) ((join (join L (join P Q)) N).tris e a)
      ((join (join (join L P) Q) N).tris e a) ((join L (join P (join Q N))).tris e a)
      ((join (join L P) (join Q N)).tris e a) := by
  simp only [leaves, ← add_assoc] at ha
  have := L.leaves_pos
  have := P.leaves_pos
  have := Q.leaves_pos
  have := N.leaves_pos
  set p := a + L.leaves with hp
  set q := p + P.leaves with hq
  set r := q + Q.leaves with hr
  set y := r + N.leaves with hy
  set X := L.tris e a ∪ P.tris e p ∪ Q.tris e q ∪ N.tris e r with hX
  refine ⟨e p, e a, e y, e r, e q, X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact vertex_ne he (by omega) (by omega) (by omega)
  · simp only [hX, disjoint_union_left]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      refine disjoint_tris he (V := {a, p, q, r, y}) (by omega) ?_ ?_ ?_ <;>
      first
        | (simp only [mem_insert, mem_singleton]
           intro i hi
           omega)
        | (intro s hs
           simp only [fan, mem_union, mem_insert, mem_singleton] at hs
           obtain ((((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
             (rfl | rfl | rfl)) | (rfl | rfl | rfl) := hs <;>
             simp [image_insert, insert_subset_iff])
  all_goals
    ext s
    simp only [fan, triple_swap_left (e a) (e p) (e y), triple_swap_left (e a) (e r) (e y),
      triple_swap_left (e a) (e q) (e y), triple_swap_right (e p) (e r) (e y),
      triple_swap_right (e p) (e q) (e r), triple_swap_right (e a) (e r) (e y),
      triple_swap_right (e a) (e q) (e r), triple_swap_right (e a) (e p) (e q),
      triple_swap_right (e q) (e r) (e y), triple_reverse (e p) (e q) (e r),
      triple_reverse (e a) (e p) (e r), triple_reverse (e q) (e r) (e y),
      triple_reverse (e p) (e q) (e y), triple_reverse (e a) (e p) (e y),
      triple_reverse (e a) (e p) (e q)]
    simp only [tris, leaves, hX, hp, hq, hr, hy, ← add_assoc, mem_insert, mem_union, mem_singleton]
    tauto

/-- Two turns of a tree can be completed to a square of turns. -/
theorem turn_confluence (he : Set.InjOn e (Set.Iic n)) {A B C : PolygonTree} (hB : Turn A B)
    (hC : Turn A C) {a : ℕ} (ha : a + A.leaves ≤ n) :
    B = C ∨ ∃ D, Turn B D ∧ Turn C D ∧
      IsSquare (A.tris e a) (B.tris e a) (C.tris e a) (D.tris e a) := by
  induction hB generalizing C with
  | root L M R =>
    cases hC with
    | root => exact .inl rfl
    | @left _ L' _ h =>
      exact .inr ⟨join (join L' M) R, .left R (.left M h), .root L' M R,
        (isSquare_first he h.rot M R ha).symm⟩
  | @left A B R h ih =>
    cases hC with
    | root _ M R' =>
      exact .inr ⟨join (join B M) R', .root B M R', .left R' (.left M h),
        isSquare_first he h.rot M R' ha⟩
    | @left _ C _ h' =>
      simp only [leaves, ← add_assoc] at ha
      obtain rfl | ⟨D, hD, hD', sq⟩ := ih h' (by omega)
      · exact .inl rfl
      · refine .inr ⟨join D R, .left R hD, .left R hD', ?_⟩
        simp only [tris_join_union, ← h.rot.leaves_eq, ← h'.rot.leaves_eq,
          ← (h.rot.leaves_eq.trans hD.rot.leaves_eq)]
        refine sq.union ?_
        rw [disjoint_union_left]
        refine ⟨disjoint_tris_left he ha, ?_⟩
        rw [h.rot.leaves_eq.trans hD.rot.leaves_eq] at ha ⊢
        exact disjoint_tris_left he ha

/-- `A` turns twice along one side of a pentagon of trees and `B` once, then both agree. -/
def IsPentagonTurns (e : ℕ → ι) (a : ℕ) (A B : PolygonTree) : Prop :=
  ∃ A' C B', Turn A A' ∧ Turn A' C ∧ Turn B B' ∧ Turn B' C ∧
    IsPentagon (A.tris e a) (A'.tris e a) (C.tris e a) (B.tris e a) (B'.tris e a)

/-- Pentagons of trees are pentagons of trees inside a left child. -/
theorem IsPentagonTurns.left (he : Set.InjOn e (Set.Iic n)) {A B : PolygonTree} {a : ℕ}
    (h : IsPentagonTurns e a A B) (hAB : A.leaves = B.leaves) (R : PolygonTree)
    (ha : a + A.leaves + R.leaves ≤ n) : IsPentagonTurns e a (join A R) (join B R) := by
  obtain ⟨A', C, B', h₁, h₂, h₃, h₄, hp⟩ := h
  refine ⟨join A' R, join C R, join B' R, .left R h₁, .left R h₂, .left R h₃, .left R h₄, ?_⟩
  have key : ∀ u : PolygonTree, u.leaves = A.leaves → Disjoint (u.tris e a)
      ({{e a, e (a + A.leaves), e (a + A.leaves + R.leaves)}} ∪ R.tris e (a + A.leaves)) := by
    intro u hu
    rw [← hu] at ha ⊢
    exact disjoint_tris_left he ha
  have e₁ := h₁.rot.leaves_eq.symm
  have e₂ := h₂.rot.leaves_eq.symm.trans e₁
  have e₃ := h₃.rot.leaves_eq.symm.trans hAB.symm
  simp only [tris_join_union, e₁, e₂, e₃, ← hAB]
  refine hp.union ?_
  simp only [disjoint_union_left (u := _ ∪ R.tris e _)]
  exact ⟨⟨⟨⟨key A rfl, key A' e₁⟩, key C e₂⟩, key B hAB.symm⟩, key B' e₃⟩

/-- Every rotation is a turn either way, or is carried past turns by a square or a pentagon. -/
theorem rot_cases (he : Set.InjOn e (Set.Iic n)) {A B : PolygonTree} (h : Rot A B) {a : ℕ}
    (ha : a + A.leaves ≤ n) :
    Turn A B ∨ Turn B A ∨
      (∃ A' B', Turn A A' ∧ Turn B B' ∧ Rot A' B' ∧
        IsSquare (A.tris e a) (B.tris e a) (A'.tris e a) (B'.tris e a)) ∨
      IsPentagonTurns e a A B ∨ IsPentagonTurns e a B A := by
  induction h with
  | root L M R => exact .inl (.root L M R)
  | rootRev L M R => exact .inr (.inl (.root L M R))
  | @left A B R h ih =>
    simp only [leaves, ← add_assoc] at ha
    obtain t | t | ⟨A', B', t, t', h', sq⟩ | p | p := ih (by omega)
    · exact .inl (.left R t)
    · exact .inr (.inl (.left R t))
    · refine .inr (.inr (.inl ⟨join A' R, join B' R, .left R t, .left R t', .left R h', ?_⟩))
      have e₁ := t.rot.leaves_eq.trans h'.leaves_eq
      simp only [tris_join_union, ← h.leaves_eq, ← t.rot.leaves_eq, ← e₁]
      refine sq.union ?_
      rw [disjoint_union_left]
      refine ⟨disjoint_tris_left he ha, ?_⟩
      rw [e₁] at ha ⊢
      exact disjoint_tris_left he ha
    · exact .inr (.inr (.inr (.inl (p.left he h.leaves_eq R ha))))
    · exact .inr (.inr (.inr (.inr (p.left he h.leaves_eq.symm R (h.leaves_eq ▸ ha)))))
  | @right L A B h _ =>
    cases h with
    | root P Q N =>
      refine .inr (.inr (.inr (.inr ?_)))
      refine ⟨_, _, _, .root L (join P Q) N, .left N (.root L P Q), .root L P (join Q N),
        .root (join L P) Q N, isPentagon_trees he L P Q N ?_⟩
      simp only [leaves, ← add_assoc] at ha ⊢
      omega
    | rootRev P Q N =>
      refine .inr (.inr (.inr (.inl ?_)))
      exact ⟨_, _, _, .root L (join P Q) N, .left N (.root L P Q), .root L P (join Q N),
        .root (join L P) Q N, isPentagon_trees he L P Q N ha⟩
    | @left M M' R h =>
      exact .inr (.inr (.inl ⟨_, _, .root L M R, .root L M' R, .left R (.right L h),
        isSquare_middle he L h R ha⟩))
    | @right M R R' h =>
      exact .inr (.inr (.inl ⟨_, _, .root L M R, .root L M R', .right (join L M) h,
        isSquare_last he L M h ha⟩))

/-- A sequence of turns that cannot be prolonged. -/
noncomputable def greedy (A : PolygonTree) : List PolygonTree :=
  haveI := Classical.propDecidable (∃ B, Turn A B)
  if h : ∃ B, Turn A B then A :: greedy h.choose else [A]
termination_by A.turns
decreasing_by exact h.choose_spec.turns_lt

/-- The sequence of turns starts at the tree. -/
theorem exists_greedy_eq_cons (A : PolygonTree) : ∃ r, greedy A = A :: r := by
  rw [greedy]
  split_ifs <;> exact ⟨_, rfl⟩

/-- The triangles along the sequence of turns. -/
noncomputable def greedyTris (e : ℕ → ι) (a : ℕ) (A : PolygonTree) : List (Triangles ι) :=
  (greedy A).map fun t => t.tris e a

/-- The triangle sets along the turns start at the triangles of the tree. -/
theorem exists_greedyTris_eq_cons (e : ℕ → ι) (a : ℕ) (A : PolygonTree) :
    ∃ r, greedyTris e a A = A.tris e a :: r := by
  obtain ⟨r, hr⟩ := exists_greedy_eq_cons A
  exact ⟨r.map fun t => t.tris e a, by simp [greedyTris, hr]⟩

/-- The triangle sets along the turns are a sequence of flips. -/
theorem isChain_greedyTris (he : Set.InjOn e (Set.Iic n)) {a : ℕ} {A : PolygonTree}
    (ha : a + A.leaves ≤ n) : List.IsChain IsFlip (greedyTris e a A) := by
  induction hm : A.turns using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    subst hm
    rw [greedyTris, greedy]
    split_ifs with h
    · obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a h.choose
      have hc := ih _ h.choose_spec.turns_lt (h.choose_spec.rot.leaves_eq ▸ ha) rfl
      rw [List.map_cons, ← greedyTris, hr] at *
      exact List.isChain_cons_cons.2 ⟨h.choose_spec.rot.isFlip he ha, hc⟩
    · exact List.isChain_singleton _

/-- Every turn starts a sequence of turns homotopic to the chosen one. -/
theorem flipHomotopic_turn (he : Set.InjOn e (Set.Iic n)) {a : ℕ} {A B : PolygonTree}
    (h : Turn A B) (ha : a + A.leaves ≤ n) :
    FlipHomotopic (greedyTris e a A) (A.tris e a :: greedyTris e a B) := by
  induction hm : A.turns using Nat.strong_induction_on generalizing A B with
  | _ m ih =>
    subst hm
    have hex : ∃ C, Turn A C := ⟨B, h⟩
    have hA : greedyTris e a A = A.tris e a :: greedyTris e a hex.choose := by
      rw [greedyTris, greedy, dif_pos hex, List.map_cons, greedyTris]
    rw [hA]
    have hC := hex.choose_spec
    obtain heq | ⟨D, hD, hD', sq⟩ := turn_confluence he hC h ha
    · rw [heq]
    · obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a D
      have i₁ := ih _ hC.turns_lt hD (hC.rot.leaves_eq ▸ ha) rfl
      have i₂ := ih _ h.turns_lt hD' (h.rot.leaves_eq ▸ ha) rfl
      rw [hr] at i₁ i₂
      exact (i₁.cons _).trans ((FlipHomotopic.square sq r).trans (i₂.cons _).symm)

/-- Every rotation starts a sequence homotopic to the chosen one. -/
theorem flipHomotopic_rot (he : Set.InjOn e (Set.Iic n)) {a : ℕ} {A B : PolygonTree}
    (h : Rot A B) (ha : a + A.leaves ≤ n) :
    FlipHomotopic (A.tris e a :: greedyTris e a B) (greedyTris e a A) := by
  induction hm : A.turns using Nat.strong_induction_on generalizing A B with
  | _ m ih =>
    subst hm
    have hb : a + B.leaves ≤ n := h.leaves_eq ▸ ha
    obtain t | t | ⟨A', B', t, t', h', sq⟩ | ⟨A', C, B', h₁, h₂, h₃, h₄, hp⟩ |
      ⟨B', C, A', h₁, h₂, h₃, h₄, hp⟩ := rot_cases he h ha
    · exact (flipHomotopic_turn he t ha).symm
    · obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a A
      have i₁ := (flipHomotopic_turn he t hb).cons (A.tris e a)
      rw [hr] at i₁ ⊢
      exact i₁.trans (FlipHomotopic.back (h.isFlip he ha) r)
    · obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a B'
      have i₁ := (flipHomotopic_turn he t' hb).cons (A.tris e a)
      have i₂ := ih _ t.turns_lt h' (t.rot.leaves_eq ▸ ha) rfl
      have i₃ := (flipHomotopic_turn he t ha).trans (i₂.symm.cons _)
      rw [hr] at i₁ i₃
      exact i₁.trans ((FlipHomotopic.square sq r).trans i₃.symm)
    · obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a C
      have i₁ := ((flipHomotopic_turn he h₃ hb).trans
        ((flipHomotopic_turn he h₄ (h₃.rot.leaves_eq ▸ hb)).cons _)).cons (A.tris e a)
      have i₂ := (flipHomotopic_turn he h₁ ha).trans
        ((flipHomotopic_turn he h₂ (h₁.rot.leaves_eq ▸ ha)).cons _)
      rw [hr] at i₁ i₂
      exact i₁.trans ((FlipHomotopic.pentagon hp r).symm.trans i₂.symm)
    · obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a C
      have i₁ := ((flipHomotopic_turn he h₁ hb).trans
        ((flipHomotopic_turn he h₂ (h₁.rot.leaves_eq ▸ hb)).cons _)).cons (A.tris e a)
      have i₂ := (flipHomotopic_turn he h₃ ha).trans
        ((flipHomotopic_turn he h₄ (h₃.rot.leaves_eq ▸ ha)).cons _)
      rw [hr] at i₁ i₂
      exact i₁.trans (((FlipHomotopic.pentagon hp r).cons _).trans
        ((FlipHomotopic.back (h.isFlip he ha) _).trans i₂.symm))

/-- A flip sequence from the triangles of a tree comes from a sequence of rotations. -/
theorem exists_isChain_rot (he : Set.InjOn e (Set.Iic n)) {a : ℕ} {A : PolygonTree}
    (ha : a + A.leaves ≤ n) {p : List (Triangles ι)}
    (hp : List.IsChain IsFlip (A.tris e a :: p)) :
    ∃ q : List PolygonTree, List.IsChain Rot (A :: q) ∧ q.map (fun t => t.tris e a) = p := by
  induction p generalizing A with
  | nil => exact ⟨[], List.isChain_singleton A, rfl⟩
  | cons T p ih =>
    rw [List.isChain_cons_cons] at hp
    obtain ⟨B, hB, rfl⟩ := exists_rot_of_isFlip he ha hp.1
    obtain ⟨q, hq, rfl⟩ := ih (hB.leaves_eq ▸ ha) hp.2
    exact ⟨B :: q, List.isChain_cons_cons.2 ⟨hB, hq⟩, rfl⟩

/-- The last tree of a sequence of rotations has as many leaves as the first. -/
theorem leaves_getLast {A : PolygonTree} {q : List PolygonTree} (hq : List.IsChain Rot (A :: q)) :
    ((A :: q).getLast (List.cons_ne_nil _ _)).leaves = A.leaves := by
  induction q generalizing A with
  | nil => rfl
  | cons B q ih =>
    rw [List.isChain_cons_cons] at hq
    rw [List.getLast_cons (List.cons_ne_nil _ _), ih hq.2, hq.1.leaves_eq]

/-- A sequence of rotations followed by the chosen turns is homotopic to the chosen turns. -/
theorem flipHomotopic_append_greedyTris (he : Set.InjOn e (Set.Iic n)) {a : ℕ} {A : PolygonTree}
    (ha : a + A.leaves ≤ n) {q : List PolygonTree} (hq : List.IsChain Rot (A :: q)) :
    FlipHomotopic ((A :: q).map (fun t => t.tris e a) ++
        (greedyTris e a ((A :: q).getLast (List.cons_ne_nil _ _))).tail)
      (greedyTris e a A) := by
  induction q generalizing A with
  | nil =>
    obtain ⟨r, hr⟩ := exists_greedyTris_eq_cons e a A
    simp [hr]
    rfl
  | cons B q ih =>
    rw [List.isChain_cons_cons] at hq
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.map_cons, List.cons_append]
    exact ((ih (hq.1.leaves_eq ▸ ha) hq.2).cons _).trans (flipHomotopic_rot he hq.1 ha)

/-- The flip sequences from a triangulation of a polygon with the same end are homotopic. -/
theorem flipHomotopic_of_isChain (he : Set.InjOn e (Set.Iic n)) {a : ℕ} {A : PolygonTree}
    (ha : a + A.leaves ≤ n) {p q : List (Triangles ι)}
    (hp : List.IsChain IsFlip (A.tris e a :: p)) (hq : List.IsChain IsFlip (A.tris e a :: q))
    (hlast : (A.tris e a :: p).getLast (List.cons_ne_nil _ _) =
      (A.tris e a :: q).getLast (List.cons_ne_nil _ _)) :
    FlipHomotopic (A.tris e a :: p) (A.tris e a :: q) := by
  obtain ⟨p, hp', rfl⟩ := exists_isChain_rot he ha hp
  obtain ⟨q, hq', rfl⟩ := exists_isChain_rot he ha hq
  set f := fun t : PolygonTree => t.tris e a with hf
  set Z := (A :: p).getLast (List.cons_ne_nil _ _) with hZ
  have hZl : a + Z.leaves ≤ n := by rw [hZ, leaves_getLast hp']; exact ha
  have hZ' : (A :: q).getLast (List.cons_ne_nil _ _) = Z := by
    refine (tris_injective he hZl (by rw [hZ, leaves_getLast hp', leaves_getLast hq']) ?_).symm
    exact (List.getLast_map (f := f) (l := A :: p) (by simp)).symm.trans
      (hlast.trans (List.getLast_map (f := f) (l := A :: q) (by simp)))
  obtain ⟨u, hu⟩ := exists_greedyTris_eq_cons e a Z
  have huc : List.IsChain IsFlip (Z.tris e a :: u) := hu ▸ isChain_greedyTris he hZl
  have hpq : FlipHomotopic ((A :: p).map f ++ u) ((A :: q).map f ++ u) := by
    have h₁ := flipHomotopic_append_greedyTris he ha hp'
    have h₂ := flipHomotopic_append_greedyTris he ha hq'
    rw [← hZ, hu, List.tail_cons] at h₁
    rw [hZ', hu, List.tail_cons] at h₂
    exact h₁.trans h₂.symm
  have cancel : ∀ r : List PolygonTree, (A :: r).getLast (List.cons_ne_nil _ _) = Z →
      FlipHomotopic ((A :: r).map f ++ u ++ (Z.tris e a :: u).reverse.tail) ((A :: r).map f) := by
    intro r hr
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, A :: r = r₀ ++ [Z] :=
      ⟨(A :: r).dropLast, by rw [← hr, List.dropLast_append_getLast]⟩
    rw [hr₀, List.map_append, List.map_singleton, List.append_assoc, List.append_assoc,
      ← List.append_assoc [f Z]]
    exact (FlipHomotopic.append_reverse_tail huc).append_left _
  exact ((cancel p hZ.symm).symm.trans (hpq.append_right _)).trans (cancel q hZ')

end SpineCalculus.PolygonFlips
