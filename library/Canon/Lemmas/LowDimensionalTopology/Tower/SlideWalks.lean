/-
Slides of directed marked edges along a marked surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMoves
import Mathlib.Order.Monotone.Defs

/-!
# Slide walks in a marked surface

A marking of the edges of a complex in which every face has an even number of marked edges stands
for a surface that crosses the marked edges once.  Its sides are walks of directed marked edges
through the faces, with a walk off the surface on each side.

## Main definitions

* `LowDimensionalTopology.Tower.IsMarking`, `LowDimensionalTopology.Tower.offFaces`, `LowDimensionalTopology.Tower.IsFlat`.
* `LowDimensionalTopology.Tower.SlideWalk`: walks in the surface with their two sides.

## Main results

* `LowDimensionalTopology.Tower.SlideWalk.reverse`: a walk backwards.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*}

/-- The marked edges: symmetric, an even number on every face. -/
structure IsMarking (F : V → V → V → Prop) (X : V → V → Prop) : Prop where
  swap : ∀ {a b c}, F a b c → F b a c
  rot : ∀ {a b c}, F a b c → F a c b
  dup : ∀ {a b c}, F a b c → F a a b
  symm : ∀ {a b}, X a b → X b a
  irrefl : ∀ a, ¬ X a a
  even : ∀ {a b c}, F a b c → (X a c ↔ (X a b ↔ ¬ X b c))

/-- The faces off the surface. -/
def offFaces (F : V → V → V → Prop) (X : V → V → Prop) (a b c : V) : Prop :=
  F a b c ∧ ¬ X a b ∧ ¬ X b c

/-- A path off the surface. -/
def IsFlat (X : V → V → Prop) (w : List V) : Prop :=
  w.IsChain fun a b => ¬ X a b

/-- Two directed marked edges are next to each other on the surface, on the same sides. -/
def IsSlide (F : V → V → V → Prop) (X : V → V → Prop) (p q : V × V) : Prop :=
  X p.1 p.2 ∧ X q.1 q.2 ∧
    (p.1 = q.1 ∧ F p.1 p.2 q.2 ∨ p.2 = q.2 ∧ F p.1 q.1 p.2)

/-- A walk in the surface with its left and right side. -/
inductive SlideWalk (F : V → V → V → Prop) (X : V → V → Prop) :
    V × V → V × V → ℕ → List V → List V → Prop
  | single (a b : V) (h : X a b) : SlideWalk F X (a, b) (a, b) 0 [a] [b]
  | cons {a b : V} {p q : V × V} {k : ℕ} {L R : List V} (h : IsSlide F X (a, b) p)
      (h' : SlideWalk F X p q k L R) : SlideWalk F X (a, b) q (k + 1) (a :: L) (b :: R)

variable {F : V → V → V → Prop} {X : V → V → Prop} {p₀ : List V}

/-- The last vertex of a list, split off. -/
theorem exists_eq_concat {w : List V} {a : V} (h : w.getLast? = some a) :
    ∃ u, w = u ++ [a] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, b, rfl⟩
  · simp at h
  · exact ⟨u, by simp_all⟩

/-- The first vertex of a list, split off. -/
theorem exists_eq_cons {w : List V} {a : V} (h : w.head? = some a) : ∃ u, w = a :: u := by
  cases w with
  | nil => simp at h
  | cons b u => exact ⟨u, by simp_all⟩

/-- A flat list has no marked pair of neighbours. -/
theorem IsFlat.not_cross {u v : List V} {a b : V} (h : IsFlat X (u ++ a :: b :: v)) : ¬ X a b :=
  (List.isChain_cons_cons.1 (List.isChain_append.1 h).2.1).1

/-- A flat stretch lies on one side of each marked pair. -/
theorem split_of_isFlat {u P v U W : List V} {a b : V} (hab : X a b) (hP : IsFlat X P)
    (h : u ++ P ++ v = U ++ a :: b :: W) :
    (∃ t, v = t ++ b :: W ∧ U ++ [a] = u ++ P ++ t) ∨
      ∃ t, u = U ++ a :: t ∧ b :: W = t ++ P ++ v := by
  have h' : (u ++ P) ++ v = (U ++ [a]) ++ (b :: W) := by simpa using h
  rcases List.append_eq_append_iff.1 h' with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
  · exact .inl ⟨t, ht', ht⟩
  rcases List.append_eq_append_iff.1 ht with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
  · rcases t with _ | ⟨b', t⟩
    · simp only [List.append_nil] at ht
      exact .inl ⟨[], by simpa using ht'.symm, by simpa using ht.symm⟩
    rcases List.eq_nil_or_concat s with rfl | ⟨s, a', rfl⟩
    · simp only [List.append_nil] at hs
      refine .inr ⟨[], by simp [← hs], ?_⟩
      simp only [List.nil_append] at hs'
      simpa [hs'] using ht'
    · simp only [List.cons_append, List.cons.injEq] at ht'
      obtain rfl : a' = a := by
        have := congrArg List.getLast? hs
        simpa using this.symm
      rw [hs', ← ht'.1] at hP
      exact absurd hab (IsFlat.not_cross (u := s) (v := t) (by simpa using hP))
  · exact .inr ⟨s, by simpa using hs, by rw [ht', hs']⟩

/-- Two marked pairs of neighbours are equal or one comes first. -/
theorem split_of_cross {u v U W : List V} {a b a₀ b₀ : V}
    (h : u ++ a :: b :: v = U ++ a₀ :: b₀ :: W) :
    (u = U ∧ a = a₀ ∧ b = b₀ ∧ v = W) ∨
      (∃ t, U ++ [a₀] = u ++ a :: b :: t ∧ v = t ++ b₀ :: W) ∨
      ∃ t, u ++ [a] = U ++ a₀ :: b₀ :: t ∧ W = t ++ b :: v := by
  have h' : (u ++ [a]) ++ (b :: v) = (U ++ [a₀]) ++ (b₀ :: W) := by simpa using h
  rcases List.append_eq_append_iff.1 h' with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩ <;>
    rcases t with _ | ⟨x, t⟩
  · simp_all
  · simp only [List.cons_append, List.cons.injEq] at ht'
    exact .inr (.inl ⟨t, by simpa [ht'.1] using ht, ht'.2⟩)
  · simp_all
  · simp only [List.cons_append, List.cons.injEq] at ht'
    exact .inr (.inr ⟨t, by simpa [ht'.1] using ht, ht'.2⟩)

variable (hX : IsMarking F X)
include hX

/-- The third edge of a face off the surface is off it. -/
theorem IsMarking.not_cross {a b c : V} (h : offFaces F X a b c) : ¬ X a c := by
  have := hX.even h.1
  have := h.2.1
  have := h.2.2
  tauto

/-- Faces off the surface reversed. -/
theorem IsMarking.offFaces_rev {a b c : V} (h : offFaces F X a b c) : offFaces F X c b a :=
  ⟨hX.rot (hX.swap (hX.rot h.1)) , fun e => h.2.2 (hX.symm e), fun e => h.2.1 (hX.symm e)⟩

/-- The last vertex stays under moves off the surface. -/
theorem IsMarking.getLast?_eq {n : ℕ} {w w' : List V}
    (h : MovesWithin (offFaces F X) n w w') : w.getLast? = w'.getLast? := by
  simpa [List.head?_reverse] using (h.reverse fun _ _ _ => hX.offFaces_rev).head?_eq

/-- The reverse of a flat path is flat. -/
theorem IsMarking.isFlat_reverse {w : List V} (h : IsFlat X w) : IsFlat X w.reverse := by
  rw [IsFlat, List.isChain_reverse]
  exact List.IsChain.imp (fun a b hab e => hab (hX.symm e)) h

namespace SlideWalk

variable {p q : V × V} {k : ℕ} {L R : List V}

omit hX in
/-- The two ends of the sides. -/
theorem ends (h : SlideWalk F X p q k L R) :
    L.head? = some p.1 ∧ L.getLast? = some q.1 ∧ R.head? = some p.2 ∧ R.getLast? = some q.2 := by
  induction h with
  | single => simp
  | cons hs _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    exact ⟨rfl, by rw [List.getLast?_cons, h₂]; rfl, rfl, by rw [List.getLast?_cons, h₄]; rfl⟩

omit hX in
/-- Both ends are marked. -/
theorem cross (h : SlideWalk F X p q k L R) : X p.1 p.2 ∧ X q.1 q.2 := by
  induction h with
  | single a b h => exact ⟨h, h⟩
  | cons hs _ ih => exact ⟨hs.1, ih.2⟩

omit hX in
/-- A side of the marked edges that slides keep is kept along walks. -/
theorem side_iff {pos : V → V → Prop}
    (hside : ∀ p q, IsSlide F X p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    (h : SlideWalk F X p q k L R) : pos p.1 p.2 ↔ pos q.1 q.2 := by
  induction h with
  | single => rfl
  | cons hs _ ih => exact (hside _ _ hs).trans ih

end SlideWalk

/-- A slide stays on the sides. -/
theorem IsMarking.slide_side {p q : V × V} (h : IsSlide F X p q) :
    ¬ X p.1 q.1 ∧ ¬ X p.2 q.2 ∧ (p.1 ≠ q.1 → F p.1 q.1 p.1) ∧ (p.2 ≠ q.2 → F p.2 q.2 p.2) := by
  obtain ⟨hp, hq, ⟨e, hF⟩ | ⟨e, hF⟩⟩ := h
  · refine ⟨e ▸ hX.irrefl _, fun hh => ?_, fun hne => (hne e).elim, fun _ => ?_⟩
    · exact ((hX.even hF).1 (e ▸ hq)).1 hp hh
    · exact hX.rot (hX.dup (hX.rot (hX.swap hF)))
  · refine ⟨fun hh => ?_, e ▸ hX.irrefl _, fun _ => hX.rot (hX.dup hF), fun hne => (hne e).elim⟩
    exact ((hX.even hF).1 hp).1 hh (e ▸ hq)

/-- A step and back is undone by two moves off the surface. -/
theorem IsMarking.moves_back {a a' : V} (hne : ¬ X a a') (hF : a ≠ a' → F a a' a) :
    MovesWithin (offFaces F X) 2 [a, a', a] [a] := by
  have h₁ : MovesWithin (offFaces F X) 1 [a, a] [a] := .of_move (.repeated [] [] a)
  rcases eq_or_ne a a' with rfl | hd
  · exact (MovesWithin.of_move (.repeated [] [a] a)).trans h₁
  · exact (MovesWithin.of_move (.face [] [] a a' a
      ⟨hF hd, hne, fun e => hne (hX.symm e)⟩)).trans h₁

namespace SlideWalk

variable {p q : V × V} {k : ℕ} {L R : List V}

/-- The sides are flat. -/
theorem isFlat (h : SlideWalk F X p q k L R) : IsFlat X L ∧ IsFlat X R := by
  induction h with
  | single => simp [IsFlat]
  | cons hs h' ih =>
    obtain ⟨h₁, -, h₃, -⟩ := h'.ends
    obtain ⟨l, rfl⟩ := exists_eq_cons h₁
    obtain ⟨r, rfl⟩ := exists_eq_cons h₃
    exact ⟨List.isChain_cons_cons.2 ⟨(hX.slide_side hs).1, ih.1⟩,
      List.isChain_cons_cons.2 ⟨(hX.slide_side hs).2.1, ih.2⟩⟩

omit hX in
/-- One more step at the far end. -/
theorem snoc (h : SlideWalk F X p q k L R) {a b : V} (hs : IsSlide F X q (a, b)) :
    SlideWalk F X p (a, b) (k + 1) (L ++ [a]) (R ++ [b]) := by
  induction h with
  | single a₀ b₀ _ => exact .cons hs (.single a b hs.2.1)
  | cons hs' _ ih => exact .cons hs' (ih hs)

/-- A side run back and forth is within `3 k + 1` moves of its last vertex. -/
theorem moves_back (h : SlideWalk F X p q k L R) :
    MovesWithin (offFaces F X) (3 * k + 1) (L.reverse ++ L) [q.1] := by
  induction h with
  | single a b h => exact .of_move (.repeated [] [] a)
  | @cons a b p q k L R hs h' ih =>
    obtain ⟨l, rfl⟩ := exists_eq_cons (h'.ends).1
    have h₁ : MovesWithin (offFaces F X) 1 ((a :: p.1 :: l).reverse ++ a :: p.1 :: l)
        (l.reverse ++ [p.1, a, p.1] ++ l) := by
      refine .of_move ?_
      simpa using PathMove.repeated (F := offFaces F X) (l.reverse ++ [p.1]) (p.1 :: l) a
    have h₂ : MovesWithin (offFaces F X) 1 [p.1, a, p.1] [p.1, p.1] := by
      rcases eq_or_ne a p.1 with e | hd
      · rw [e]; exact .of_move (.repeated [] [p.1] p.1)
      · exact .of_move (.face [] [] _ _ _ ⟨hX.rot (hX.dup (hX.swap ((hX.slide_side hs).2.2.1 hd))),
          fun e => (hX.slide_side hs).1 (hX.symm e), (hX.slide_side hs).1⟩)
    have h₃ := h₁.trans ((h₂.congr l.reverse l).trans
      (MovesWithin.refl (F := offFaces F X) 0 _))
    have : l.reverse ++ [p.1, p.1] ++ l = (p.1 :: l).reverse ++ (p.1 :: l) := by simp
    rw [this] at h₃
    exact (h₃.trans ih).mono (by omega)

end SlideWalk

/-- Slides run backwards. -/
theorem IsMarking.slide_symm {p q : V × V} (h : IsSlide F X p q) : IsSlide F X q p := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨e, hF⟩ | ⟨e, hF⟩
  · exact .inl ⟨e.symm, e ▸ hX.rot (e ▸ hF)⟩
  · exact .inr ⟨e.symm, e ▸ hX.swap hF⟩

/-- Slides seen from the other side. -/
theorem IsMarking.slide_swap {p q : V × V} (h : IsSlide F X p q) : IsSlide F X p.swap q.swap := by
  refine ⟨hX.symm h.1, hX.symm h.2.1, ?_⟩
  rcases h.2.2 with ⟨e, hF⟩ | ⟨e, hF⟩
  · exact .inr ⟨e, hX.rot (hX.swap hF)⟩
  · exact .inl ⟨e, hX.swap (hX.rot hF)⟩

/-- The walk on the other side. -/
theorem SlideWalk.swap {p q : V × V} {k : ℕ} {L R : List V} (h : SlideWalk F X p q k L R) :
    SlideWalk F X p.swap q.swap k R L := by
  induction h with
  | single a b h => exact .single b a (hX.symm h)
  | cons hs _ ih => exact .cons (hX.slide_swap hs) ih

/-- Walks run backwards. -/
theorem SlideWalk.reverse {p q : V × V} {k : ℕ} {L R : List V} (h : SlideWalk F X p q k L R) :
    SlideWalk F X q p k L.reverse R.reverse := by
  induction h with
  | single a b h => exact .single a b h
  | cons hs _ ih => simpa using ih.snoc (hX.slide_symm hs)

end LowDimensionalTopology.Tower
