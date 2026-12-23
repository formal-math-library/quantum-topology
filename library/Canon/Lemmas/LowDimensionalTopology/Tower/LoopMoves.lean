/-
Elementary moves of paths in a complex.
-/
import Mathlib.Data.List.Chain

/-!
# Moves of edge paths

An edge path is the list of its vertices.  A move takes out the middle one of three successive
vertices of a face, or one of two equal successive vertices.  Two paths are within `n` moves when
`n` moves, forwards or backwards, take one to the other.

## Main definitions

* `LowDimensionalTopology.Tower.PathMove`, `LowDimensionalTopology.Tower.MovesWithin`.

## Main results

* `LowDimensionalTopology.Tower.MovesWithin.trans`, `LowDimensionalTopology.Tower.MovesWithin.symm`,
  `LowDimensionalTopology.Tower.MovesWithin.congr`, `LowDimensionalTopology.Tower.MovesWithin.reverse`: the calculus.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {F F' : V → V → V → Prop}

/-- One move: the middle vertex of a face, or a repeated vertex, is taken out. -/
inductive PathMove (F : V → V → V → Prop) : List V → List V → Prop
  | face (u v : List V) (a b c : V) (h : F a b c) :
      PathMove F (u ++ a :: b :: c :: v) (u ++ a :: c :: v)
  | repeated (u v : List V) (a : V) : PathMove F (u ++ a :: a :: v) (u ++ a :: v)

/-- `n` moves, forwards or backwards, take the first path to the second. -/
inductive MovesWithin (F : V → V → V → Prop) : ℕ → List V → List V → Prop
  | refl (n : ℕ) (w : List V) : MovesWithin F n w w
  | head {n : ℕ} {w w' w'' : List V} (h : PathMove F w w' ∨ PathMove F w' w)
      (h' : MovesWithin F n w' w'') : MovesWithin F (n + 1) w w''

namespace PathMove

variable {w w' : List V}

/-- A move inside a longer path. -/
theorem congr (h : PathMove F w w') (u v : List V) : PathMove F (u ++ w ++ v) (u ++ w' ++ v) := by
  cases h with
  | face u' v' a b c hf => simpa using PathMove.face (u ++ u') (v' ++ v) a b c hf
  | repeated u' v' a => simpa using PathMove.repeated (F := F) (u ++ u') (v' ++ v) a

/-- More faces give more moves. -/
theorem imp (h : PathMove F w w') (hF : ∀ a b c, F a b c → F' a b c) : PathMove F' w w' := by
  cases h with
  | face u v a b c hf => exact .face u v a b c (hF a b c hf)
  | repeated u v a => exact .repeated u v a

/-- Moves of the reversed paths. -/
theorem reverse (h : PathMove F w w') (hF : ∀ a b c, F a b c → F c b a) :
    PathMove F w.reverse w'.reverse := by
  cases h with
  | face u v a b c hf => simpa using PathMove.face v.reverse u.reverse c b a (hF a b c hf)
  | repeated u v a => simpa using PathMove.repeated (F := F) v.reverse u.reverse a

/-- The first vertex stays. -/
theorem head?_eq (h : PathMove F w w') : w.head? = w'.head? := by
  cases h with
  | face u v a b c hf => cases u <;> rfl
  | repeated u v a => cases u <;> rfl

end PathMove

namespace MovesWithin

variable {m n : ℕ} {w w' w'' : List V}

/-- A single move. -/
theorem of_move (h : PathMove F w w') : MovesWithin F 1 w w' :=
  .head (.inl h) (.refl 0 w')

/-- More moves may be allowed. -/
theorem mono (h : MovesWithin F m w w') (hmn : m ≤ n) : MovesWithin F n w w' := by
  induction h generalizing n with
  | refl => exact .refl n _
  | head hs _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact .head hs (ih (by omega))

/-- The numbers of moves add. -/
theorem trans (h : MovesWithin F m w w') (h' : MovesWithin F n w' w'') :
    MovesWithin F (m + n) w w'' := by
  induction h with
  | refl k => exact h'.mono (by omega)
  | @head k _ _ _ hs _ ih => exact (MovesWithin.head hs (ih h')).mono (by omega)

/-- Moves run backwards. -/
theorem symm (h : MovesWithin F n w w') : MovesWithin F n w' w := by
  induction h with
  | refl k => exact .refl k _
  | @head k _ _ _ hs _ ih => exact ih.trans (.head hs.symm (.refl 0 _))

/-- Moves inside a longer path. -/
theorem congr (h : MovesWithin F n w w') (u v : List V) :
    MovesWithin F n (u ++ w ++ v) (u ++ w' ++ v) := by
  induction h with
  | refl k => exact .refl k _
  | head hs _ ih => exact .head (hs.imp (·.congr u v) (·.congr u v)) ih

/-- Moves in front of a fixed walk. -/
theorem append_right (h : MovesWithin F n w w') (v : List V) :
    MovesWithin F n (w ++ v) (w' ++ v) := by
  simpa using h.congr [] v

/-- More faces give more moves. -/
theorem imp (h : MovesWithin F n w w') (hF : ∀ a b c, F a b c → F' a b c) :
    MovesWithin F' n w w' := by
  induction h with
  | refl k => exact .refl k _
  | head hs _ ih => exact .head (hs.imp (·.imp hF) (·.imp hF)) ih

/-- Moves of the reversed paths. -/
theorem reverse (h : MovesWithin F n w w') (hF : ∀ a b c, F a b c → F c b a) :
    MovesWithin F n w.reverse w'.reverse := by
  induction h with
  | refl k => exact .refl k _
  | head hs _ ih => exact .head (hs.imp (·.reverse hF) (·.reverse hF)) ih

/-- The first vertex stays. -/
theorem head?_eq (h : MovesWithin F n w w') : w.head? = w'.head? := by
  induction h with
  | refl => rfl
  | head hs _ ih => exact (hs.elim PathMove.head?_eq fun h' => h'.head?_eq.symm).trans ih

end MovesWithin

end LowDimensionalTopology.Tower
