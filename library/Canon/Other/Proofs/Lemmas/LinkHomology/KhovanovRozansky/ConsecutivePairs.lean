import Mathlib.Data.List.Basic
import Mathlib.Data.List.Rotate

/-!
# Pairs of consecutive members of a list

The arcs between the marks of an edge are the pairs of consecutive members of its list of points,
the later one first; those of a circle are these for the list closed up by its first member.
Inserting a point splits them.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {α β : Type*}

/-- The pairs of consecutive members of a list, the later one first. -/
def consecutivePairs (l : List α) : List (α × α) := l.tail.zip l

lemma map_consecutivePairs (f : α → β) (l : List α) :
    (consecutivePairs l).map (Prod.map f f) = consecutivePairs (l.map f) := by
  rw [consecutivePairs, consecutivePairs, ← List.map_tail, List.zip_map]

lemma consecutivePairs_append_cons : ∀ (l r : List α) (a : α),
    consecutivePairs (l ++ a :: r) = consecutivePairs (l ++ [a]) ++ consecutivePairs (a :: r)
  | [], r, a => by simp [consecutivePairs]
  | [x], r, a => by simp [consecutivePairs]
  | x :: y :: l, r, a => by
    have ih := consecutivePairs_append_cons (y :: l) r a
    simp only [consecutivePairs, List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]

/-- A point after a nonempty list adds the pair it forms with the last member. -/
lemma consecutivePairs_append_singleton (l : List α) (hl : l ≠ []) (a : α) :
    consecutivePairs (l ++ [a]) = consecutivePairs l ++ [(a, l.getLast hl)] := by
  obtain ⟨l, z, rfl⟩ : ∃ l' z, l = l' ++ [z] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_concat_getLast hl).symm⟩
  rw [List.append_assoc, List.singleton_append, consecutivePairs_append_cons]
  simp [consecutivePairs]

/-- Inserting `a` between a nonempty list and another. -/
lemma consecutivePairs_insert (l r : List α) (hl : l ≠ []) (a : α) :
    consecutivePairs (l ++ a :: r) =
      consecutivePairs l ++ (a, l.getLast hl) :: consecutivePairs (a :: r) := by
  rw [consecutivePairs_append_cons, consecutivePairs_append_singleton l hl, List.append_assoc,
    List.singleton_append]

/-- Joining a nonempty list to another. -/
lemma consecutivePairs_append (l r : List α) (hl : l ≠ []) :
    consecutivePairs (l ++ r) =
      consecutivePairs l ++ consecutivePairs (l.getLast hl :: r) := by
  conv_lhs => rw [← List.dropLast_concat_getLast hl, List.append_assoc, List.singleton_append]
  rw [consecutivePairs_append_cons, List.dropLast_concat_getLast hl]

/-- The pairs round a circle are those of the list closed up by its first member. -/
lemma zip_rotate_one_eq_consecutivePairs (l : List α) :
    (l.rotate 1).zip l = consecutivePairs (l ++ l.take 1) := by
  cases l with
  | nil => rfl
  | cons a t =>
    have h : (t ++ [a]).length = (a :: t).length := by simp
    simp only [consecutivePairs, List.rotate_cons_succ, List.rotate_zero, List.take_succ_cons,
      List.take_zero, List.cons_append, List.tail_cons]
    rw [← List.cons_append, ← List.append_nil (t ++ [a]), List.zip_append h]
    simp

end Canon.LinkHomology.KhovanovRozansky
