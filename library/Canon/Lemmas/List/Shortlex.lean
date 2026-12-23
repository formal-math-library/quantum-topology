/-
The length-lexicographic ordering of words is a well-ordering that is kept inside longer words.
-/
import Mathlib.Data.List.Shortlex

namespace List.Shortlex

variable {α : Type*} {r : α → α → Prop} {u v : List α}

instance isWellOrder [IsWellOrder α r] : IsWellOrder (List α) (Shortlex r) where
  wf := wf IsWellFounded.wf

/-- The ordering is kept when the same letters are written before and after two words. -/
theorem append_append (h : Shortlex r u v) (x y : List α) :
    Shortlex r (x ++ u ++ y) (x ++ v ++ y) := by
  rw [append_assoc, append_assoc]
  refine append_left ?_ x
  rw [shortlex_def] at h ⊢
  rcases h with h | ⟨hl, h⟩
  · exact .inl (by simpa using h)
  · refine .inr ⟨by simpa using hl, ?_⟩
    induction h with
    | nil => simp at hl
    | rel h => exact .rel h
    | cons _ ih => exact .cons (ih (by simpa using hl))

end List.Shortlex
