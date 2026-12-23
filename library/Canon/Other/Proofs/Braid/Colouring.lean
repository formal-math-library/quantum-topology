import Canon.Other.Proofs.Braid.Basic

/-!
# Colours on the strands of a braid word

The ends on the bottom of a braid word are coloured; each letter exchanges the colours of its two
strands. A colouring of the bottom is one of the closed braid when the top gets the same colours.
-/

namespace Canon.BraidWord

variable {κ : Type*} {n : ℕ}

/-- The colours above a letter in position `p`, when `c` gives those below it: the colours of the
two strands change places. -/
def coloursAbove (c : Fin (n + 1) → κ) (p : Fin n) : Fin (n + 1) → κ :=
  c ∘ Equiv.swap p.castSucc p.succ

/-- The colours on the top of a braid word, read from the bottom, when `c` gives those on its
bottom.


-/
def topColours (c : Fin (n + 1) → κ) : BraidWord (n + 1) → Fin (n + 1) → κ
  | [] => c
  | l :: w => topColours (coloursAbove c l.1) w

@[simp]
theorem topColours_nil (c : Fin (n + 1) → κ) : topColours c ([] : BraidWord (n + 1)) = c := rfl

@[simp]
theorem topColours_cons (c : Fin (n + 1) → κ) (l : Fin n × Bool) (w : BraidWord (n + 1)) :
    topColours c (l :: w) = topColours (coloursAbove c l.1) w := rfl

end Canon.BraidWord
