import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning

/-!
# The sliced diagram of a closed braid word

Nested minima, one crossing of downward strands for each letter from the last to the first, and
nested maxima.
-/

namespace Canon.BraidWord

open SlicedTangle

variable {n : ℕ}

/-- The slice of a letter between downward strands, beside the upward return strands. -/
def closureLetterSlice (n : ℕ) (a : Fin (n - 1) × Bool) : Slice Unit (NoCoupon Unit) :=
  ⟨List.replicate a.1 ((), false), .crossing ((), false) ((), false) a.2,
    List.replicate (n - 2 - a.1) ((), false) ++ List.replicate n ((), true)⟩

/-- The sliced diagram of the closure of a word. -/
def closureSlices (w : BraidWord n) : List (Slice Unit (NoCoupon Unit)) :=
  cupsWord (List.replicate n ((), false)) ++
    (w.reverse.map (closureLetterSlice n) ++ capsWord (List.replicate n ((), false)))

theorem dualEnds_replicate (n : ℕ) :
    dualEnds (List.replicate n (((), false) : TangleEnd Unit)) =
      List.replicate n ((), true) := by
  simp [dualEnds, TangleEnd.flip]

theorem isPath_closureLetterSlices (l : List (Fin (n - 1) × Bool)) :
    IsPath (List.replicate n (((), false) : TangleEnd Unit) ++ List.replicate n ((), true))
      (l.map (closureLetterSlice n))
          (List.replicate n ((), false) ++ List.replicate n ((), true)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hn : List.replicate n (((), false) : TangleEnd Unit) =
        List.replicate a.1 ((), false) ++ [((), false), ((), false)] ++
          List.replicate (n - 2 - a.1) ((), false) := by
      simp only [show [((), false), ((), false)] = List.replicate 2 (((), false) : TangleEnd Unit)
        from rfl, ← List.replicate_add]
      congr 1
      have := a.1.isLt
      omega
    refine ⟨?_, ?_⟩
    · simp [closureLetterSlice, Slice.src, Generator.src, hn]
    · rw [show (closureLetterSlice n a).tgt =
          List.replicate n (((), false) : TangleEnd Unit) ++ List.replicate n ((), true) by
        simp [closureLetterSlice, Slice.tgt, Generator.tgt, hn]]
      exact ih

end Canon.BraidWord
