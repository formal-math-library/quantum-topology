import Canon.Other.Proofs.Lemmas.Braid.Traced.Basic
import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# The traced braid of a sliced diagram

Below a line with `p` downward and `p` upward ends a sliced diagram is a traced braid with `p`
open strands: the downward ends enter it at the top, and its open ends at the bottom turn to the
front and rise, in the same order, as the upward ends. An upward strand thus passes over every
downward one. Each elementary tangle changes this braid at two numbers only, those of the
downward and of the upward ends to its left.
-/

namespace Canon.TracedBraid

open SlicedTangle

/-- A new pair of ends, the downward one at place `i` and the upward one at place `j`. -/
def cup (i j : ℕ) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  ⟨x.1 + 1, path _ 0 i * BraidGroup.shift 1 (by omega) x.2 * (path _ 0 j)⁻¹⟩

/-- With `p` open strands, the ends at the places `i` and `j` are closed up. -/
def cap (p i j : ℕ) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  ⟨x.1, path _ i (p - 1) * x.2 * (path _ j (p - 1))⁻¹⟩

/-- A crossing of two downward strands. -/
def above (i : ℕ) (o : Bool) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  ⟨x.1, letter _ i o * x.2⟩

/-- A crossing of two upward strands. -/
def below (j : ℕ) (o : Bool) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  ⟨x.1, x.2 * letter _ j o⟩

/-- A crossing with the lower ends `a` and `b`, the left one on top when `o` holds, at the places
`i` and `j` among `p` pairs. Where an upward strand passes under a downward one, the crossing is
turned into one of two downward strands. -/
def crossing (p i j : ℕ) (a b o : Bool) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  match a, b, o with
  | false, false, o => above i o x
  | true, true, o => below j o x
  | true, false, true => x
  | false, true, false => x
  | true, false, false => cap (p + 1) i j (above i true (cup (i + 1) (j + 1) x))
  | false, true, true => cap (p + 1) (i + 1) (j + 1) (above i false (cup i j x))

/-- The number of downward ends. -/
def downs (s : List (TangleEnd Unit)) : ℕ := s.countP fun a => !a.2

/-- The number of upward ends. -/
def ups (s : List (TangleEnd Unit)) : ℕ := s.countP fun a => a.2

/-- The effect of one slice. -/
def evalSlice (y : Slice Unit (NoCoupon Unit)) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  match y.gen with
  | .crossing a b o => crossing (downs y.src) (downs y.left) (ups y.left) a.2 b.2 o x
  | .cup _ => cup (downs y.left) (ups y.left) x
  | .cap _ => cap (downs y.src) (downs y.left) (ups y.left) x
  | .coupon box => nomatch box

/-- The effect of a word of slices. -/
def eval : List (Slice Unit (NoCoupon Unit)) → (Σ n, BraidGroup n) → Σ n, BraidGroup n
  | [], x => x
  | y :: w, x => eval w (evalSlice y x)

/-- The braid of a word of slices that starts from the empty line. -/
def value (w : List (Slice Unit (NoCoupon Unit))) : Σ n, BraidGroup n := eval w ⟨0, 1⟩

theorem eval_append (w v : List (Slice Unit (NoCoupon Unit))) (x : Σ n, BraidGroup n) :
    eval (w ++ v) x = eval v (eval w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih => exact ih _

end Canon.TracedBraid
