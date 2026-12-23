import Canon.Lemmas.WKnot.CycleSum
import Canon.WKnot.Word
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The weight of a word of arrow ends

The matrix of a word and the polynomial in variables `X 0, X 1, …` attached to it: the sum
over the permutations of the arrows of the products over the cycles, where a fixed point
contributes `X 0` and a cycle of length `n ≥ 2` contributes `X (n - 1)` times the product of
the entries of the matrix along the cycle.
-/

namespace WKnot

variable {ι : Type*} [DecidableEq ι]

/-- The entry `(i, j)` of the matrix of a word, for two different arrows `i` and `j`: `1` if
the head of `j` comes before the tail of `i`, else `0`, minus `1` if the head of `j` comes
before the head of `i`, else `0`. The diagonal entries are `1`. -/
def spanEntry (w : List (ι ⊕ ι)) (i j : ι) : ℤ :=
  if i = j then 1 else
    (if w.idxOf (Sum.inr j) < w.idxOf (Sum.inl i) then 1 else 0) -
      (if w.idxOf (Sum.inr j) < w.idxOf (Sum.inr i) then 1 else 0)

/-- The weight of a word: the sum over the permutations of its arrows of the products over
the cycles of `X (n - 1)`, `n` the length of the cycle, times the product of the entries of
the matrix of the word along the cycle. -/
noncomputable def wordWeight (w : List (ι ⊕ ι)) : MvPolynomial ℕ ℚ :=
  cycleSum (fun n => MvPolynomial.X (n - 1))
    (fun i j => ((spanEntry w i j : ℤ) : MvPolynomial ℕ ℚ)) (tails w).toFinset

end WKnot
