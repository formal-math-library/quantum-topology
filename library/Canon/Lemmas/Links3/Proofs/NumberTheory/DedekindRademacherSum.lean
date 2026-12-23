/-
The sums of products of integral sawtooth values are Dedekind–Rademacher sums.
-/
import Canon.Lemmas.Knot.SliceRibbon.PretzelLens
import Canon.Published3.NumberTheory.DedekindRademacherSum

/-!
# Sawtooth sums of lens spaces

`PretzelColour.pairSum n p s` is the sum over a period of the products of the values at `i` and at
`p (s - i)` of a sawtooth function with integral values and the period `n`.  These values are those
of the function `((x / n))`, multiplied by `2 n`, so the sum is `4 n²` times a sum of Rademacher.

## Main results

* `Published3.Links.DedekindRademacherSum.pairSum_eq`.
-/

namespace Published3.Links.DedekindRademacherSum

/-- The sawtooth function of period `n` with integral values is `2 n` times the sawtooth function of
period `1`. -/
theorem sawtooth_eq {n : ℕ} (hn : n ≠ 0) (x : ℤ) :
    (Knot.LensDefect.sawtooth n x : ℚ) = 2 * n * Int.sawtooth ((x : ℚ) / n) := by
  have h : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Int.sawtooth, Int.fract_div_intCast_eq_div_intCast_mod, Knot.LensDefect.sawtooth]
  by_cases hx : x % n = 0
  · simp [hx]
  · rw [if_neg hx, if_neg (div_ne_zero (Int.cast_ne_zero.2 hx) h)]
    push_cast
    field_simp

/-- **The sawtooth sums of a lens space are Dedekind–Rademacher sums**: the sum for `n`, `p` and `s`
is `(2 n)² s(-p, n; p s / n, 0)`. -/
theorem pairSum_eq (n : ℕ) (p s : ℤ) :
    (PretzelColour.pairSum n p s : ℚ) =
      (2 * n) ^ 2 * dedekindRademacherSum (-p) n ((p * s : ℚ) / n) 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [PretzelColour.pairSum]
  rw [PretzelColour.pairSum, dedekindRademacherSum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, sawtooth_eq hn, sawtooth_eq hn, show (((p * (s - i) : ℤ) : ℚ) / n) =
    ((-p : ℤ) * ((i : ℚ) + 0) / n + p * s / n) by push_cast; ring, sawtooth, sawtooth]
  push_cast
  ring_nf

end Published3.Links.DedekindRademacherSum
