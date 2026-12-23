import Canon.Lemmas.AkutsuDeguchiOhtsuki.Bracket
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.DihedralRep
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsukiBracket

/-!
# The quotients of sines of the composite relation

The proof of the relation between the two factors of a composite subfactor uses the numbers
`sin (nπ/k) / sin (π/k)` for natural numbers `k` and integers `n`. They are the official numbers
`[n] = (s^n - s^{-n}) / (s - s^{-1})` for `s = exp (π√-1/k)`, for all `k` and `n`.
-/

namespace Published3.Links.SineQuotient

/-- **Quotients of sines.** For every natural number `k` and every integer `n`, the number
`sin (nπ/k) / sin (π/k)` of the proof is the official number `[n]` for `s = exp (π√-1/k)`; for
`k = 0` and `k = 1` both are `0`. -/
theorem cheb_eq_qBracket (k : ℕ) (n : ℤ) :
    (FarTopology.Subfactor.CompositeWord.cheb k n : ℂ) = AkutsuDeguchiOhtsuki.qBracket k n := by
  rw [AkutsuDeguchiOhtsuki.qBracket_eq_sin_div, FarTopology.Subfactor.CompositeWord.cheb]
  push_cast
  rw [mul_div_assoc]

end Published3.Links.SineQuotient
