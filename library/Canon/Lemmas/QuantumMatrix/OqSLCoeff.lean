import Canon.Lemmas.QuantumMatrix.OqSLQuotient
import Canon.Lemmas.QuantumMatrix.WordMonomial
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The spans of the word monomials in `O_q(SL_n)`

The image in `O_q(SL_n)` of the part of degree `m` of the quantum matrix bialgebra `O_q(M_n)` is the
span `QuantumGroup.OqSL.wordSpan R q n m` of the monomials `x_{IJ}` of the words `I`, `J` of
length `m`: the space of the matrix coefficients of the `m`-th tensor power of the vector comodule.
As the quantum determinant is `1` in `O_q(SL_n)`, the span for the length `m` lies in the span for
the length `m + n`; the spans exhaust `O_q(SL_n)`; hence every finitely generated submodule of
`O_q(SL_n)` lies in the sum of the spans for any `n` consecutive large lengths.

## Main results

* `QuantumGroup.OqSL.wordSpan_eq_span_mono`: the span as the span of the images of the monomials.
* `QuantumGroup.OqSL.iSup_wordSpan`: the spans exhaust `O_q(SL_n)`.
-/

universe u

namespace QuantumGroup

namespace OqSL

open OqM

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

variable (R q n) in
/-- The span in `O_q(SL_n)` of the monomials of the words of length `m`: the image of the part of
degree `m` of `O_q(M_n)`. -/
def wordSpan (m : ℕ) : Submodule R (OqSL R q n).1 :=
  (degree R q n m).map (toOqSL : OqM R q n →ₐ[R] (OqSL R q n).1).toLinearMap

/-- The span for the length `m` is spanned by the images of the monomials of the words of length
`m`. -/
theorem wordSpan_eq_span_mono (m : ℕ) :
    wordSpan R q n m = Submodule.span R (Set.range fun p : (Fin m → Fin n) × (Fin m → Fin n) =>
      toOqSL (OqM.mono p.1 p.2 : OqM R q n)) := by
  rw [wordSpan, degree_eq_span_mono, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The spans of the word monomials exhaust `O_q(SL_n)`. -/
theorem iSup_wordSpan : ⨆ m, wordSpan R q n m = ⊤ := by
  classical
  simp only [wordSpan]
  rw [← Submodule.map_iSup,
    (DirectSum.Decomposition.isInternal (degree R q n)).submodule_iSup_eq_top, Submodule.map_top,
    LinearMap.range_eq_top]
  exact toOqSL_surjective

end OqSL

end QuantumGroup
