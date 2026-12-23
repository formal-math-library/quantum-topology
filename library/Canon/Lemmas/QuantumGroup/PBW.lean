/-
Lemmas on the ordered monomials in the root vectors of a word.
-/
import Canon.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.RootVectorValues

/-!
# Lemmas on PBW monomials

The ordered monomials of the empty word, of a one-letter word and of a two-letter word.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
variable (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- The monomial `e^m` of the empty word is `1`. -/
theorem pbwMonomialE_nil (m : Fin 0 → ℕ) : pbwMonomialE v C e f g ginv [] m = 1 := by
  simp [pbwMonomialE]

/-- The monomial `f^n` of the empty word is `1`. -/
theorem pbwMonomialF_nil (n : Fin 0 → ℕ) : pbwMonomialF v C e f g ginv [] n = 1 := by
  simp [pbwMonomialF]

/-- The monomial `E^(n)` of the empty word is `1`. -/
theorem pbwDividedE_nil (n : Fin 0 → ℕ) : pbwDividedE v C e f g ginv [] n = 1 := by
  simp [pbwDividedE]

/-- The monomial `F^(m)` of the empty word is `1`. -/
theorem pbwDividedF_nil (m : Fin 0 → ℕ) : pbwDividedF v C e f g ginv [] m = 1 := by
  simp [pbwDividedF]

/-- The monomial `e^m` of a one-letter word is a power of the generator. -/
theorem pbwMonomialE_singleton (i : I) (m : Fin 1 → ℕ) :
    pbwMonomialE v C e f g ginv [i] m = e i ^ m 0 := by
  simp [pbwMonomialE, rootVectorE]

/-- The monomial `f^n` of a one-letter word is a power of the generator. -/
theorem pbwMonomialF_singleton (i : I) (n : Fin 1 → ℕ) :
    pbwMonomialF v C e f g ginv [i] n = f i ^ n 0 := by
  simp [pbwMonomialF, rootVectorF]

/-- The monomial `E^(n)` of a one-letter word is a divided power of the generator. -/
theorem pbwDividedE_singleton (i : I) (n : Fin 1 → ℕ) :
    pbwDividedE v C e f g ginv [i] n = dividedPowerB (v ^ C.d i) (e i) (n 0) := by
  simp [pbwDividedE, rootVectorE]

/-- The monomial `F^(m)` of a one-letter word is a divided power of the generator. -/
theorem pbwDividedF_singleton (i : I) (m : Fin 1 → ℕ) :
    pbwDividedF v C e f g ginv [i] m = dividedPowerB (v ^ C.d i) (f i) (m 0) := by
  simp [pbwDividedF, rootVectorF]

/-- The monomial `e^m` of a two-letter word: the power of the first root vector comes first. -/
theorem pbwMonomialE_pair (i j : I) (m : Fin 2 → ℕ) :
    pbwMonomialE v C e f g ginv [i, j] m =
      e i ^ m 0 * rootVectorE v C e f g ginv [i, j] (1 : Fin 2) ^ m 1 := by
  simp [pbwMonomialE, rootVectorE, List.ofFn_succ]

/-- The monomial `f^n` of a two-letter word: the power of the second root vector comes
first. -/
theorem pbwMonomialF_pair (i j : I) (n : Fin 2 → ℕ) :
    pbwMonomialF v C e f g ginv [i, j] n =
      rootVectorF v C e f g ginv [i, j] (1 : Fin 2) ^ n 1 * f i ^ n 0 := by
  simp [pbwMonomialF, rootVectorF, List.ofFn_succ]

/-- The monomial `E^(n)` of a two-letter word: the divided power of the second root vector
comes first. -/
theorem pbwDividedE_pair (i j : I) (n : Fin 2 → ℕ) :
    pbwDividedE v C e f g ginv [i, j] n =
      dividedPowerB (v ^ C.d j) (rootVectorE v C e f g ginv [i, j] (1 : Fin 2)) (n 1) *
        dividedPowerB (v ^ C.d i) (e i) (n 0) := by
  simp [pbwDividedE, rootVectorE, List.ofFn_succ]

/-- The monomial `F^(m)` of a two-letter word: the divided power of the second root vector
comes first. -/
theorem pbwDividedF_pair (i j : I) (m : Fin 2 → ℕ) :
    pbwDividedF v C e f g ginv [i, j] m =
      dividedPowerB (v ^ C.d j) (rootVectorF v C e f g ginv [i, j] (1 : Fin 2)) (m 1) *
        dividedPowerB (v ^ C.d i) (f i) (m 0) := by
  simp [pbwDividedF, rootVectorF, List.ofFn_succ]

end QuantumGroup
