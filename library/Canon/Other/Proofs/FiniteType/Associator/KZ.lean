import Canon.Other.Proofs.FiniteType.Associator.MultipleZeta
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Powerset

/-!
# The Knizhnik–Zamolodchikov associator as a series in two variables

Words in the variables `A` and `B` are lists over `Fin 2`, with `0` for `A` and `1` for `B`.
The coefficients are given by the formula of Le and Murakami: every word beginning with `A` and
ending with `B` carries a multiple zeta value, and is spread over all words by the projection
which kills the other words.
-/

namespace Canon.FiniteType.KZ

/-- A word is convergent if it is empty, or begins with `A` and ends with `B`. -/
def IsConvergent (w : List (Fin 2)) : Prop :=
  w.head? ≠ some 1 ∧ w.getLast? ≠ some 0

instance (w : List (Fin 2)) : Decidable (IsConvergent w) := inferInstanceAs (Decidable (_ ∧ _))

/-- The exponents read off from a word from left to right, `k` letters `A` being pending: every
`B` gives one more than the number of the letters `A` directly before it. -/
def zetaArgsAux : ℕ → List (Fin 2) → List ℕ
  | _, [] => []
  | k, c :: w => if c = 0 then zetaArgsAux (k + 1) w else (k + 1) :: zetaArgsAux 0 w

/-- The arguments of the multiple zeta value of a convergent word, in Zagier's order: the word
`A^p₁ B^q₁ ⋯ A^pₗ B^qₗ` gives `(1^(qₗ-1), pₗ+1, …, 1^(q₁-1), p₁+1)`. -/
def zetaArgs (w : List (Fin 2)) : List ℕ :=
  (zetaArgsAux 0 w).reverse

/-- The word obtained from `w` by moving the letters in the positions `S` out: the letters `B`
among them to the far left, the letters `A` among them to the far right. -/
def moveOut (w : List (Fin 2)) (S : Finset (Fin w.length)) : List (Fin 2) :=
  List.replicate {i ∈ S | w[i.1] = 1}.card (1 : Fin 2) ++
    ((List.finRange w.length).filter (· ∉ S)).map (fun i => w[i.1]) ++
    List.replicate {i ∈ S | w[i.1] = 0}.card (0 : Fin 2)

/-- The coefficient of `v` in the regularisation of the word `w`: expand `w(A - α, B - β)`, then
replace `β` by `B` written leftmost and `α` by `A` written rightmost. -/
def regularisedCoeff (w v : List (Fin 2)) : ℤ :=
  ∑ S : Finset (Fin w.length), if moveOut w S = v then (-1) ^ S.card else 0

/-- The coefficient of the word `v` in the series `Φ_KZ(A, B)` of Knizhnik and Zamolodchikov.
For `v` of length `n` it is the sum over convergent words `w` of length `n`
of `(-1)^(number of B in w) * ζ(zetaArgs w)` times the coefficient of `v` in the
regularisation of `w`.



-/
noncomputable def coeff (v : List (Fin 2)) : ℂ :=
  ∑ u : Fin v.length → Fin 2,
    if IsConvergent (List.ofFn u) then
      (-1 : ℂ) ^ (List.ofFn u).count 1 * (multipleZeta (zetaArgs (List.ofFn u)) : ℂ) *
        (regularisedCoeff (List.ofFn u) v : ℂ)
    else 0

end Canon.FiniteType.KZ
