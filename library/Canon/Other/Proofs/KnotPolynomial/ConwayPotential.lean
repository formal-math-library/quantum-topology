import Canon.Other.Proofs.Braid.LabelledClosure
import Canon.Other.Proofs.KnotPolynomial.MultivariableAlexander
import Canon.Other.Proofs.Lemmas.Braid.Burau.Coloured
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Alexander–Conway function with its sign

Up to sign the Alexander–Conway function of a link is the symmetrised multivariable Alexander
polynomial at the squares of the variables, divided by `t - t⁻¹` for a knot. It is taken here as a
function of the logarithms of the coordinates, so that half-integral exponents need no choice of
square root. Its sign is read off closed braids: on a braid whose strands
carry the variables of their components it is the principal minor of the coloured Burau matrix
less one, times a monomial, the parity of the number of crossings and the inverse of the
difference between the last variable and its inverse.

## See more

* J. Murakami, *A state model for the multi-variable Alexander polynomial*, Pacific J. Math. 157
  (1993).
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Theorem 3.11.
-/

noncomputable section

open Complex

namespace Canon

/-- The value at the point `tⱼ = exp (w j)` of `p` at the squares `exp (2 w j)`, divided by
`t - t⁻¹` when there is one variable; it is `0` where that denominator vanishes. -/
def alexanderConwayValue {m : ℕ} (p : AddMonoidAlgebra ℤ (Fin m → ℚ)) (w : Fin m → ℂ) : ℂ :=
  (p.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * w j)) /
    (if m = 1 then ∏ j, (exp (w j) - exp (-w j)) else 1)

/-- A function of the logarithms `w j` of the coordinates `tⱼ = exp (w j)` is, up to sign, the
Alexander–Conway function of a non-empty oriented link: `± Δ (t₁ ^ 2, …, tₘ ^ 2)` with `Δ` the
symmetrised multivariable Alexander polynomial, divided by `t - t⁻¹` for a knot, where
`Δ (1) = 1` fixes the sign and the value at the pole `t = t⁻¹` is `0`. The Alexander–Conway
function, its sign included, is `Link.IsAlexanderConwayFunction`. -/
def Link.IsUnsignedAlexanderConwayFunction (L : Link) (f : (Fin L.numComponents → ℂ) → ℂ) :
    Prop :=
  L.numComponents ≠ 0 ∧
  ∃ p : AddMonoidAlgebra ℤ (Fin L.numComponents → ℚ), L.IsSymmetrisedAlexanderPolynomial p ∧
    (L.numComponents = 1 → (p.coeff.sum fun _ c => c) = 1) ∧ f = alexanderConwayValue p

namespace BraidWord

/-- With the logarithms `u` of the variables at the top of a braid word: the sum over the
crossings of the sign times half the sum of the logarithms of the two strands that meet. -/
def crossingSum {n : ℕ} : BraidWord n → (Fin n → ℂ) → ℂ
  | [], _ => 0
  | l :: w, u =>
    (if l.2 then 1 else -1) * ((u (BraidGroup.left l.1) + u (BraidGroup.right l.1)) / 2) +
      crossingSum w (labelBelow l u)

/-- With `tₚ = exp (u p)` at the top of a word on `n + 1` strands, the numerator of the
Alexander–Conway function of its closure over `tₙ - tₙ⁻¹`: the minor without the last row and
column of the coloured Burau matrix at the squares `tₚ ^ 2` less one, times `(-1)` to the number
of letters, the product of the `tₚ` with `p < n`, and `exp` of minus `crossingSum`. -/
def potentialNumerator {n : ℕ} (w : BraidWord (n + 1)) (u : Fin (n + 1) → ℂ) : ℂ :=
  (-1) ^ w.length * exp (∑ p : Fin n, u p.castSucc - crossingSum w u) *
    ((burauMatrix w (fun p => Units.mk0 (exp (2 * u p)) (exp_ne_zero _)) - 1).submatrix
      Fin.castSucc Fin.castSucc).det

end BraidWord

/-- A function of the logarithms `u j` of the variables `tⱼ = exp (u j)` is the Alexander–Conway
function, or Conway potential function, of an oriented link, its sign included: up to sign it is
the symmetrised multivariable Alexander polynomial in the squares of the variables, divided by
`t - t⁻¹` for a knot, and the sign is that of the state model on closed braids, so that the Hopf
link with linking number `1` has the value `1`.


-/
def Link.IsAlexanderConwayFunction (L : Link) (f : (Fin L.numComponents → ℂ) → ℂ) : Prop :=
  L.IsUnsignedAlexanderConwayFunction f ∧
  ∀ (φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ i, IsFraming (L.curve i) (φ i)) (n : ℕ) (w : BraidWord (n + 1))
    (c : Fin (n + 1) → Fin L.numComponents),
    BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) ⟨L, φ, hφ⟩ c →
    ∀ u : Fin L.numComponents → ℂ, exp (u (c (Fin.last n))) ≠ exp (-u (c (Fin.last n))) →
      f u * (exp (u (c (Fin.last n))) - exp (-u (c (Fin.last n)))) =
        w.potentialNumerator (u ∘ c)

end Canon
