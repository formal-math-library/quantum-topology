import Canon.WRT.Bracket
import Canon.Lemmas.LinkPoly.ChebyshevFraming

/-!
# The bracket of the unknot with one crossing and a Chebyshev colour, at a unit

The diagram of the unknot with one positive crossing, cabled by the Chebyshev polynomial `S_n`,
has at a unit `A` of a commutative ring the Kauffman bracket `μ_n ⟨e_n⟩`: the value
`⟨e_n⟩ = S_n(-A² - A⁻²)` of the round circle with this colour times the twist factor
`μ_n = (-1)ⁿ A ^ (n (n + 2))`, the unit `WRT.twistFactor A n`.  For `n = 2` the factor is `A ^ 8`.
This is the specialisation at `A` of the identity over the Laurent polynomials
`LinkPoly.multiBracket_kinkCode_chebyshevS_eq`, a sum over the states of the cables of the diagram.

## Main statements

* `WRT.multiBracketAt_kinkCode_chebyshevS`: the bracket of the diagram cabled by `S_n`.
* `WRT.multiBracketAt_kinkCode_C_mul_chebyshevS`: the same for a constant multiple of `S_n`.
-/

open Polynomial Diagram LaurentPolynomial

namespace WRT

variable {R : Type*} [CommRing R]

/-- The value at a unit `A` of the bracket `-A² - A⁻²` of a circle. -/
theorem eval₂_loopValue (A : Rˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) A StateSum.loopValue =
      -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) := by
  rw [StateSum.loopValue, map_sub, map_neg, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
    zpow_neg, zpow_ofNat]

/-- The bracket at a unit `A` of the diagram of the unknot with one positive crossing cabled by
the Chebyshev polynomial `S_n`: the twist factor `μ_n` times the value `⟨e_n⟩` of the round
circle with this colour. -/
theorem multiBracketAt_kinkCode_chebyshevS (A : Rˣ) (n : ℕ) :
    LinkPoly.multiBracketAt A (Example.kinkCode true) (fun _ => Chebyshev.S R (n : ℤ)) =
      ((twistFactor A n : Rˣ) : R) *
        (Chebyshev.S R (n : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) A)
    (LinkPoly.multiBracket_kinkCode_chebyshevS_eq true n)
  rw [LinkPoly.eval₂_multiBracket, ← LinkPoly.eval_chebyshevS_loopValue, map_mul,
    ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, eval₂_loopValue] at key
  simp only [Polynomial.Chebyshev.map_S] at key
  rw [key]
  congr 1
  have he : ((n : ℤ) ^ 2 + 2 * n) = ((n * (n + 2) : ℕ) : ℤ) := by push_cast; ring
  rw [if_pos trivial, map_mul, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_T, he,
    zpow_natCast, twistFactor, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- The bracket at a unit `A` of the diagram of the unknot with one positive crossing cabled by
a constant multiple `a S_n` of a Chebyshev polynomial is `a μ_n ⟨e_n⟩`. -/
theorem multiBracketAt_kinkCode_C_mul_chebyshevS (A : Rˣ) (a : R) (n : ℕ) :
    LinkPoly.multiBracketAt A (Example.kinkCode true)
        (fun _ => Polynomial.C a * Chebyshev.S R (n : ℤ)) =
      a * (((twistFactor A n : Rˣ) : R) *
        (Chebyshev.S R (n : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode true)
  have h := LinkPoly.multiBracketAt_sum_of_unique A (Example.kinkCode true) ({()} : Finset Unit)
    (fun _ => a) fun _ => Chebyshev.S R (n : ℤ)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h
  rw [h, multiBracketAt_kinkCode_chebyshevS]

end WRT
