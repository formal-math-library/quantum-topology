import Mathlib.NumberTheory.BernoulliPolynomials

open scoped Nat

noncomputable section

namespace Polynomial

/-- The `m`-th Bernoulli polynomial in Milnor–Stasheff's normalisation,
`Pₘ(t) = Bₘ(t) / m!`, where `Bₘ = Polynomial.bernoulli m` is Mathlib's (classical) Bernoulli
polynomial. It is the image of `tᵐ/m!` under the operator `D / (eᴰ - 1)`, and is characterised
by `P₀ = 1` and, for `m ≥ 1`, `Pₘ' = Pₘ₋₁` with `∫₀¹ Pₘ(t) dt = 0`. Thus `P₁(t) = t - 1/2` and
`P₂(t) = t²/2 - t/2 + 1/12`. Coefficients are rational, as for Mathlib's `bernoulli`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Sharifi, Iwasawa Theory, Definition 4.2.8; Sahu, A note on the spaces of Eisenstein series
on general congruence subgroups, arXiv:2312.10627.
Catalogue: ht-def-bernoulli-polynomial. -/
def bernoulliDivFactorial (m : ℕ) : ℚ[X] :=
  ((m ! : ℚ)⁻¹) • bernoulli m

end Polynomial
