import Mathlib.NumberTheory.Chebyshev

namespace Complex

/-- The **classical zero-free region** `Z(β) = {s ∈ ℂ : 10 ≥ Re s ≥ 1 - β / log(|Im s| + 2)}`
of the Riemann zeta function, for a parameter `β` (the source takes `0 < β < 1` small). It is
closed, symmetric under conjugation, and its left boundary approaches `Re s = 1` as
`|Im s| → ∞`; for small `β`, `ζ` has no zeros in it.

See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Appendix A,
Lemma A.1 (definition given in the statement), p. 51.
Catalogue: nt-def-classical-zero-free-region-for-the-riemann-zeta-function. -/
def classicalZeroFreeRegion (β : ℝ) : Set ℂ :=
  {s | 1 - β / Real.log (|s.im| + 2) ≤ s.re ∧ s.re ≤ 10}

/-- The **contour `Γ₀`**: `Γ₀(t) = -β / log(|t| + 2) + i t` for `-∞ < t < ∞`, the left boundary
of `Z(β) - 1`, traversed upwards. For `β > 0` it lies to the left of the origin.

See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Appendix A,
eq. (A.1), p. 51.
Catalogue: nt-con-contours-0-and-2. -/
noncomputable def zeroFreeContour (β t : ℝ) : ℂ :=
  ((-β / Real.log (|t| + 2) : ℝ) : ℂ) + t * I

/-- The **contour `Γ₂`**: `Γ₂(t) = 1 + i t` for `-∞ < t < ∞`, the vertical line `Re s = 1`
traversed upwards, to the right of the origin. For `z ∈ Z(β) - 1` (with `β` small) and `z'` on
`Γ₂`, `ζ(1 + z + z')` has no pole.

See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Appendix A,
eq. (A.1), p. 51.
Catalogue: nt-con-contours-0-and-2. -/
def reOneContour (t : ℝ) : ℂ :=
  1 + t * I

/-- A function `φ` is *bounded on vertical strips* if, for all real `a, b`, it is bounded on the
strip `a ≤ Re s ≤ b` as `Im s → ±∞`: there are `C` and `T` with `‖φ s‖ ≤ C` for every `s` in
the strip with `|Im s| ≥ T`. Poles or growth in a bounded part of a strip are allowed.

Original citation: Milne, Modular Functions and Modular Forms, p. 102.
See more: Ressler, A Hecke correspondence theorem for automorphic integrals with symmetric rational
period functions on the Hecke groups, arXiv:0808.1270, §6, equation (27).
Catalogue: nt-def-bounded-on-vertical-strips. -/
def IsBoundedOnVerticalStrips {E : Type*} [Norm E] (φ : ℂ → E) : Prop :=
  ∀ a b : ℝ, ∃ C T : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖φ s‖ ≤ C

end Complex

namespace ArithmeticFunction

/-- The **divisors of `n` prime to `N`**: `d_N(n)` is the number of positive divisors `d` of `n`
with `gcd(d, N) = 1`, as an arithmetic function of `n` (value `0` at `n = 0`). For `N = 1` it
is the divisor-counting function `σ 0`.

See more: Deligne–Serre, *Formes modulaires de poids 1*, §9(a), within the proof of
Théorème 9.1, p. 527.
Catalogue: nt-not-d-n-n-divisors-of-n-prime-to-n. -/
def coprimeDivisorCount (N : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => (n.divisors.filter fun d => d.Coprime N).card, by simp⟩

end ArithmeticFunction
