import Canon.NumberTheory.ModularForms.EisensteinSeries.DirichletCharacter
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

noncomputable section

namespace CongruenceSubgroup

/-- `µ₀(N) = ∏_{p ∣ N} (p^{v_p(N)} + p^{v_p(N) - 1})`, the index of `Γ₀(N)` in `SL₂(ℤ)`. Here
`µ₀(1) = 1` (empty product) and `µ₀(0) = 0`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.1, p. 92, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
def gamma0Index (N : ℕ) : ℕ :=
  if N = 0 then 0 else
    ∏ p ∈ N.primeFactors, (p ^ N.factorization p + p ^ (N.factorization p - 1))

/-- `µ₀,₂(N)`, the number of elliptic points of order `2` of `Γ₀(N)`: `0` if `4 ∣ N`, and
otherwise `∏_{p ∣ N} (1 + (-4/p))` with the Kronecker symbol (so the factor at `p = 2` is `1`).
See more: Stein, *Modular Forms: A Computational Approach*, §6.1, p. 92, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
def gamma0EllipticTwo (N : ℕ) : ℕ :=
  if 4 ∣ N then 0 else
    ∏ p ∈ N.primeFactors, (1 + if p = 2 then ZMod.χ₈ (-4) else jacobiSym (-4) p).toNat

/-- `µ₀,₃(N)`, the number of elliptic points of order `3` of `Γ₀(N)`: `0` if `2 ∣ N` or `9 ∣ N`,
and otherwise `∏_{p ∣ N} (1 + (-3/p))` with the Kronecker symbol (`(-3/3) = 0`).
See more: Stein, *Modular Forms: A Computational Approach*, §6.1, p. 92, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
def gamma0EllipticThree (N : ℕ) : ℕ :=
  if 2 ∣ N ∨ 9 ∣ N then 0 else
    ∏ p ∈ N.primeFactors, (1 + if p = 2 then ZMod.χ₈ (-3) else jacobiSym (-3) p).toNat

/-- `c₀(N) = Σ_{d ∣ N} φ(gcd(d, N/d))`, the number of cusps of `X₀(N)` (`0` at `N = 0`).
See more: Stein, *Modular Forms: A Computational Approach*, §6.1, p. 92, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
def gamma0CuspCount (N : ℕ) : ℕ :=
  ∑ d ∈ N.divisors, (d.gcd (N / d)).totient

/-- `g₀(N) = 1 + µ₀(N)/12 - µ₀,₂(N)/4 - µ₀,₃(N)/3 - c₀(N)/2`, the genus of `X₀(N)`, in `ℚ`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.1, p. 92, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
def gamma0Genus (N : ℕ) : ℚ :=
  1 + (gamma0Index N : ℚ) / 12 - (gamma0EllipticTwo N : ℚ) / 4 - (gamma0EllipticThree N : ℚ) / 3 -
    (gamma0CuspCount N : ℚ) / 2

/-- `µ₁(N)`, the index of `±Γ₁(N)` in `SL₂(ℤ)`: `µ₀(N)` for `N ≤ 2` and `φ(N) µ₀(N) / 2` otherwise
(exact: `φ(N)` is even for `N ≥ 3`). The factor `1/2` is what makes `g₁(N)` the genus of `X₁(N)`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.2, p. 96, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
def gamma1Index (N : ℕ) : ℕ :=
  if N ≤ 2 then gamma0Index N else N.totient * gamma0Index N / 2

/-- `µ₁,₂(N)`, the number of elliptic points of order `2` of `Γ₁(N)`: `0` for `N ≥ 4`, `µ₀,₂(N)`
otherwise.
See more: Stein, *Modular Forms: A Computational Approach*, §6.2, p. 96, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
def gamma1EllipticTwo (N : ℕ) : ℕ :=
  if 4 ≤ N then 0 else gamma0EllipticTwo N

/-- `µ₁,₃(N)`, the number of elliptic points of order `3` of `Γ₁(N)`: `0` for `N ≥ 4`, `µ₀,₃(N)`
otherwise.
See more: Stein, *Modular Forms: A Computational Approach*, §6.2, p. 96, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
def gamma1EllipticThree (N : ℕ) : ℕ :=
  if 4 ≤ N then 0 else gamma0EllipticThree N

/-- `c₁(N)`, the number of cusps of `X₁(N)`: `c₀(N)` for `N ≤ 2`, `3` for `N = 4`, and otherwise
`(1/2) Σ_{d ∣ N} φ(d) φ(N/d)` (exact for `N ≥ 3`, `N ≠ 4`).
See more: Stein, *Modular Forms: A Computational Approach*, §6.2, p. 96, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
def gamma1CuspCount (N : ℕ) : ℕ :=
  if N ≤ 2 then gamma0CuspCount N else if N = 4 then 3 else
    (∑ d ∈ N.divisors, d.totient * (N / d).totient) / 2

/-- `g₁(N) = 1 + µ₁(N)/12 - µ₁,₂(N)/4 - µ₁,₃(N)/3 - c₁(N)/2`, the genus of `X₁(N)`, in `ℚ`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.2, p. 96, unnumbered.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
def gamma1Genus (N : ℕ) : ℚ :=
  1 + (gamma1Index N : ℚ) / 12 - (gamma1EllipticTwo N : ℚ) / 4 - (gamma1EllipticThree N : ℚ) / 3 -
    (gamma1CuspCount N : ℚ) / 2

end CongruenceSubgroup

namespace ModularForm

/-- The Cohen–Oesterlé local factor `λ(p, N, s)`, `s = v_p(c)` for the conductor `c` of the
character, `r = v_p(N)`: `p^{r/2} + p^{r/2 - 1}` if `2s ≤ r` and `r` is even, `2 p^{(r-1)/2}` if
`2s ≤ r` and `r` is odd, `2 p^{r-s}` if `2s > r`. The source takes `p ∣ N`; for `r = 0` (`p ∤ N`,
`p` not prime, or `N = 0`) the factor is `1`, so `∏_p λ` over any finite set of primes containing
those dividing `N` is the source's product.
See more: Stein, *Modular Forms: A Computational Approach*, §6.3, p. 98, unnumbered (in the statement
of the Cohen–Oesterlé formula).
Catalogue: nt-def-the-local-factor-p-n-vp-c. -/
def cohenOesterleLocalFactor (p N s : ℕ) : ℕ :=
  let r := N.factorization p
  if r = 0 then 1
  else if 2 * s ≤ r then (if Even r then p ^ (r / 2) + p ^ (r / 2 - 1) else 2 * p ^ ((r - 1) / 2))
  else 2 * p ^ (r - s)

end ModularForm

namespace ZMod

/-- `A₃(N) = {x ∈ ℤ/Nℤ : x² + x + 1 = 0}`, indexing the cube-root-of-unity character sum of the
Cohen–Oesterlé formula.
See more: Stein, *Modular Forms: A Computational Approach*, §6.3, p. 98, unnumbered (in the statement
of the Cohen–Oesterlé formula).
Catalogue: nt-def-the-set-a3-n. -/
def cohenOesterleA3 (N : ℕ) : Set (ZMod N) :=
  {x | x ^ 2 + x + 1 = 0}

/-- `A₄(N) = {x ∈ ℤ/Nℤ : x² + 1 = 0}`, the square roots of `-1` modulo `N`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.3, p. 98, unnumbered (in the statement
of the Cohen–Oesterlé formula).
Catalogue: nt-def-the-set-a4-n. -/
def cohenOesterleA4 (N : ℕ) : Set (ZMod N) :=
  {x | x ^ 2 + 1 = 0}

end ZMod

namespace DirichletCharacter

/-- Algorithm 6.9, steps (d)–(g), at a prime `p ≡ 1 (mod 4)` with `p ^ e ∥ N`: the least generator
`a ≥ 2` of `(ℤ/pℤ)ˣ` (Algorithm 4.4's output, found by testing `a^k ≢ 1` for `0 < k < p - 1`),
`ω = a^{(p-1)/4} mod p`, the least `x ∈ [0, N)` with `x ≡ ω (mod p)` and `x ≡ 1 (mod N/p^e)`
(Chinese remainder theorem), and finally `x^{p^{e-1}} mod N`, a square root of `-1` mod `p^e`
congruent to `1` mod `N/p^e`. Returned as a natural number in `[0, N)`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 6.9, p. 99.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
def a4LocalRoot (N p e : ℕ) : ℕ :=
  let a := ((List.range' 2 (p - 2)).find? fun g ↦
    (List.range (p - 2)).all fun k ↦ g ^ (k + 1) % p != 1).getD 0
  let ω := a ^ ((p - 1) / 4) % p
  let x := ((List.range N).find? fun x ↦ x % p == ω && x % (N / p ^ e) == 1 % (N / p ^ e)).getD 0
  x ^ p ^ (e - 1) % N

variable {N : ℕ}

/-- Algorithm 6.9 (K. Buzzard): the output `t` for `Σ_{x ∈ A₄(N)} ε(x)`, the product over the
primes `p ∣ N`, `p^e ∥ N`, of the local factors: `0` if `p ≡ 3 (mod 4)` or `p = 2, e > 1` (the
source's early return of `0`); `1` if `p = 2, e = 1`; and otherwise `s + s³`, `s = ε(x)` for the
root `x` of `a4LocalRoot`. This is `2s` in the source's cases `s = ±1`; the source leaves
`s = ±i` (the `p`-component of `ε` odd) open, and `s + s³ = 0` is the value of the product
identity in its proof (`ε(x³)` is `ε` at the other local root). `0` for `N = 0` (`A₄(0) = ∅`).
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 6.9, p. 99.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
def sumA4Algorithm (ε : DirichletCharacter ℂ N) : ℂ :=
  if N = 0 then 0 else
    ∏ p ∈ N.primeFactors,
      if p % 4 = 3 then 0
      else if p = 2 then (if N.factorization p = 1 then 1 else 0)
      else ε (a4LocalRoot N p (N.factorization p) : ZMod N) +
        ε (a4LocalRoot N p (N.factorization p) : ZMod N) ^ 3

end DirichletCharacter
