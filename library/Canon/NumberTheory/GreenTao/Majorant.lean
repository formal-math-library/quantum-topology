import Canon.Combinatorics.Additive.GowersNorm.Pseudorandom
import Canon.NumberTheory.PrimeCounting.Chebyshev
import Mathlib.NumberTheory.Primorial

open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

namespace Nat

/-- The **W-trick modulus** `W = ∏_{p ≤ w} p`: the product of the primes not exceeding the real
parameter `w`, in applications `w = w(N)` tending slowly to infinity with `N`. It is the primorial
of `⌊w⌋`, and `W = 1` for `w < 2`. The W-trick restricts attention to the residue class
`n ≡ 1 (mod W)`, that is, to the numbers `W m + 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, footnote 5.
Catalogue: nt-con-w-trick. -/
def wTrickModulus (w : ℝ) : ℕ :=
  primorial ⌊w⌋₊

end Nat

namespace ArithmeticFunction

/-- The **W-tricked von Mangoldt function** `Λ̃`. With `W = Nat.wTrickModulus w`,
`Λ̃(n) = (φ(W)/W) log(W n + 1)` when `W n + 1` is prime, and `Λ̃(n) = 0` otherwise. When
`W n + 1` is a higher prime power, `Λ̃(n) = 0`, unlike `Λ(W n + 1)`. At `n = 0` the value is `0`,
since `1` is not prime.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §9, unnumbered
(prose).
Catalogue: nt-def-w-tricked-von-mangoldt-function. -/
def wTrickedVonMangoldt (w : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (Nat.wTrickModulus w * n + 1).Prime then
      ((Nat.wTrickModulus w).totient / Nat.wTrickModulus w : ℝ) *
        Real.log (Nat.wTrickModulus w * n + 1 : ℕ)
    else 0, if_neg (by simpa only [mul_zero, zero_add] using Nat.not_prime_one)⟩

/-- The **Goldston–Yıldırım truncated divisor sum** `Λ_R(n) = Σ_{d ∣ n, d ≤ R} μ(d) log(R/d)`,
for a real parameter `R`. For `R > 0` this equals `Σ_{d ∣ n} μ(d) log(R/d)_+`. For `R < 1` it
vanishes identically. Once `R ≥ n ≥ 2` it equals `Λ(n)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 9.2.
Catalogue: nt-def-goldston-y-ld-r-m-truncated-divisor-sum. -/
def goldstonYildirimSum (R : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R), (μ d : ℝ) * Real.log (R / d),
    by simp only [Nat.divisors_zero, Finset.filter_empty, Finset.sum_empty]⟩

end ArithmeticFunction

/-- The **local factor** `ω_X(p)` of a system of affine-linear forms
`θ_i(x) = Σ_j L_ij x_j + b_i` (`i < m`) in `t` variables with integer coefficients, at the modulus
`p`, for a set `X` of indices. It is the probability that `θ_i(x) ≡ 0 (mod p)` for every `i ∈ X`
when `x` is uniform in `(ℤ/pℤ)^t`: `ω_X(p) = E(∏_{i ∈ X} 1_{θ_i(x) ≡ 0 (mod p)} | x ∈ (ℤ/pℤ)^t)`.
So `ω_∅(p) = 1` and `0 ≤ ω_X(p) ≤ 1`. The source takes `p` prime and `θ_i = W ψ_i + 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, eq. (10.3),
p. 43.
Catalogue: nt-def-singular-series-local-factor. -/
def singularSeriesLocalFactor {m t : ℕ} (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (X : Finset (Fin m)) (p : ℕ) [NeZero p] : ℝ :=
  𝔼 x : Fin t → ZMod p, ∏ i ∈ X, if ∑ j, (L i j : ZMod p) * x j + b i = 0 then (1 : ℝ) else 0

/-- The **Green–Tao majorant** `ν : ℤ_N → ℝ⁺` for the primes. Put `W = Nat.wTrickModulus (w N)`,
`R = N^{k⁻¹ 2^{-k-4}}` and `ε_k = 1/(2^k (k+4)!)`. For `x ∈ ℤ_N` with representative
`n = x.val ∈ {0, …, N-1}`, `ν(x) = (φ(W)/W) Λ_R(W n + 1)² / log R` when
`ε_k N ≤ n ≤ 2 ε_k N`, and `ν(x) = 1` otherwise. The source has `k ≥ 3` and `N` a large prime.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 9.3.
Catalogue: nt-def-green-tao-majorant-measure. -/
def greenTaoMajorant (k : ℕ) (w : ℕ+ → ℝ) (N : ℕ+) (x : ZMod N) : ℝ :=
  let W := Nat.wTrickModulus (w N)
  let R : ℝ := ((N : ℕ) : ℝ) ^ ((k : ℝ) * 2 ^ (k + 4))⁻¹
  let ε : ℝ := ((2 : ℝ) ^ k * (k + 4).factorial)⁻¹
  if ε * (N : ℕ) ≤ x.val ∧ (x.val : ℝ) ≤ 2 * ε * (N : ℕ) then
    (W.totient / W : ℝ) * ArithmeticFunction.goldstonYildirimSum R (W * x.val + 1) ^ 2 /
      Real.log R
  else 1

end
