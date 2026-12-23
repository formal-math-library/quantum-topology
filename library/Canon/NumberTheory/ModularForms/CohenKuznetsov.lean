import Canon.NumberTheory.ModularForms.Quasimodular
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Pochhammer

open UpperHalfPlane hiding I
open Complex
open scoped Real MatrixGroups Derivative

noncomputable section

namespace Derivative

/-- The Cohen–Kuznetsov generating series `Σ_n F_n Xⁿ / (n! (k)_n)` of a sequence of functions
`F_n` on `ℍ` in weight `k`, `(k)_n = k(k+1)⋯(k+n-1)` the rising Pochhammer symbol; a coefficient
with `(k)_n = 0` (`k ∈ {0, -1, …, 1 - n}`) is `0` (`x / 0 = 0`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, eq. (60), p. 53.
Catalogue: nt-con-cohen-kuznetsov-series. -/
def cohenKuznetsovOf (k : ℂ) (F : ℕ → ℍ → ℂ) : PowerSeries (ℍ → ℂ) :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℂ) * (ascPochhammer ℂ n).eval k)⁻¹ • F n

/-- The Cohen–Kuznetsov series `f_D(z, X) = Σ_n Dⁿf(z) Xⁿ / (n! (k)_n)` of `f` of weight `k`,
`D = (2πi)⁻¹ d/dz`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, eq. (60), p. 53.
Catalogue: nt-con-cohen-kuznetsov-series. -/
def cohenKuznetsov (k : ℂ) (f : ℍ → ℂ) : PowerSeries (ℍ → ℂ) :=
  cohenKuznetsovOf k fun n ↦ normalizedDerivOfComplex^[n] f

/-- The modified Cohen–Kuznetsov series `f_∂(z, X) = Σ_n ∂ⁿf(z) Xⁿ / (n! (k)_n)`, `∂ⁿ` the
iterated Maass–Shimura operator `∂_{k+2n-2} ⋯ ∂_k` (so `f_D = e^{X/4πy} f_∂`, eq. (62)).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, eqs. (62)-(63), p. 54.
Catalogue: nt-con-modified-cohen-kuznetsov-series-built-from-the-operator. -/
def modifiedCohenKuznetsov (k : ℂ) (f : ℍ → ℂ) : PowerSeries (ℍ → ℂ) :=
  cohenKuznetsovOf k fun n ↦ maassShimuraIter k n f

/-- The modified derivatives `ϑ^[n] f` of `f` of weight `k` on `Γ₁`: `ϑ^[0] f = f`,
`ϑ^[1] f = ϑ_k f` and `ϑ^[r+1] f = ϑ_{k+2r}(ϑ^[r] f) - r(k+r-1) (E₄/144) ϑ^[r-1] f`, with Mathlib's
Serre derivative `ϑ_k = D - (k/12) E₂` and the normalised `E₄ = 1 + 240q + ⋯`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, eq. (64), pp. 54-55.
Catalogue: nt-con-modified-derivatives-n-f-built-from-the-serre-derivative. -/
def modifiedSerreDerivative (k : ℂ) (f : ℍ → ℂ) : ℕ → ℍ → ℂ
  | 0 => f
  | 1 => serreDerivative k f
  | r + 2 => fun z ↦ serreDerivative (k + 2 * (r + 1)) (modifiedSerreDerivative k f (r + 1)) z -
      (r + 1) * (k + r) * (ModularForm.E₄ z / 144) * modifiedSerreDerivative k f r z

/-- The modified derivatives `ϑ_φ^[n] f` relative to `φ` (a Serre function of `Γ`):
`ϑ_φ^[0] f = f` and `ϑ_φ^[r+1] f = ϑ_φ(ϑ_φ^[r] f) + r(k+r-1) ω ϑ_φ^[r-1] f`, `ϑ_φ` taken in weight
`k + 2r` and `ω = Dφ - φ²` (the term vanishes at `r = 0`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, eq. (67), p. 55.
Catalogue: nt-con-modified-derivatives-n-f-for-a-general-discrete-group. -/
def modifiedSerreDerivativeWith (φ : ℍ → ℂ) (k : ℂ) (f : ℍ → ℂ) : ℕ → ℍ → ℂ
  | 0 => f
  | 1 => serreDerivativeWith φ k f
  | r + 2 => fun z ↦
      serreDerivativeWith φ (k + 2 * (r + 1)) (modifiedSerreDerivativeWith φ k f (r + 1)) z +
        (r + 1) * (k + r) * serreOmega φ z * modifiedSerreDerivativeWith φ k f r z

/-- The series `f_ϑ(z, X) = Σ_n ϑ^[n]f(z) Xⁿ / (n! (k)_n)` on `Γ₁` (`= e^{-X E₂/12} f_D`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, unnumbered, p. 55
(between eqs. (64) and (65)).
Catalogue: nt-con-cohen-kuznetsov-type-series-attached-to-the-modified-derivat. -/
def serreCohenKuznetsov (k : ℂ) (f : ℍ → ℂ) : PowerSeries (ℍ → ℂ) :=
  cohenKuznetsovOf k (modifiedSerreDerivative k f)

/-- The series `f_{ϑ_φ}(z, X) = Σ_n ϑ_φ^[n]f(z) Xⁿ / (n! (k)_n)` (`= e^{-φX} f_D`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, eq. (68), p. 55.
Catalogue: nt-con-cohen-kuznetsov-type-series-attached-to-n-f. -/
def serreCohenKuznetsovWith (φ : ℍ → ℂ) (k : ℂ) (f : ℍ → ℂ) : PowerSeries (ℍ → ℂ) :=
  cohenKuznetsovOf k (modifiedSerreDerivativeWith φ k f)

open MvPolynomial in
/-- `P_n(Q, R) ∈ ℚ[Q, R]` (`Q = X 0`, `R = X 1`): `P_0 = Q` and
`P_{n+1} = -(R/3) ∂P_n/∂Q - (Q²/2) ∂P_n/∂R - n(n+3) Q P_{n-1}/144` (`P_{-1}` irrelevant), so that
`ϑ^[n] E₄ = P_n(E₄, E₆)`.
See more: Zagier, *Elliptic modular forms and their applications*, proof of Proposition 28, p. 88.
Catalogue: nt-con-the-recursively-defined-polynomials-p-n-q-r-and-p-n-t. -/
def modifiedSerrePoly : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => X 0
  | 1 => -(C (1 / 3) * X 1 * pderiv 0 (X 0)) - C (1 / 2) * X 0 ^ 2 * pderiv 1 (X 0)
  | n + 2 => -(C (1 / 3) * X 1 * pderiv 0 (modifiedSerrePoly (n + 1))) -
      C (1 / 2) * X 0 ^ 2 * pderiv 1 (modifiedSerrePoly (n + 1)) -
      C (((n : ℚ) + 1) * (n + 4) / 144) * X 0 * modifiedSerrePoly n

open Polynomial in
/-- `p_n(t) ∈ ℚ[t]` with `P_n(Q, R) = Q^{1+n/2} p_n(R/Q^{3/2})`: `p_0 = 1` and
`p_{n+1} = ((t² - 1)/2) p_n' - ((n+2)/6) t p_n - (n(n+3)/144) p_{n-1}` (the recursion forced by
that of `P_n`).
See more: Zagier, *Elliptic modular forms and their applications*, proof of Proposition 28, p. 88.
Catalogue: nt-con-the-recursively-defined-polynomials-p-n-q-r-and-p-n-t. -/
def modifiedSerrePolyOneVar : ℕ → ℚ[X]
  | 0 => 1
  | 1 => C (1 / 2) * (X ^ 2 - 1) * derivative 1 - C (1 / 3) * X
  | n + 2 => C (1 / 2) * (X ^ 2 - 1) * derivative (modifiedSerrePolyOneVar (n + 1)) -
      C (((n : ℚ) + 3) / 6) * X * modifiedSerrePolyOneVar (n + 1) -
      C (((n : ℚ) + 1) * (n + 4) / 144) * modifiedSerrePolyOneVar n

end Derivative

namespace ModularForm

/-- `Ψ = Σ_{n ≥ h} f_n D^{-n}` (`f_n = Ψ.coeff n`) is a `κ`-twisted `Γ`-invariant
pseudodifferential operator: `Ψ(γz) = (cz+d)^κ Ψ(z) (cz+d)^{-κ}` for `γ ∈ Γ` (`κ = 0`: invariant).
The source's `f_n` are in `Hol₀(ℍ)`; here their growth is subexponential uniformly in `x ∈ ℝ`, which
is the same for `f_n` with a real period but asks more where `∞` is not a cusp of `Γ`.
With `J = cz+d`, `D_{γz} = J² D` and Bol's identity `(J²D)^{-n} = J^{1-n} D^{-n} J^{-n-1}`, the
`D^{-N}` coefficients agree by `D^{-n} g = Σ_j C(-n, j) (Dʲ g) D^{-n-j}`, `(cz+d)^κ` principal.
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, 'Exotic Multiplications
of Modular Forms', p. 57.
Catalogue: nt-con-twisted-invariant-pseudodifferential-operators-on-the-upper. -/
structure IsTwistedInvariantPseudoDiff (Γ : Subgroup SL(2, ℝ)) (κ : ℂ)
    (Ψ : LaurentSeries (ℍ → ℂ)) : Prop where
  /-- The coefficients are holomorphic of subexponential growth, uniformly in `x`. -/
  coeff_mem : ∀ n, Ψ.coeff n ∈ holomorphicModerateGrowth
  /-- The transformation law, coefficient of `D^{-N}` by coefficient. -/
  smul_eq : ∀ γ ∈ Γ, ∀ (N : ℤ) (z : ℍ),
    ∑ j ∈ Finset.range (N - Ψ.order + 1).toNat, (Ring.choose ((j : ℤ) - N) j : ℂ) *
        (Ψ.coeff (N - j) (γ • z) * denom γ z ^ (1 - (N - j)) *
          Derivative.normalizedDerivOfComplex^[j] (fun w : ℍ ↦ denom γ w ^ (-(N - j) - 1)) z) =
      ∑ j ∈ Finset.range (N - Ψ.order + 1).toNat, (Ring.choose ((j : ℤ) - N) j : ℂ) *
        (denom γ z ^ κ * Ψ.coeff (N - j) z *
          Derivative.normalizedDerivOfComplex^[j] (fun w : ℍ ↦ denom γ w ^ (-κ)) z)

end ModularForm
