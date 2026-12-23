import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Complex
open scoped Real UpperHalfPlane RealInnerProductSpace

noncomputable section

namespace Matrix

variable {n : Type*}

/-- An even integral matrix: a symmetric matrix `A = (aᵢⱼ)` with integer entries whose diagonal
entries `aᵢᵢ` are even; exactly the matrices for which `Q(x) = ½ xᵀAx` is integral on `ℤᵐ`.
Positive definiteness is not part of the notion.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered (eq. 37).
Catalogue: nt-def-even-integral-symmetric-matrix. -/
def IsEvenIntegral (A : Matrix n n ℤ) : Prop :=
  A.IsSymm ∧ ∀ i, Even (A i i)

variable [Fintype n] [DecidableEq n]

/-- The level `N = N_Q` of the quadratic form with even integral matrix `A`: the smallest positive
integer `N` such that `N · A⁻¹` (inverse over `ℚ`) is again an even integral matrix. For `m = 0`
the level is `1`; for singular `A` Mathlib's `A⁻¹ = 0` also gives `1` (outside the source).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-level-of-a-quadratic-form-or-lattice. -/
def level (A : Matrix n n ℤ) : ℕ :=
  sInf {N : ℕ | 0 < N ∧ ∃ B : Matrix n n ℤ, B.IsEvenIntegral ∧
    B.map ((↑) : ℤ → ℚ) = (N : ℚ) • (A.map ((↑) : ℤ → ℚ))⁻¹}

/-- The discriminant `Δ = Δ_Q = (−1)^{m/2} det A` of the quadratic form with `m × m` even integral
matrix `A`; for even `m` it is `≡ 0, 1 (mod 4)`. The source works with `m` even; for odd `m` the
exponent is `⌊m/2⌋`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-discriminant-of-a-quadratic-form-kronecker-symbol-character. -/
def quadraticDiscr (A : Matrix n n ℤ) : ℤ :=
  (-1) ^ (Fintype.card n / 2) * A.det

/-- `χ` is the character `χ_Δ` of the quadratic form with even integral matrix `A`: a Dirichlet
character modulo the level `N` of `A` with `χ(p) = (Δ/p)` (Legendre symbol, here `jacobiSym`,
which agrees with it at primes) for every odd prime `p ∤ N`. Without these conditions there may be none. For `A = [2]` (level `4`, `Δ = 2`) one needs
`χ(3) = (2/3) = -1` and `χ(7) = (2/7) = 1`, although `3 ≡ 7 (mod 4)`. For singular `A` (junk
level `1`, `Δ = 0`) one needs `χ(p) = 0`, but the character mod `1` takes the value `1`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-discriminant-of-a-quadratic-form-kronecker-symbol-character. -/
def IsDiscrCharacter {N : ℕ} (A : Matrix n n ℤ) (χ : DirichletCharacter ℂ N) : Prop :=
  N = A.level ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ N →
    χ (p : ZMod N) = (jacobiSym A.quadraticDiscr p : ℂ)

/-- A polynomial `P ∈ ℂ[x₁, …, xₘ]` is spherical of degree `d` with respect to the quadratic form
`Q(x) = ½ xᵀAx`: `P` is homogeneous of degree `d` and `Δ_Q P = 0`, where `Δ_Q` is the Laplace
operator in coordinates in which `Q` is `Σ yᵢ²`. In the coordinates `x`, `Δ_Q` is a positive
multiple of `Σᵢⱼ (A⁻¹)ᵢⱼ ∂ᵢ∂ⱼ`, hence (for `det A > 0`) of `Σᵢⱼ adj(A)ᵢⱼ ∂ᵢ∂ⱼ`, used here.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-theta-series-with-spherical-polynomial-coefficients. -/
def IsSpherical (A : Matrix n n ℤ) (d : ℕ) (P : MvPolynomial n ℂ) : Prop :=
  P.IsHomogeneous d ∧
    ∑ i, ∑ j, (A.adjugate i j : ℂ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0

end Matrix

namespace QuadraticForm

variable {Λ : Type*} [AddCommGroup Λ] [Module ℤ Λ]

/-- The representation numbers `R_Q(n) = #{x ∈ Λ | Q(x) = n}` of a quadratic form, the Fourier
coefficients of its theta series (`Nat.card`, so `0` if the set is infinite).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered (eq. 36).
Catalogue: nt-def-theta-series-of-a-quadratic-form. -/
def representationNumber (Q : QuadraticForm ℤ Λ) (n : ℕ) : ℕ :=
  Nat.card {x : Λ // Q x = n}

/-- The theta series `Θ_Q(z) = Σ_{x ∈ Λ} q^{Q(x)} = Σ_{n ≥ 0} R_Q(n) qⁿ`, `q = e^{2πiz}`, of a
(positive definite, integral) quadratic form on a lattice `Λ ≅ ℤᵐ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered (eq. 36).
Catalogue: nt-def-theta-series-of-a-quadratic-form. -/
def thetaSeries (Q : QuadraticForm ℤ Λ) (z : ℍ) : ℂ :=
  ∑' x : Λ, cexp (2 * π * I * Q x * z)

/-- The theta series weighted by a polynomial `P`: `Θ_{Q,P}(z) = Σ_{x ∈ ℤᵐ} P(x) q^{Q(x)}`; the
source takes `P` spherical with respect to `Q` (`Matrix.IsSpherical` for the Gram matrix of `Q`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-theta-series-with-spherical-polynomial-coefficients. -/
def thetaSeriesWeighted {n : Type*} (Q : QuadraticForm ℤ (n → ℤ)) (P : MvPolynomial n ℂ)
    (z : ℍ) : ℂ :=
  ∑' x : n → ℤ, MvPolynomial.eval (fun i => (x i : ℂ)) P * cexp (2 * π * I * Q x * z)

/-- `Q` is an extremal lattice: `(Λ, Q)` is a positive definite even unimodular lattice of rank
`m = 2k` and the minimum of `Q(x)` over `x ≠ 0` equals the bound `r = dim M_k(Γ₁) = ⌊k/12⌋ + 1
= ⌊m/24⌋ + 1` (the minimum is attained and is `≥ r`). The zero lattice has no minimum and is not
extremal.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-extremal-lattice. -/
def IsExtremal (Q : QuadraticForm ℤ Λ) : Prop :=
  LinearMap.BilinForm.IsPosDefEvenUnimodular Q.polarBilin ∧
    (∃ x, x ≠ 0 ∧ Q x = (Module.finrank ℤ Λ / 24 + 1 : ℕ)) ∧
    ∀ x, x ≠ 0 → ((Module.finrank ℤ Λ / 24 + 1 : ℕ) : ℤ) ≤ Q x

end QuadraticForm

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A lattice `L` in a euclidean space is unimodular: it is integral (`(x, y) ∈ ℤ` for
`x, y ∈ L`) and its covolume (`ZLattice.covolume L`) is `1`, the covolume of `ℤᵐ`.
This is the standard notion; the source's lattices are even
(`Q(x) = x²/2` integer-valued), while this one also admits odd unimodular lattices such as `ℤᵐ`
(even unimodular is `LinearMap.BilinForm.IsPosDefEvenUnimodular`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.2,
unnumbered.
Catalogue: nt-def-unimodular-lattice. -/
def IsUnimodular (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, ⟪x, y⟫ = k) ∧ ZLattice.covolume L = 1

end ZLattice
