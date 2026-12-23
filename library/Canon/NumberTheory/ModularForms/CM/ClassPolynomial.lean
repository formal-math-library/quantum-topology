import Canon.NumberTheory.ModularForms.CM.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Multiset
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

open Complex Polynomial
open scoped UpperHalfPlane MatrixGroups Real

noncomputable section

namespace BinaryQuadraticForm

/-- The value `f(z_Q)` of `f : ℍ → ℂ` at the root `z_Q ∈ ℍ` of a form with `A > 0`, `B² − 4AC < 0`
(`0` otherwise; every positive definite form qualifies).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (82), p. 72.
Catalogue: nt-def-hilbert-class-polynomial. -/
def evalAtRoot (f : ℍ → ℂ) (Q : BinaryQuadraticForm ℤ) : ℂ :=
  if h : 0 < Q.coeffA ∧ Q.discr < 0 then f (upperHalfPlanePoint Q h.1 h.2) else 0

/-- The set `Γ₁\Q_D` of `SL(2, ℤ)`-classes of primitive positive definite forms of discriminant
`D`, in bijection with `Γ₁\Z_D`; it has `h(D)` elements.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (82), p. 72.
Catalogue: nt-def-hilbert-class-polynomial. -/
abbrev PrimitiveClass (D : ℤ) : Type :=
  Quotient ((MulAction.orbitRel (SL(2, ℤ))ᵐᵒᵖ (BinaryQuadraticForm ℤ)).comap
    ((↑) : primitivePosDefForms D → BinaryQuadraticForm ℤ))

/-- The Hilbert class polynomial `H_D(X) = ∏_{z ∈ Γ₁\Z_D} (X − j(z))`, monic of degree `h(D)`;
`H_D = 1` (empty product) unless `D` is a negative discriminant.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (82), p. 72.
Catalogue: nt-def-hilbert-class-polynomial. -/
def hilbertClassPolynomial (D : ℤ) : ℂ[X] :=
  ∏ᶠ c : PrimitiveClass D, (X - C (evalAtRoot ModularForm.jInvariant (c.out : _)))

open scoped Classical in
/-- The modified class ⸢polynomial⸣ `H*_D(X) = ∏_{r² ∣ D} H_{D/r²}(X)^{2/w(D/r²)}`, a formal
product `∏ (X − α)^{n_α}` with rational exponents, recorded as its exponent function `α ↦ n_α`
(e.g. `H*_{−12} = X^{1/3} (X − 54000)` is `0 ↦ 1/3, 54000 ↦ 1`); `1` (the zero function) unless
`D` is a negative discriminant.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 73,
prose, unnumbered formula.
Catalogue: nt-def-modified-class-polynomial-h-d-x. -/
def modifiedClassPolynomial (D : ℤ) : ℂ →₀ ℚ :=
  ∑ r ∈ (Finset.Icc 1 D.natAbs).filter (fun r : ℕ ↦ (r : ℤ) ^ 2 ∣ D),
    (2 / (Complex.quadraticOrder.unitCount (D / (r : ℤ) ^ 2) : ℚ)) •
      (hilbertClassPolynomial (D / (r : ℤ) ^ 2)).roots.toFinsupp.mapRange (↑) Nat.cast_zero

/-- The norm `J(D₁, D₂) = ∏_{z₁ ∈ Γ₁\Z_{D₁}, z₂ ∈ Γ₁\Z_{D₂}} (j(z₁) − j(z₂))` of the difference of
singular moduli. Defined for all `D₁, D₂` (the source assumes them coprime); `0` if `D₁ = D₂ < 0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (89), p. 77.
Catalogue: nt-def-j-d1-d2-norm-of-difference-of-singular-moduli. -/
def singularModuliDiffNorm (D₁ D₂ : ℤ) : ℂ :=
  ∏ᶠ c : PrimitiveClass D₁ × PrimitiveClass D₂,
    (evalAtRoot ModularForm.jInvariant (c.1.out : _) -
      evalAtRoot ModularForm.jInvariant (c.2.out : _))

/-- The trace `T(D) = Σ_{z ∈ Γ₁\Z_D} j₀(z)` of the singular moduli of discriminant `D`, with
`j₀ = j − 744` (`0` unless `D` is a negative discriminant).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 81,
prose.
Catalogue: nt-def-trace-of-singular-moduli. -/
def singularModuliTrace (D : ℤ) : ℂ :=
  ∑ᶠ c : PrimitiveClass D, evalAtRoot ModularForm.normalizedHauptmodul (c.out : _)

/-- The modified trace `T*(D) = Σ j₀(z_Q)`, over the `Γ₁`-classes of all (primitive or not)
positive definite forms `Q` of discriminant `D`, the class of `Q` weighted by
`1 / #Stab_{PSL(2, ℤ)}(Q) = 2 / #Stab_{SL(2, ℤ)}(Q)` (`1/2` at `i`, `1/3` at `ρ`), as in `h*(D)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 81,
prose.
Catalogue: nt-def-modified-trace-of-singular-moduli. -/
def modifiedSingularModuliTrace (D : ℤ) : ℂ :=
  ∑ᶠ c : Quotient ((MulAction.orbitRel (SL(2, ℤ))ᵐᵒᵖ (BinaryQuadraticForm ℤ)).comap
      ((↑) : {Q : BinaryQuadraticForm ℤ // Q.discr = D ∧ QuadraticMap.PosDef Q} →
        BinaryQuadraticForm ℤ)),
    ((2 / (Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (c.out : BinaryQuadraticForm ℤ)) : ℚ) :
      ℚ) : ℂ) * evalAtRoot ModularForm.normalizedHauptmodul (c.out : _)

end BinaryQuadraticForm

namespace UpperHalfPlane

/-- The Möbius action `z ↦ (a z + b)/(c z + d)` of an integral matrix `M = (a b; c d)` of
determinant `m > 0`, through `GL(2, ℝ)` (junk value `z` if `det M = 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 74,
prose.
Catalogue: nt-con-hecke-correspondence-10. -/
def intMatrixSMul (M : Matrix (Fin 2) (Fin 2) ℤ) (z : ℍ) : ℍ :=
  if h : (M.map ((↑) : ℤ → ℝ)).det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero _ h • z else z

/-- The Hecke correspondence `T_m ⊆ X × X`, `X = Γ₁\ℍ`: the image of the pairs `(z, M z)`,
`z ∈ ℍ`, `M` integral of determinant `m`. `T_1` is the diagonal.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 74,
prose.
Catalogue: nt-con-hecke-correspondence-10. -/
def heckeCorrespondence (m : ℕ+) :
    Set (MulAction.orbitRel.Quotient SL(2, ℤ) ℍ × MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :=
  {p | ∃ (z : ℍ) (M : Matrix (Fin 2) (Fin 2) ℤ), M.det = m ∧
    p = (Quotient.mk'' z, Quotient.mk'' (intMatrixSMul M z))}

end UpperHalfPlane

namespace ModularForm

/-- The product `Φ_m(X, j(z)) = ∏_{M ∈ Γ₁\M⁰_m} (X − j(M z))` over the `SL(2, ℤ)`-orbits (left
multiplication) of primitive integral matrices of determinant `m` (entries with gcd `1`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 70,
Remark.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, p. 35, prose.
Catalogue: nt-def-classical-modular-polynomial-n. -/
def modularPolynomialAt (m : ℕ+) (z : ℍ) : ℂ[X] :=
  ∏ᶠ c : Quot (fun M N : {M : Matrix (Fin 2) (Fin 2) ℤ //
      M.det = m ∧ ∀ d : ℤ, (∀ i j, d ∣ M i j) → IsUnit d} ↦
      ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = N),
    (X - C (jInvariant (UpperHalfPlane.intMatrixSMul c.out z)))

/-- The modular polynomial `Φ_m(X, Y) ∈ ℤ[X, Y]` (outer variable `Y`): the polynomial with
`Φ_m(X, j(z)) = ∏_{M ∈ Γ₁\M⁰_m} (X − j(M z))` for all `z` (unique, as `j` takes infinitely many
values; it exists by Zagier's Proposition 23, otherwise this is an unspecified junk value).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 70,
Remark.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, p. 35, prose.
Catalogue: nt-def-classical-modular-polynomial-n. -/
def modularPolynomial (m : ℕ+) : ℤ[X][X] :=
  Classical.epsilon fun P : ℤ[X][X] ↦ ∀ z : ℍ,
    (P.map (mapRingHom (Int.castRingHom ℂ))).eval (C (jInvariant z)) = modularPolynomialAt m z

/-- Zagier's weight-`3/2` form `g(z) = θ_M(z) E₄(4z) / η(4z)⁶ = q⁻¹ − 2 + 248 q³ − ⋯`, with
`θ_M(z) = Σ_{n ∈ ℤ} (−1)ⁿ q^{n²} = θ₂(1/2, 2z)`; holomorphic on `ℍ` (`η` has no zeros).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 81,
prose, preceding the Theorem on g(z).
Catalogue: nt-con-the-weight-3-2-form-g-z. -/
def singularModuliTraceForm (z : ℍ) : ℂ :=
  jacobiTheta₂ (1 / 2) (2 * z) * E₄ (UpperHalfPlane.ofComplex (4 * z)) / eta (4 * z) ^ 6

/-- A weight-`3/2` form `g_m = q^{−m} + O(1) = Σ B_m(n) qⁿ` in Kohnen's plus space on `Γ₀(4)`:
holomorphic on `ℍ` with `q`-expansion `toFun = Σ coeff(n) qⁿ` (`coeff = B_m`) whose only negative
exponent is `−m`, `B_m(n) = 0` unless `n ≡ 0, 3 (mod 4)`, and `g_m(γz) θ(z)³ = θ(γz)³ g_m(z)` for
`γ ∈ Γ₀(4)`, `θ(z) = Σ q^{n²}` (weight `3/2`, theta multiplier), and meromorphic at every cusp
(`|g_m(γz)| ≤ C e^{k Im z} |cz + d|^{3/2}` for `γ ∈ SL(2, ℤ)`, `Im z ≥ 1`). Empty unless
`m ≡ 0, 1 (mod 4)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 83,
prose ('The Borcherds Product Formula').
Catalogue: nt-con-the-weight-3-2-forms-g-m-and-their-coefficients-b-m-n. -/
structure TraceGeneratingForm (m : ℕ+) where
  /-- The form `g_m`. -/
  toFun : ℍ → ℂ
  /-- The coefficients `B_m(n)`. -/
  coeff : ℤ → ℂ
  hasSum_qExpansion : ∀ z : ℍ, HasSum (fun n : ℤ ↦ coeff n * cexp (2 * π * I * n * z)) (toFun z)
  coeff_neg_m : coeff (-(m : ℤ)) = 1
  coeff_neg : ∀ n : ℤ, n < 0 → n ≠ -(m : ℤ) → coeff n = 0
  coeff_plus : ∀ n : ℤ, (n % 4 = 1 ∨ n % 4 = 2) → coeff n = 0
  modular : ∀ γ ∈ CongruenceSubgroup.Gamma0 4, ∀ z : ℍ,
    toFun (γ • z) * jacobiTheta (2 * z) ^ 3 = jacobiTheta (2 * ↑(γ • z)) ^ 3 * toFun z
  /-- Meromorphy at every cusp `γ∞` of `Γ₀(4)`: the slash `g_m ∣_{3/2} γ` grows at most
  exponentially in `Im z`, i.e. has a finite principal part there. -/
  cusp_growth : ∀ γ : SL(2, ℤ), ∃ C k : ℝ, ∀ z : ℍ, 1 ≤ z.im →
    ‖toFun (γ • z)‖ ≤ C * Real.exp (k * z.im) * ‖UpperHalfPlane.denom γ z‖ ^ (3 / 2 : ℝ)

end ModularForm
