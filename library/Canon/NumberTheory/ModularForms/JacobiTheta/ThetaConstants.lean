import Canon.NumberTheory.ModularForms.ThetaSeries.QuadraticForm
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.DirichletCharacter.Basic

open Complex Matrix
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Manifold ModularForm

noncomputable section

namespace ModularForm

/-- Jacobi's theta function `θ(z) = Σ_{n ∈ ℤ} q^{n²} = 1 + 2q + 2q⁴ + 2q⁹ + ⋯`, `q = e^{2πiz}`: the
theta series attached to the quadratic form `x ↦ x²`, summed over `n ∈ ℤ`. In Mathlib's
normalisation it is `jacobiTheta (2z)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), eq. (29).
Catalogue: nt-def-jacobi-theta-function. -/
def theta (z : ℍ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * (n : ℂ) ^ 2 * z)

/-- The sign variant `θ_M(z) = Σ_{n ∈ ℤ} (−1)ⁿ q^{n²} = 1 − 2q + 2q⁴ − 2q⁹ + ⋯` of `θ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
pp. 27–28, unnumbered.
Catalogue: nt-def-variants-m-z-and-f-z-of-the-theta-function. -/
def thetaM (z : ℍ) : ℂ :=
  ∑' n : ℤ, (-1) ^ n * cexp (2 * π * I * (n : ℂ) ^ 2 * z)

/-- The shifted variant `θ_F(z) = Σ_{n ∈ ℤ + 1/2} q^{n²} = 2q^{1/4} + 2q^{9/4} + ⋯` of `θ`, with
`q^{n²} = e^{2πin²z}` for half-integral `n`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
pp. 27–28, unnumbered.
Catalogue: nt-def-variants-m-z-and-f-z-of-the-theta-function. -/
def thetaF (z : ℍ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * ((n : ℂ) + 1 / 2) ^ 2 * z)

/-- The theta constant `θ₂(z) = θ_F(z/2) = Σ_{n ∈ ℤ + 1/2} q^{n²/2}`, a function on `ℍ` for `Γ(2)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), eq. (32).
Catalogue: nt-def-jacobi-theta-constants-2-3-4. -/
def theta₂ (z : ℍ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z)

/-- The theta constant `θ₃(z) = θ(z/2) = Σ_{n ∈ ℤ} q^{n²/2}`; it is Mathlib's `jacobiTheta z`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), eq. (32).
Catalogue: nt-def-jacobi-theta-constants-2-3-4. -/
def theta₃ (z : ℍ) : ℂ :=
  jacobiTheta z

/-- The theta constant `θ₄(z) = θ_M(z/2) = Σ_{n ∈ ℤ} (−1)ⁿ q^{n²/2}`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), eq. (32).
Catalogue: nt-def-jacobi-theta-constants-2-3-4. -/
def theta₄ (z : ℍ) : ℂ :=
  ∑' n : ℤ, (-1) ^ n * cexp (π * I * (n : ℂ) ^ 2 * z)

/-- The two-variable theta function `θ₁(z, u) = Σ_{n ∈ ℤ} (−1)ⁿ q^{(n+1/2)²/2} e^{2πi(n+1/2)u}`
(sum over `ℤ + 1/2`, sign `ε`); its theta-nullwert `θ₁(z, 0)` vanishes identically.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 28,
unnumbered.
Catalogue: nt-con-jacobi-theta-functions-two-variable-theta-nullwerte. -/
def thetaFun₁ (z : ℍ) (u : ℂ) : ℂ :=
  ∑' n : ℤ, (-1) ^ n *
    cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z + 2 * π * I * ((n : ℂ) + 1 / 2) * u)

/-- The two-variable theta function `θ₂(z, u) = Σ_{n ∈ ℤ + 1/2} q^{n²/2} e^{2πinu}`; its
theta-nullwert `θ₂(z, 0)` is the theta constant `θ₂(z)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 28,
unnumbered.
Catalogue: nt-con-jacobi-theta-functions-two-variable-theta-nullwerte. -/
def thetaFun₂ (z : ℍ) (u : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z + 2 * π * I * ((n : ℂ) + 1 / 2) * u)

/-- The two-variable theta function `θ₃(z, u) = Σ_{n ∈ ℤ} q^{n²/2} e^{2πinu}` (Mathlib's
`jacobiTheta₂ u z`); its theta-nullwert `θ₃(z, 0)` is the theta constant `θ₃(z)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 28,
unnumbered.
Catalogue: nt-con-jacobi-theta-functions-two-variable-theta-nullwerte. -/
def thetaFun₃ (z : ℍ) (u : ℂ) : ℂ :=
  jacobiTheta₂ u z

/-- The two-variable theta function `θ₄(z, u) = Σ_{n ∈ ℤ} (−1)ⁿ q^{n²/2} e^{2πinu}`; its
theta-nullwert `θ₄(z, 0)` is the theta constant `θ₄(z)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 28,
unnumbered.
Catalogue: nt-con-jacobi-theta-functions-two-variable-theta-nullwerte. -/
def thetaFun₄ (z : ℍ) (u : ℂ) : ℂ :=
  ∑' n : ℤ, (-1) ^ n * cexp (π * I * (n : ℂ) ^ 2 * z + 2 * π * I * n * u)

/-- The Legendre modular function `λ(z) = (θ₂(z)/θ₃(z))⁴ = 16 η(z/2)⁸η(2z)¹⁶/η(z)²⁴`, a Hauptmodul
for `Γ(2)`. Defined by the theta quotient (`θ₃` has no zeros on `ℍ`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), eq. (72).
Catalogue: nt-def-modular-lambda-function. -/
def modularLambda (z : ℍ) : ℂ :=
  (theta₂ z / theta₃ z) ^ 4

/-- The Fricke involution `W_N = (1/√N)·(0 −1; N 0) ∈ SL(2, ℝ)`, `z ↦ −1/(Nz)`, for `N ≥ 1`; it
normalises `Γ₀(N)` and has order `2` in `PSL(2, ℝ)` (`W_N² = −1` in `SL(2, ℝ)`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 26,
unnumbered.
Catalogue: nt-def-fricke-involution. -/
def fricke (N : ℕ) [NeZero N] : SL(2, ℝ) :=
  ⟨!![0, -(√(N : ℝ))⁻¹; √(N : ℝ), 0], by
    have h : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))).ne'
    simp only [det_fin_two_of, mul_zero, neg_mul, ne_eq, h, not_false_eq_true, inv_mul_cancel₀,
      sub_neg_eq_add, zero_add]⟩

/-- The group `Γ₀⁺(N) = ⟨Γ₀(N), W_N⟩ = Γ₀(N) ∪ Γ₀(N)W_N`, as a subgroup of `GL(2, ℝ)` (the image
of the source's subgroup of `SL(2, ℝ)`), so that Mathlib's `ModularForm (Gamma0Plus N) k` applies.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 26,
unnumbered.
Catalogue: nt-def-fricke-involution. -/
def Gamma0Plus (N : ℕ) [NeZero N] : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.closure (insert (SpecialLinearGroup.toGL (fricke N))
    (((CongruenceSubgroup.Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) :
      Set (GL (Fin 2) ℝ)))

/-- `f` is a modular form of half-integral weight `k + 1/2` on the group `Γ` with the character
`ψ` of `Γ`: `f` is holomorphic on `ℍ`, and `g = f²` satisfies `g ∣[2k+1] γ = ψ(γ) g` for every
`γ ∈ Γ` and is a modular form of weight `2k + 1`, in Mathlib's sense, on a subgroup `Γ'` of finite
index in `Γ` on which `ψ` is trivial (this carries the conditions at the cusps).

The source does not define the notion in general. On p. 26 it describes it through the square
`f²`, a form of integral weight, referring back to the forms with character of p. 17. This is the
case `Γ = Γ₀(N)`, `ψ(γ) = χ(a)`, where `Γ'` may be taken to be `Γ₁(N)`. The source also treats
`θ_M` and `θ_F` on p. 28, and places `θ₂`, `θ₃`, `θ₄` on `Γ(2)`; there the square need not
transform by `χ(a)` for a Dirichlet character `χ` (`θ_F(z + 1)² = −θ_F(z)²`, a remark, not proved
in this module). Taking a character of the group `Γ`, and asking the conditions at the cusps on a
subgroup of finite index on which it is trivial, is a convention of this library; the source does
not settle it. No multiplier system for `f` itself is fixed.

The regime. The predicate is typed for EVERY subgroup `Γ` of `GL(2, ℝ)` and every character of
it, and says nothing of the groups meant: this is wider than any use in the source. The groups
the source names for half-integral weight are `Γ₀(4)` and `Γ(2)` (p. 28, and the three theta
functions of (32) on `Γ(2)`), subgroups of finite index in `SL(2, ℤ)`; they enter here through
`SpecialLinearGroup.mapGL ℝ`. On a group without cusps the conditions at the cusps carried by
`ModularForm` on `Γ'` ask nothing, and the predicate is then holomorphy and the transformation
law of `f²` alone (a remark on Mathlib's definition, not proved in this module).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 26,
unnumbered (with the notion of p. 17 and the uses of p. 28).
Catalogue: nt-def-modular-form-of-half-integral-weight. -/
def IsHalfIntegralWeightFormChar (Γ : Subgroup (GL (Fin 2) ℝ)) (ψ : Γ →* ℂˣ) (k : ℤ)
    (f : ℍ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
    ∃ Γ' : Subgroup Γ, Γ'.FiniteIndex ∧ Γ' ≤ ψ.ker ∧
      ∃ F : ModularForm (Γ'.map Γ.subtype) (2 * k + 1), ⇑F = f ^ 2 ∧
        ∀ γ : Γ, (⇑F ∣[2 * k + 1] (γ : GL (Fin 2) ℝ)) = (ψ γ : ℂ) • ⇑F

/-- A vector-valued modular form of weight `k` on `Γ₁ = SL(2, ℤ)` for a representation
`ρ : SL(2, ℤ) → GL_n(ℂ)`: a holomorphic `F : ℍ → ℂⁿ` with `F(γz) = (cz + d)^k ρ(γ) F(z)` for every
`γ`, each component bounded as `Im z → ∞`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
pp. 28–29, unnumbered.
Catalogue: nt-con-vector-valued-modular-form. -/
structure VectorValuedModularForm (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ)
    (ρ : SL(2, ℤ) →* GL n ℂ) where
  /-- The underlying vector-valued function `ℍ → ℂⁿ`. -/
  toFun : ℍ → n → ℂ
  /-- Each component is holomorphic on `ℍ`. -/
  holo : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => toFun z i)
  /-- The transformation law `F(γz) = (cz + d)^k ρ(γ) F(z)`. -/
  transform : ∀ (γ : SL(2, ℤ)) (z : ℍ),
    toFun (γ • z) = denom γ z ^ k • ((ρ γ : Matrix n n ℂ) *ᵥ toFun z)
  /-- Each component is bounded at `i∞`. -/
  bdd : ∀ i, IsBoundedAtImInfty (fun z => toFun z i)

end ModularForm
