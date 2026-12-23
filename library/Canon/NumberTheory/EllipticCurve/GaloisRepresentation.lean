import Canon.NumberTheory.GaloisRepresentation.Conductor
import Canon.NumberTheory.GaloisRepresentation.Frobenius
import Canon.NumberTheory.EllipticCurve.LFunction
import Canon.NumberTheory.EllipticCurve.BirchSwinnertonDyer
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Sign

open Polynomial Complex MeasureTheory
open scoped TensorProduct

noncomputable section

namespace WeierstrassCurve

/-- The curve `E_{A,B} : Y²Z = X(X - AZ)(X + BZ)`, i.e. `y² = x³ + (B - A)x² - ABx`
(`a₂ = B - A`, `a₄ = -AB`). Its discriminant is `Δ = 16(ABC)²`, where `C = A + B`. It is the
curve `y² = (x - 0¹)(x - A¹)(x - (-B)¹)` of `WeierstrassCurve.freyCurve`.

Here it is defined for all `A, B` in a commutative ring. In the source, `A, B` are non-zero
coprime integers with `C ≠ 0`, and the curve is read over `ℚ`.
See more: darmon-diamond-taylor-flt, §2.2, unnumbered.
Catalogue: nt-con-the-curve-e-a-b. -/
def freyCurveAB {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  freyCurve 0 A (-B) 1

section TangentSlopes

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- The tangent-slope polynomial `c₄ T² + a₁c₄ T - (54b₆ - 3b₂b₄ + a₂c₄)` of `W`: `c₄` times the
polynomial of the slopes of the two tangent lines at the singular point `x₀ = (18b₆ - b₂b₄)/c₄` of
a nodal cubic (Mathlib's polynomial in `HasSplitMultiplicativeReduction`, here over `K` itself).
Its discriminant is `-c₄c₆`.
See more: darmon-diamond-taylor-flt, Proposition 2.12, statement.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
def tangentSlopePolynomial : K[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

open Classical in
/-- The tangent-slope character `Gal(L/K) → {±1}`, `L ⊇ K` algebraically closed: `σ` goes to the
sign of the permutation it induces on the roots in `L` of `W.tangentSlopePolynomial` (Mathlib's
`Polynomial.Gal.galActionHom` after restriction). It is `1` when the slopes lie in `K`, and the
quadratic character of `K(√(-c₄c₆))` in general.
See more: darmon-diamond-taylor-flt, Proposition 2.12, statement.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
def tangentSlopeCharacter (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] :
    Gal(L/K) →* ℤˣ :=
  haveI : Fact ((W.tangentSlopePolynomial.map (algebraMap K L)).Splits) :=
    ⟨IsAlgClosed.splits _⟩
  Equiv.Perm.sign.comp
    ((Gal.galActionHom W.tangentSlopePolynomial L).comp (Gal.restrict W.tangentSlopePolynomial L))

end TangentSlopes

/-- The character `δ : G_{ℚ_p} → {±1}` of `E/ℚ` at `p`: the tangent-slope character of the minimal
model of `E` over `ℚ_p`, `G_{ℚ_p} = Gal(ℚ̄_p/ℚ_p)`. At multiplicative reduction it is trivial for
split reduction and the non-trivial unramified quadratic character for non-split reduction (Hensel:
the slopes are simple roots mod `p`); elsewhere it is still defined, since the reduction hypothesis
is the source's: trivial when `c₄ = 0`; otherwise the quadratic character of `ℚ_p(√(-c₄c₆))`,
which can be non-trivial at good or additive reduction (`y² = x³ + 5x + 5` at `p = 5`).
See more: darmon-diamond-taylor-flt, Proposition 2.12, statement.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
def multiplicativeReductionCharacter (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    Gal(PadicAlgCl p/ℚ_[p]) →* ℤˣ :=
  ((E.baseChange ℚ_[p]).minimal ℤ_[p]).tangentSlopeCharacter (PadicAlgCl p)

section Adic

variable {F : Type*} [Field F]

open Classical in
/-- The rational Tate module `V_ℓE = ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓE` of `E/F`, `T_ℓE = lim_n E(F̄)[ℓⁿ]`
(`AddCommGroup.tateModule`, with its `ℤ_ℓ`-module structure); `2`-dimensional over `ℚ_ℓ` for `E`
elliptic and `ℓ ≠ char F`.
See more: darmon-diamond-taylor-flt, §3.2, unnumbered, p. 92 (just before Proposition 3.20).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 69.
See more: Poonen, Lectures on rational points on curves (2006), §4.1.6, item (3); Genestier and Ngô,
Lectures on Shimura varieties, Definition 3.1.1; Ribet and Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), 1.1.1.
Catalogue: nt-con-adic-tate-module-representation-of-an-elliptic-curve. -/
abbrev rationalTateModule (E : WeierstrassCurve F) (ℓ : ℕ) [Fact ℓ.Prime] : Type _ :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]]
    AddCommGroup.tateModule (E.toAffine.baseChange (AlgebraicClosure F)).Point (ℓ : ℤ)

open Classical in
/-- The `ℓ`-adic representation `ρ_{E,ℓ} : G_F → Aut_{ℚ_ℓ}(V_ℓE)`, the `ℚ_ℓ`-linear extension
`σ ↦ 1 ⊗ ρ_{T_ℓ}(σ)` of the action of `G_F = Gal(F̄/F)` on `T_ℓE` through coordinates. For
`F = ℚ` it is the usual `ρ_{E,ℓ} : G_ℚ → GL_2(ℚ_ℓ)` up to the choice of a basis.
See more: darmon-diamond-taylor-flt, §3.2, unnumbered, p. 92 (just before Proposition 3.20).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 69.
See more: Poonen, Lectures on rational points on curves, §4.1.6, item (3); Stein, Algebraic Number
Theory, a Computational Approach (2012).
Catalogue: nt-con-adic-tate-module-representation-of-an-elliptic-curve. -/
def adicRepresentation (E : WeierstrassCurve F) (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℚ_[ℓ] Gal(AlgebraicClosure F/F) (E.rationalTateModule ℓ) where
  toFun σ := (E.tateModuleRep ℓ σ).baseChange ℚ_[ℓ]
  map_one' := by rw [map_one]; exact LinearMap.baseChange_one _ _
  map_mul' σ τ := by rw [map_mul]; exact LinearMap.baseChange_mul _ _

end Adic

/-- The period `∫_{E(ℂ)} ω ∧ ω̄` of a model `W` over `ℂ`, `ω = dx/(2y + a₁x + a₃)`: as
`(2y + a₁x + a₃)² = g(x) = 4x³ + b₂x² + 2b₄x + b₆` and `x : E(ℂ) → ℙ¹` has degree `2`, it is
`-4i ∫_ℂ |g(x)|⁻¹ dA(x)` (`dx ∧ dx̄ = -2i dA`; complex orientation). Junk `0` for `Δ = 0`.
See more: darmon-diamond-taylor-flt, p. 105, prose, unnumbered.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
def complexPeriodOfModel (W : WeierstrassCurve ℂ) : ℂ :=
  if W.Δ = 0 then 0 else
    -4 * I * ((∫ z : ℂ, ‖4 * z ^ 3 + W.b₂ * z ^ 2 + 2 * W.b₄ * z + W.b₆‖⁻¹ : ℝ) : ℂ)

open Classical in
/-- The period `Ω_E = ∫_{E(ℂ)} ω ∧ ω̄` of `E/ℚ`, `ω` the Néron differential: the invariant
differential of a global minimal model (two differ by `u = ±1`, leaving `ω ∧ ω̄` unchanged). Junk
`0` if there is no global minimal model (there always is over `ℚ`). Not the real period `Ω`.
See more: darmon-diamond-taylor-flt, p. 105, prose, unnumbered.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
def complexPeriod (W : WeierstrassCurve ℚ) : ℂ :=
  if h : Nonempty W.GlobalMinimalModel then
    (h.some.model.baseChange ℂ).complexPeriodOfModel
  else 0

end WeierstrassCurve
