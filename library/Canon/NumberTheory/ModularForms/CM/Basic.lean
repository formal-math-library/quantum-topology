import Canon.NumberTheory.BinaryQuadraticForm.Basic
import Canon.NumberTheory.ModularForms.LevelOne.Discriminant
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open Complex
open scoped UpperHalfPlane MatrixGroups NumberField Real

noncomputable section

/-- `D` is a fundamental discriminant: `D ≡ 0, 1 (mod 4)` and `D ≠ D' r²` for every `D' ≡ 0, 1
(mod 4)` and `r > 1`. Stated for every sign of `D`: `0 = 0 · 2²` is not fundamental, `1` is.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §4.3,
unnumbered (p. 41, prose).
Catalogue: nt-def-fundamental-discriminant. -/
def Int.IsFundamentalDiscriminant (D : ℤ) : Prop :=
  (D % 4 = 0 ∨ D % 4 = 1) ∧ ∀ D' r : ℤ, 1 < r → (D' % 4 = 0 ∨ D' % 4 = 1) → D ≠ D' * r ^ 2

/-- The base CM point `z_D = √D / 2` (`D` even) or `(1 + √D) / 2` (`D` odd) of `ℍ`, for `D < 0`,
i.e. `z_D = (D mod 2 + i √|D|) / 2`; `z_{-4} = i`, `z_{-3} = (1 + i √3) / 2`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 71,
prose.
Catalogue: nt-def-base-cm-point-z-d-of-discriminant-d. -/
def UpperHalfPlane.baseCMPoint (D : ℤ) (hD : D < 0) : ℍ :=
  ⟨(((D % 2 : ℤ) / 2 : ℝ) : ℂ) + ((Real.sqrt (-(D : ℝ)) / 2 : ℝ) : ℂ) * Complex.I, by
    have h : (0 : ℝ) < -(D : ℝ) := by exact_mod_cast neg_pos.2 hD
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    exact div_pos (Real.sqrt_pos.2 h) two_pos⟩

/-- The quadratic order `O_D = ℤ[z_D] = {(t + u √D) / 2 : t ≡ D u (mod 2)}` of discriminant
`D < 0`, as a subring of `ℂ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (84), p. 72.
Catalogue: nt-def-order-of-discriminant-d-in-an-imaginary-quadratic-field. -/
def Complex.quadraticOrder (D : ℤ) (hD : D < 0) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ {((UpperHalfPlane.baseCMPoint D hD : ℍ) : ℂ)}

/-- The representation number `r_D(m) = #{(t, u) ∈ ℤ² : t² − D u² = 4m}`, the number of
`λ = (t + u √D) / 2 ∈ O_D` of norm `m` (`Nat.card`: `0` if the set is infinite, as for `D > 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 73,
prose, used in equation (85).
Catalogue: nt-not-representation-number-r-d-m-and-unit-count-w-d. -/
def Complex.quadraticOrder.reprCount (D : ℤ) (m : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // p.1 ^ 2 - D * p.2 ^ 2 = 4 * m}

/-- The number `w(D)` of units of `O_D`, `D < 0`: the elements of norm `1`, so `w(D) = r_D(1)`
(`6` for `D = −3`, `4` for `D = −4`, `2` otherwise).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 73,
prose, used in equation (85).
Catalogue: nt-not-representation-number-r-d-m-and-unit-count-w-d. -/
def Complex.quadraticOrder.unitCount (D : ℤ) : ℕ :=
  reprCount D 1

namespace BinaryQuadraticForm

/-- The Hurwitz class number `h*(D) = H(|D|)`: the number of `Γ₁`-classes of all (not only
primitive) positive definite forms of discriminant `D`, the class of `Q` counted with weight
`1 / #Stab_{PSL(2, ℤ)}(Q) = 2 / #Stab_{SL(2, ℤ)}(Q)` (`−1` fixes every form). `0` unless `D` is a
negative discriminant.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 73,
prose.
Catalogue: nt-def-hurwitz-class-number. -/
def hurwitzClassNumber (D : ℤ) : ℚ :=
  ∑ᶠ c : Quotient ((MulAction.orbitRel (SL(2, ℤ))ᵐᵒᵖ (BinaryQuadraticForm ℤ)).comap
      ((↑) : {Q : BinaryQuadraticForm ℤ // Q.discr = D ∧ QuadraticMap.PosDef Q} →
        BinaryQuadraticForm ℤ)),
    2 / (Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (c.out : BinaryQuadraticForm ℤ)) : ℚ)

/-- The auxiliary class number `h_o(D) = h(D) / (w(D) / 2)`, so `h*(D) = Σ_{r² ∣ D} h_o(D / r²)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 73,
prose.
Catalogue: nt-def-hurwitz-class-number. -/
def weightedClassNumber (D : ℤ) : ℚ :=
  classNumber D / ((Complex.quadraticOrder.unitCount D : ℚ) / 2)

end BinaryQuadraticForm

namespace UpperHalfPlane

/-- `z ∈ ℍ` is a CM point: it satisfies a quadratic equation `a z² + b z + c = 0` over `ℤ`
(`a ≠ 0`); equivalently `ℂ / (ℤ z + ℤ)` has complex multiplication.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 67,
prose, unnumbered.
Catalogue: nt-def-cm-point. -/
def IsCMPoint (z : ℍ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (z : ℂ) ^ 2 + b * z + c = 0

/-- The set `Z_D = {z_Q : Q ∈ Q_D}` of CM points of discriminant `D`, `z_Q` the root of
`Q(z, 1) = 0` in `ℍ` of a primitive positive definite form (empty unless `D < 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 71,
prose.
Catalogue: nt-def-cm-points. -/
def cmPoints (D : ℤ) : Set ℍ :=
  {z | ∃ Q ∈ BinaryQuadraticForm.primitivePosDefForms D, ∃ (hA : 0 < Q.coeffA)
    (hQ : Q.discr < 0), BinaryQuadraticForm.upperHalfPlanePoint Q hA hQ = z}

/-- The discriminant of a CM point `z`: the discriminant `b² − 4ac < 0` of least absolute value
among the integral quadratics `a X² + b X + c` vanishing at `z` (that of the primitive one).
Junk value `0` when `z` is not a CM point.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 71,
parenthetical remark.
Catalogue: nt-def-discriminant-of-a-cm-point. -/
def cmDiscriminant (z : ℍ) : ℤ :=
  -(sInf {n : ℕ | ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (z : ℂ) ^ 2 + b * z + c = 0 ∧
    b ^ 2 - 4 * a * c = -(n : ℤ)} : ℕ)

/-- The singular modulus `j(z)` at a CM point `z` (an algebraic number).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 67,
prose, unnumbered.
Catalogue: nt-def-singular-modulus. -/
def singularModulus (z : {z : ℍ // IsCMPoint z}) : ℂ :=
  ModularForm.jInvariant z

end UpperHalfPlane

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The theta series `Θ_A(z) = Σ_{x ∈ 𝔞} q^{N(x) / N(𝔞)}` of an ideal class `A` of an imaginary
quadratic field, `𝔞` a chosen integral ideal in `A`: the theta series of the binary form
`N(x) / N(𝔞)` on `𝔞` corresponding to `A` (independent of the choice of `𝔞`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §4.3,
unnumbered (p. 41, prose).
Catalogue: nt-con-theta-lift-weight-one-eisenstein-cusp-form-attached-to-an-id. -/
def idealClassThetaSeries [IsTotallyComplex K] [Algebra.IsQuadraticExtension ℚ K]
    (A : ClassGroup (𝓞 K)) (z : ℍ) : ℂ :=
  let 𝔞 : Ideal (𝓞 K) := (ClassGroup.mk0_surjective A).choose.1
  ∑' x : 𝔞, cexp (2 * π * I *
    (((Algebra.norm ℤ (x : 𝓞 K) : ℚ) / (Ideal.absNorm 𝔞 : ℚ) : ℚ) : ℂ) * z)

/-- The weight-one form `f_χ(z) = w⁻¹ Σ_A χ(A) Θ_A(z)` of a character `χ` of the class group of
an imaginary quadratic field `K`, `w` the number of roots of unity in `K`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §4.3,
unnumbered (p. 41, prose).
Catalogue: nt-con-theta-lift-weight-one-eisenstein-cusp-form-attached-to-an-id. -/
def classCharacterForm [IsTotallyComplex K] [Algebra.IsQuadraticExtension ℚ K]
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (z : ℍ) : ℂ :=
  (NumberField.Units.torsionOrder K : ℂ)⁻¹ * ∑ A, (χ A : ℂ) * idealClassThetaSeries A z

end NumberField

/-- The eta product `η(z) η(N z)`; for `N = 23` it is `q ∏ (1 − qⁿ)(1 − q^{23n})`, spanning
`S₁(Γ₀(23), ε_{−23})`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (48), p. 43.
Catalogue: nt-con-eta-product-z-nz. -/
def ModularForm.etaProduct (N : ℕ) (z : ℍ) : ℂ :=
  ModularForm.eta z * ModularForm.eta (N * z)
