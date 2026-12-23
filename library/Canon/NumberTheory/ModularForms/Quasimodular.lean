import Canon.NumberTheory.ModularForms.LevelOne.Discriminant
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp

open UpperHalfPlane hiding I
open Complex Filter Asymptotics
open scoped Real Manifold MatrixGroups DirectSum Derivative Topology

noncomputable section

/-- The Serre-type derivative `ϑ_φ f = D f - k φ f` of weight `k` relative to a function `φ`
(a Serre function of `Γ`, `Derivative.IsSerreFunction`); for `φ = E₂/12` it is `serreDerivative`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, pp. 55-56, unnumbered.
Catalogue: nt-con-serre-type-derivative-for-a-general-discrete-group-relative. -/
def Derivative.serreDerivativeWith (φ : ℍ → ℂ) (k : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  D f z - k * φ z * f z

/-- `φ` is a Serre function for `Γ`: meromorphic on `ℍ` with `φ* = φ - 1/(4πy)` of weight 2, i.e.
`φ(γz) = (cz + d)² φ(z) + c(cz + d)/(2πi)` for `γ ∈ Γ` at every `z` off the poles of `φ`
(`φ = E₂/12` for `Γ = SL(2, ℤ)`; a holomorphic `φ` exists only for non-cocompact `Γ`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, pp. 55-56, unnumbered.
Catalogue: nt-con-serre-type-derivative-for-a-general-discrete-group-relative. -/
structure Derivative.IsSerreFunction (Γ : Subgroup SL(2, ℝ)) (φ : ℍ → ℂ) : Prop where
  /-- `φ` is meromorphic on `ℍ`. -/
  mero : MeromorphicOn (φ ∘ ofComplex) {z : ℂ | 0 < z.im}
  /-- The weight-2 transformation law with the correction term `c(cz + d)/(2πi)`, asked at the
  points `z` where `φ` is analytic. -/
  smul_eq : ∀ γ ∈ Γ, ∀ z : ℍ, AnalyticAt ℂ (φ ∘ ofComplex) z →
    φ (γ • z) = denom γ z ^ 2 * φ z + γ 1 0 * denom γ z / (2 * π * I)

/-- The weight-4 form `ω = D φ - φ²` attached to a Serre function `φ` (for `φ = E₂/12` it is
`-E₄/144` by Ramanujan's equation `D E₂ = (E₂² - E₄)/12`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, pp. 55-56, unnumbered.
Catalogue: nt-con-serre-type-derivative-for-a-general-discrete-group-relative. -/
def Derivative.serreOmega (φ : ℍ → ℂ) (z : ℍ) : ℂ :=
  D φ z - φ z ^ 2

/-- The Maass–Shimura operator `∂_k f = f' - k/(4πy) f`, `f' = (2πi)⁻¹ ∂f/∂z` the Wirtinger
derivative `∂/∂z = ½(∂/∂x - i ∂/∂y)` (so `f` need not be holomorphic; `f' = D f` if it is).
See more: Zagier, *Elliptic modular forms and their applications*, §5.1, eq. (55), p. 51.
Catalogue: nt-con-maass-shimura-differential-operator. -/
def Derivative.maassShimura (k : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (2 * π * I)⁻¹ * ((fderiv ℝ (f ∘ ofComplex) z 1 - I * fderiv ℝ (f ∘ ofComplex) z I) / 2) -
    k / (4 * π * z.im) * f z

/-- The iterate `∂ⁿ f = ∂_{k+2n-2} ⋯ ∂_{k+2} ∂_k f` of the Maass–Shimura operator on weight `k`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.1, eq. (55), p. 51.
Catalogue: nt-con-maass-shimura-differential-operator. -/
def Derivative.maassShimuraIter (k : ℂ) : ℕ → (ℍ → ℂ) → ℍ → ℂ
  | 0, f => f
  | n + 1, f => maassShimura (k + 2 * n) (maassShimuraIter k n f)

/-- `Hol₀(ℍ)`: holomorphic functions of subexponential growth, `f(x + iy) = O(e^{Cy})` as `y → ∞` and
`f(x + iy) = O(e^{C/y})` as `y → 0` for every `C > 0` (§1.1's growth condition). The bounds hold for
all `x` of a bounded interval at once. They are not asked to hold for all real `x` at once: a modular
form on a group that has no cusp at `∞` need not be bounded on horizontal lines.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-almost-holomorphic-modular-form. -/
def ComplementaryLemmas.holomorphicSubexpGrowth : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ ∀ C : ℝ, 0 < C → ∀ R : ℝ,
    (f =O[atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}] fun z : ℍ ↦ Real.exp (C * z.im)) ∧
      f =O[comap UpperHalfPlane.im (𝓝[>] 0) ⊓ 𝓟 {z | |z.re| ≤ R}]
        fun z : ℍ ↦ Real.exp (C / z.im)}
  zero_mem' := ⟨mdifferentiable_const, fun _ _ _ ↦ ⟨isBigO_zero _ _, isBigO_zero _ _⟩⟩
  add_mem' := fun ⟨hf, hf'⟩ ⟨hg, hg'⟩ ↦ ⟨hf.add hg, fun C hC R ↦
    ⟨(hf' C hC R).1.add (hg' C hC R).1, (hf' C hC R).2.add (hg' C hC R).2⟩⟩
  smul_mem' c _ := fun ⟨hf, hf'⟩ ↦ ⟨hf.const_smul c, fun C hC R ↦
    ⟨(hf' C hC R).1.const_smul_left c, (hf' C hC R).2.const_smul_left c⟩⟩

/-- Holomorphic functions whose growth is subexponential uniformly in `x ∈ ℝ`: for every `C > 0`,
`f(x + iy) = O(e^{Cy})` as `y → ∞` and `f(x + iy) = O(e^{C/y})` as `y → 0`. This is narrower than the
source's `Hol₀(ℍ)`, which is `ComplementaryLemmas.holomorphicSubexpGrowth`; on functions with a real period
the two agree.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-almost-holomorphic-modular-form. -/
def UpperHalfPlane.holomorphicModerateGrowth : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ ∀ C : ℝ, 0 < C →
    (f =O[atImInfty] fun z : ℍ ↦ Real.exp (C * z.im)) ∧
      f =O[comap UpperHalfPlane.im (𝓝[>] 0)] fun z : ℍ ↦ Real.exp (C / z.im)}
  zero_mem' := ⟨mdifferentiable_const, fun _ _ ↦ ⟨isBigO_zero _ _, isBigO_zero _ _⟩⟩
  add_mem' := fun ⟨hf, hf'⟩ ⟨hg, hg'⟩ ↦ ⟨hf.add hg, fun C hC ↦
    ⟨(hf' C hC).1.add (hg' C hC).1, (hf' C hC).2.add (hg' C hC).2⟩⟩
  smul_mem' c _ := fun ⟨hf, hf'⟩ ↦ ⟨hf.const_smul c, fun C hC ↦
    ⟨(hf' C hC).1.const_smul_left c, (hf' C hC).2.const_smul_left c⟩⟩

namespace ModularForm

open ComplementaryLemmas

variable (Γ : Subgroup SL(2, ℝ)) (k : ℤ) (p : ℕ)

/-- Functions `F : ℍ → ℂ` with `F|_k γ = F`, i.e. `F(γz) = (cz + d)^k F(z)`, for all `γ ∈ Γ`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-almost-holomorphic-modular-form. -/
def weightInvariant : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | ∀ γ ∈ Γ, ∀ z : ℍ, F (γ • z) = denom γ z ^ k * F z}
  zero_mem' _ _ _ := by simp only [Pi.zero_apply, mul_zero]
  add_mem' hF hG γ hγ z := by simp only [Pi.add_apply, hF γ hγ z, hG γ hγ z, mul_add]
  smul_mem' c F hF γ hγ z := by simp only [Pi.smul_apply, smul_eq_mul, hF γ hγ z, mul_left_comm]

/-- The expansion `(f₀, …, f_p) ↦ Σ_{r ≤ p} f_r (-4πy)^{-r}`, `f_r ∈ Hol₀(ℍ)`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-almost-holomorphic-modular-form. -/
def almostHolomorphicSum : (Fin (p + 1) → holomorphicSubexpGrowth) →ₗ[ℂ] ℍ → ℂ :=
  ∑ r : Fin (p + 1), LinearMap.mulLeft ℂ (fun z : ℍ ↦ (-4 * π * z.im : ℂ)⁻¹ ^ (r : ℕ)) ∘ₗ
    holomorphicSubexpGrowth.subtype ∘ₗ LinearMap.proj r

/-- `M#_k^{(≤p)}(Γ)`: almost holomorphic modular forms `F = Σ_{r ≤ p} f_r (-4πy)^{-r}`,
`f_r ∈ Hol₀(ℍ)`, of weight `k` and depth `≤ p` on `Γ` (`F|_k γ = F`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-almost-holomorphic-modular-form. -/
def almostHolomorphicModularForms : Submodule ℂ (ℍ → ℂ) :=
  LinearMap.range (almostHolomorphicSum p) ⊓ weightInvariant Γ k

/-- `M#_k(Γ) = ⋃_p M#_k^{(≤p)}(Γ)`, almost holomorphic modular forms of weight `k`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-almost-holomorphic-modular-form. -/
def almostHolomorphicModularFormsOfWeight : Submodule ℂ (ℍ → ℂ) :=
  ⨆ p, almostHolomorphicModularForms Γ k p

/-- `M_k^{(≤p)}(Γ)`: quasimodular forms of weight `k` and depth `≤ p`, the constant terms `f₀` of
the almost holomorphic modular forms `Σ_{r ≤ p} f_r (-4πy)^{-r}` in `M#_k^{(≤p)}(Γ)`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-quasimodular-form. -/
def quasimodularForms : Submodule ℂ (ℍ → ℂ) :=
  ((weightInvariant Γ k).comap (almostHolomorphicSum p)).map
    (holomorphicSubexpGrowth.subtype ∘ₗ LinearMap.proj 0)

/-- `M_k(Γ) = ⋃_p M_k^{(≤p)}(Γ)`, quasimodular forms of weight `k` and any depth.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-quasimodular-form. -/
def quasimodularFormsOfWeight : Submodule ℂ (ℍ → ℂ) :=
  ⨆ p, quasimodularForms Γ k p

/-- See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 58, unnumbered.
Catalogue: nt-def-quasimodular-form. -/
abbrev QuasimodularForms : Type := ⨁ k : ℤ, quasimodularFormsOfWeight Γ k

open scoped Classical in
/-- The coefficient `f_r` of a chosen `F = Σ_{r ≤ p} f_r (-4πy)^{-r} ∈ M#_k^{(≤p)}(Γ)` with
`f₀ = f`, `0` for `r > p` or `f ∉ M_k^{(≤p)}(Γ)`. It is the source's (choice-independent)
coefficient only when `F` is determined by `f₀`, e.g. for `Γ` of finite covolume; otherwise it
depends on the choice (`F` is not unique over `f₀ = 0` for `Γ = ⊥`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, pp. 59-60, unnumbered.
Catalogue: nt-con-the-lowering-operator-and-the-weight-operator-e-on-quasimodu. -/
def quasimodularCoeff (r : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  if h : ∃ v ∈ (weightInvariant Γ k).comap (almostHolomorphicSum p), (v 0 : ℍ → ℂ) = f then
    if hr : r < p + 1 then h.choose ⟨r, hr⟩ else 0
  else 0

/-- The lowering operator `δ f = f₁` on `M_k^{(≤p)}(Γ)`, so `f_r = δʳ f / r!`: the source's `δ` when
`F` is determined by `f₀` (e.g. `Γ` of finite covolume), choice-dependent otherwise (`Γ = ⊥`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, pp. 59-60, unnumbered.
Catalogue: nt-con-the-lowering-operator-and-the-weight-operator-e-on-quasimodu. -/
def lowering (f : ℍ → ℂ) : ℍ → ℂ :=
  quasimodularCoeff Γ k p 1 f

/-- The weight operator `E` on `M_*(Γ)`: multiplication by `k` on `M_k(Γ)`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, pp. 59-60, unnumbered.
Catalogue: nt-con-the-lowering-operator-and-the-weight-operator-e-on-quasimodu. -/
def weightOperator : QuasimodularForms Γ →ₗ[ℂ] QuasimodularForms Γ :=
  DirectSum.lmap fun k ↦ (k : ℂ) • LinearMap.id

/-- `M̃_*(Γ₁) = M_*(Γ₁)[E₂]`: the `ℂ`-algebra of functions on `ℍ` generated by the level-one
modular forms of all weights and `E₂` (it is `ℂ[E₂, E₄, E₆]`).
See more: Zagier, *Elliptic modular forms and their applications*, §5.1, p. 48, unnumbered.
Catalogue: nt-def-ring-of-quasimodular-forms. -/
def levelOneQuasimodularForms : Subalgebra ℂ (ℍ → ℂ) :=
  Algebra.adjoin ℂ (insert EisensteinSeries.E2 {f | ∃ (k : ℤ) (F : ModularForm 𝒮ℒ k), ⇑F = f})

/-- `Θ = ∏_{n>0} (1 - qⁿ) ∏_{n>0 odd} (1 - e^{n²X/8} q^{n/2} ζ)(1 - e^{-n²X/8} q^{n/2} ζ⁻¹)` in
`ℚ[[X]][ζ, ζ⁻¹][[t]]`, `t = q^{1/2}`; its `tᵐ` coefficient is that of the product over `n ≤ m`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 60, prose.
Catalogue: nt-con-the-theta-type-generating-function-x-z-for-ramified-torus-co. -/
def torusCoveringTheta : PowerSeries (LaurentPolynomial (PowerSeries ℚ)) :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff m <| ∏ n ∈ Finset.Icc 1 m,
    (1 - PowerSeries.X ^ (2 * n)) * if n % 2 = 1 then
      (1 - PowerSeries.C (LaurentPolynomial.C (PowerSeries.rescale ((n : ℚ) ^ 2 / 8)
        (PowerSeries.exp ℚ)) * LaurentPolynomial.T 1) * PowerSeries.X ^ n) *
      (1 - PowerSeries.C (LaurentPolynomial.C (PowerSeries.rescale (-(n : ℚ) ^ 2 / 8)
        (PowerSeries.exp ℚ)) * LaurentPolynomial.T (-1)) * PowerSeries.X ^ n) else 1

/-- `Θ₀(X, z)`, the `ζ⁰` coefficient of `Θ`, as a series in `X` over `ℚ[[t]]`, `t = q^{1/2}`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 60, prose.
Catalogue: nt-def-coefficients-a-r-z-and-f-r-z-extracted-from-x-z. -/
def torusCoveringThetaZero : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun j ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff j ((PowerSeries.coeff m torusCoveringTheta).coeff 0)

/-- The `q^{1/2}`-expansion of `A_r`, `Θ₀ = Σ_r A_r X^{2r}`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 60, prose.
Catalogue: nt-def-coefficients-a-r-z-and-f-r-z-extracted-from-x-z. -/
def torusCoveringA (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.coeff (2 * r) torusCoveringThetaZero

/-- The `q^{1/2}`-expansion of `F_r`, `log Θ₀ = Σ_{r ≥ 1} F_r X^{2r}`: `1/(2r)` times the
`X^{2r-1}` coefficient of `Θ₀'/Θ₀` (`' = d/dX`), and `F₀ = 0`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 60, prose.
Catalogue: nt-def-coefficients-a-r-z-and-f-r-z-extracted-from-x-z. -/
def torusCoveringF (r : ℕ) : PowerSeries ℚ :=
  ((2 * r : ℚ)⁻¹ : ℚ) • PowerSeries.coeff (2 * r - 1)
    (PowerSeries.derivative _ torusCoveringThetaZero * Ring.inverse torusCoveringThetaZero)

/-- `z ↦ Σ_m a_m e^{πimz}` for `Σ_m a_m tᵐ`; `A_r(z)`, `F_r(z)` of `torusCoveringA/F r`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.3, p. 60, prose.
Catalogue: nt-def-coefficients-a-r-z-and-f-r-z-extracted-from-x-z. -/
def halfQExpansionEval (a : PowerSeries ℚ) (z : ℍ) : ℂ :=
  ∑' m : ℕ, ((PowerSeries.coeff m a : ℚ) : ℂ) * cexp (π * I * m * z)

end ModularForm
