import Canon.NumberTheory.Automorphic.ArithmeticFuchsian.Quaternion
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.NumberTheory.Automorphic.SchwartzBruhat
import Canon.NumberTheory.ClassFieldTheory.WeilGroup.Representation
import Canon.NumberTheory.PAdicHodge.Representation
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

open MeasureTheory ComplexConjugate IsNonarchimedeanLocalField
open scoped Quaternion

noncomputable section

namespace Matrix.GeneralLinearGroup

variable (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]

/-- See more: Jacquet–Langlands, Automorphic Forms on GL(2), §13, unnumbered, p. 217.
Catalogue: nt-not-the-module-g-a-a-g-of-a-m-2-f. -/
def moduleMatrix : GL (Fin 2) F →* NNReal :=
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  distribHaarChar (Matrix (Fin 2) (Fin 2) F)

variable {F} {V : Type*} [AddCommGroup V] [Module ℂ V]

section Zeta

variable {F' : Type*} [Field F'] [TopologicalSpace F'] [MeasurableSpace (GL (Fin 2) F')]
  (μ : Measure (GL (Fin 2) F')) (π : Representation ℂ (GL (Fin 2) F') V)
  (Φ : ComplementaryLemmas.schwartzBruhat (Matrix (Fin 2) (Fin 2) F')) (v : V) (w : Module.Dual ℂ V)

/-- The zeta integral `Z(π, Φ, v, ṽ) = ∫_{G_F} Φ(g) ⟨π(g)v, ṽ⟩ d×g`, where `Φ ∈ S(M(2, F))` is a
Schwartz–Bruhat function: locally constant with compact support for `F` non-archimedean, a Schwartz
function for `F = ℝ` and `F = ℂ`.  The source's `ṽ` lie in the space of the contragredient; for
another linear form the integral may diverge, and is then `0` by convention.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §13, unnumbered, preceding Theorem 13.1.
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
def zetaIntegral : ℂ :=
  ∫ g, (Φ : Matrix (Fin 2) (Fin 2) F' → ℂ) (g : Matrix (Fin 2) (Fin 2) F') * w (π g v) ∂μ

/-- `Z(π̃, Φ, v, ṽ) = ∫_{G_F} Φ(g) ⟨v, π̃(g)ṽ⟩ d×g`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §13, unnumbered, preceding Theorem 13.1.
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
def zetaIntegralContragredient : ℂ :=
  zetaIntegral μ π.dual Φ w (Module.Dual.eval ℂ V v)

/-- `Z(ω ⊗ π, Φ, v, ṽ) = ∫_{G_F} Φ(g) ω(det g) ⟨π(g)v, ṽ⟩ d×g` for a quasi-character `ω` of `F×`;
`ω ⊗ π` is `GLTwo.twist ω π`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §13, unnumbered, preceding Theorem 13.1.
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
def zetaIntegralTwist (ω : F'ˣ →* ℂˣ) : ℂ :=
  zetaIntegral μ (GLTwo.twist ω π) Φ v w

end Zeta

/-- Let `F` be non-archimedean.  `T` is the operator `T(s, Φ) = ∫_{G_F} Φ(g) |det g|^{s+1/2} π(g) d×g`
on the space `V` of `π`: `⟨T v, ṽ⟩ = ∫_{G_F} Φ(g) |det g|_F^{s+1/2} ⟨π(g)v, ṽ⟩ d×g` (`d×g = μ`) for
all `v ∈ V` and all `ṽ` in the space `Ṽ` of the contragredient, that is, for all smooth linear forms
`ṽ`.  On the other linear forms nothing is asked: for some of them the integral diverges.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §13, unnumbered, p. 225.
Catalogue: nt-con-the-operator-valued-zeta-integral-t-s. -/
def IsOperatorZetaIntegral {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace (GL (Fin 2) F)] (μ : Measure (GL (Fin 2) F))
    (π : Representation ℂ (GL (Fin 2) F) V) (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (s : ℂ)
    (T : Module.End ℂ V) : Prop :=
  ∀ (v : V), ∀ w ∈ π.dual.smoothVectors, w (T v) =
    ∫ g, Φ g * ((distribHaarChar F (det g) : ℝ) : ℂ) ^ (s + 1 / 2) * w (π g v) ∂μ

variable {K : Type*} [Field K] (μ₁ μ₂ : Kˣ →* ℂˣ) (s : ℂ)

/-- `L(s, τ) = L(s, μ₁) L(s, μ₂)`, `τ = ρ(μ₁, μ₂)` (possibly reducible), `L` the GL(1) factor.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
def principalSeriesLFactor (L : (Kˣ →* ℂˣ) → ℂ → ℂ) : ℂ :=
  L μ₁ s * L μ₂ s

/-- `L(s, τ̃) = L(s, μ₁⁻¹) L(s, μ₂⁻¹)`, `τ̃ = ρ(μ₁⁻¹, μ₂⁻¹)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
def principalSeriesLFactorContragredient (L : (Kˣ →* ℂˣ) → ℂ → ℂ) : ℂ :=
  principalSeriesLFactor μ₁⁻¹ μ₂⁻¹ s L

/-- `ε(s, τ, ψ) = ε(s, μ₁, ψ) ε(s, μ₂, ψ)`, `ε` the GL(1) factor.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
def principalSeriesEpsilonFactor (ε : (Kˣ →* ℂˣ) → AddChar K ℂ → ℂ → ℂ) (ψ : AddChar K ℂ) : ℂ :=
  ε μ₁ ψ s * ε μ₂ ψ s

end Matrix.GeneralLinearGroup

/-- Gaussian × polynomial functions `e ↦ exp(-c Σ zᵢ z̄ᵢ) P(z, z̄)` in coordinates `zᵢ : E → ℂ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 233-234, prose.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
def gaussianPolynomialSpace {E ι : Type*} [Fintype ι] (c : ℝ) (z : ι → E → ℂ) :
    Submodule ℂ (E → ℂ) :=
  LinearMap.range <| LinearMap.pi fun e =>
    (LinearMap.mulLeft ℂ (Complex.exp (-(c : ℂ) * ∑ i, z i e * conj (z i e)))).comp
      (MvPolynomial.aeval (R := ℂ) (Sum.elim (fun i => z i e) fun i => conj (z i e))).toLinearMap

/-- `S₁(M(m × n, ℝ))`: `exp(-π Σ x_{ij}²) P(x)`. `S₁(A)`: `m = n = Fin 2`; `S₁(ℝ²)`: `m = Fin 1`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 233-234, prose.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
def Matrix.schwartzOneReal (m n : Type*) [Fintype m] [Fintype n] : Submodule ℂ (Matrix m n ℝ → ℂ) :=
  gaussianPolynomialSpace Real.pi fun (ij : m × n) (x : Matrix m n ℝ) => (x ij.1 ij.2 : ℂ)

/-- `S₁(M(m × n, ℂ))`: `exp(-2π Σ x_{ij} x̄_{ij}) P(x, x̄)`, the Gaussian being the one that the
Fourier transform for `ψ(z) = exp(2πi(z + z̄))` fixes. `S₁(A)`, `S₁(ℂ²)` as over `ℝ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 233-234, prose.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
def Matrix.schwartzOneComplex (m n : Type*) [Fintype m] [Fintype n] :
    Submodule ℂ (Matrix m n ℂ → ℂ) :=
  gaussianPolynomialSpace (2 * Real.pi) fun (ij : m × n) (x : Matrix m n ℂ) => x ij.1 ij.2

namespace Representation

variable {F G' X X' : Type*} [Field F] [TopologicalSpace F] [Group G']
  [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']

/-- `π` on `GL(2, F)` and `π'` on `G'` have the same twisted factors: for all quasi-characters `ω`
of `F×`, `L(s, ω⊗π) = L(s, ω⊗π')`, `L(s, ω⁻¹⊗π̃) = L(s, ω⁻¹⊗π̃')`, `ε(s, ω⊗π, ψ) = ε(s, ω⊗π', ψ)`;
`ω ⊗ π = GLTwo.twist ω π`, `ω ⊗ π' = π'.twist (ω ∘ ν)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p.247, prose.
Catalogue: nt-con-jacquet-langlands-correspondence. -/
def FactorsMatch (ν : G' →* Fˣ) (L Lc ε : Representation ℂ (GL (Fin 2) F) X → ℂ → ℂ)
    (L' Lc' ε' : Representation ℂ G' X' → ℂ → ℂ) (π : Representation ℂ (GL (Fin 2) F) X)
    (π' : Representation ℂ G' X') : Prop :=
  ∀ ω : Fˣ →* ℂˣ, Continuous (fun a => (ω a : ℂ)) →
    L (GLTwo.twist ω π) = L' (π'.twist (ω.comp ν)) ∧
    Lc (GLTwo.twist ω π) = Lc' (π'.twist (ω.comp ν)) ∧
    ε (GLTwo.twist ω π) = ε' (π'.twist (ω.comp ν))

end Representation

namespace QuaternionAlgebra

variable {F P : Type*} [Field F] (a b : F) (K : P → Type*) [∀ v, Field (K v)]
  [∀ v, Algebra F (K v)] [∀ v, TopologicalSpace (K v)] {X X' : P → Type*}
  [∀ v, AddCommGroup (X v)] [∀ v, Module ℂ (X v)] [∀ v, AddCommGroup (X' v)] [∀ v, Module ℂ (X' v)]

/-- `π = ⊗π_v` is the representation associated to `π' = ⊗π'_v` of `G'_A`, `M' = ℍ[F, a, b]`,
`G'_v = ℍ[F_v, a, b]ˣ = (F_v ⊗ M')ˣ`: at every place `π_v` and `π'_v` have the same twisted L- and
ε-factors, `ω` acting on `π'_v` through the reduced norm `ν_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p.247, prose.
Catalogue: nt-con-jacquet-langlands-correspondence. -/
def IsJacquetLanglandsTransfer
    (L Lc ε : ∀ v, Representation ℂ (GL (Fin 2) (K v)) (X v) → ℂ → ℂ)
    (L' Lc' ε' : ∀ v,
      Representation ℂ (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ (X' v) → ℂ → ℂ)
    (π' : ∀ v, Representation ℂ (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ (X' v))
    (π : ∀ v, Representation ℂ (GL (Fin 2) (K v)) (X v)) : Prop :=
  ∀ v, Representation.FactorsMatch (Units.map reducedNorm) (L v) (Lc v) (ε v) (L' v) (Lc' v)
    (ε' v) (π v) (π' v)

end QuaternionAlgebra

namespace WeilRepresentation

variable {F W G V X : Type*} [Field F] [TopologicalSpace F] [Group W] [TopologicalSpace W]
  [IsTopologicalGroup W] [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup X] [Module ℂ X]

/-- `π = π(σ)`, `F` a non-archimedean local field: `σ` is two-dimensional, `π` irreducible
admissible, `π(diag(α, α)) = det σ(α)`, and for all generalized characters `ω` of `C_F = F×`
(`r : C_F ≃ W_{F/F}`) the factors `L(s, ω⊗·)`, `L(s, ω⁻¹⊗·̃)`, `ε(s, ω⊗·, ψ_F)` of `π` and `σ`
agree.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §12, unnumbered (p. 205, prose preceding
Proposition 12.1).
Catalogue: nt-con-local-jacquet-langlands-correspondence-for-two-dimensional-w. -/
structure IsLocalCorrespondent [ValuativeRel F] [IsNonarchimedeanLocalField F] (φ : W →* G)
    (U : Subgroup G) [U.Normal] (r : Fˣ ≃ₜ* φ.RelativeWeilGroup ⊤)
    (LW LcW εW : WeilRepresentation (φ.RelativeWeilGroup U) V → ℂ → ℂ)
    (L Lc ε : Representation ℂ (GL (Fin 2) F) X → ℂ → ℂ)
    (σ : WeilRepresentation (φ.RelativeWeilGroup U) V) (π : Representation ℂ (GL (Fin 2) F) X) :
    Prop where
  finrank_eq : Module.finrank ℂ V = 2
  isIrreducible : π.IsIrreducible
  isAdmissible : π.IsAdmissible
  central (α : Fˣ) : π (Matrix.GeneralLinearGroup.scalar (Fin 2) α) = (detCharacter φ r σ α : ℂ) • 1
  factors (ω : Fˣ →* ℂˣ) (hω : Continuous fun a => (ω a : ℂ)) :
    let πω := GLTwo.twist ω π
    let σω := (ofClassCharacter φ U r ω hω).twist σ
    L πω = LW σω ∧ Lc πω = LcW σω ∧ ε πω = εW σω

end WeilRepresentation

end
