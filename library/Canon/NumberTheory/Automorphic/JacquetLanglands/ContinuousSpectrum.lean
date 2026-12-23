import Canon.NumberTheory.Automorphic.JacquetLanglands.TraceFormula
import Canon.NumberTheory.Automorphic.EisensteinSeries.GLTwo
import Mathlib.Analysis.Fourier.FourierTransform

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ComplexConjugate

noncomputable section

namespace AutomorphicForm

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

/-- `ε` is a reduction element for `γ ∈ G_F`: `ε ∉ P_F` and `ε γ ε⁻¹ ∈ P_F` (`P_F = B_F`). The
source's `ε(γ)` is any such `ε`; for `γ = δ⁻¹ γ₀ δ` with `γ₀ ∈ A_F`, `δ ∈ P_F` it is `δ⁻¹ w δ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 279-280, prose.
Catalogue: nt-con-siegel-domain-truncation-and-the-reduction-element. -/
def IsReductionElement (γ ε : GL (Fin 2) F) : Prop :=
  ε ∉ borelGLTwo F ∧ ε * γ * ε⁻¹ ∈ borelGLTwo F

variable [MeasurableSpace A]

/-- `Ψ(y, g) = ∫_A Φ(g⁻¹ n(x) g) ψ(xy) dx`, `ψ` an additive character of `F\A`, `n(x) = (1 x; 0 1)`:
Mathlib's Fourier integral of `x ↦ Φ(g⁻¹ n(x) g)` at `-y` (Mathlib's kernel is `ψ(-xy)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 283, prose.
Catalogue: nt-con-the-partial-fourier-transform-y-g-of-along-the-unipotent-dir. -/
def partialFourierTransform (dx : Measure A) (ψ : AddChar A Circle) (Φ : GL (Fin 2) A → ℂ)
    (y : A) (g : GL (Fin 2) A) : ℂ :=
  Fourier.fourierIntegral ψ dx (fun x => Φ (g⁻¹ * upperRightHom x * g)) (-y)

/-- (16.2.6): `2c log c₁ ∫_{N_A} ∫_K Φ(k⁻¹ n⁻¹ γ n k) dk dn` (number field; for a function field
`c₁ = q^n` and `2 log c₁` becomes `2n - 1`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), equation (16.2.6).
Catalogue: nt-def-the-deferred-integral-16-2-6. -/
def deferredIntegral [MeasurableSpace (GL (Fin 2) A)] {Kc : Subgroup (GL (Fin 2) A)}
    (c c₁ : ℝ) (dn : Measure A) (dk : Measure Kc) (Φ : GL (Fin 2) A → ℂ) (γ : GL (Fin 2) A) : ℂ :=
  2 * c * Real.log c₁ * ∫ x, ∫ κ,
    Φ ((κ : GL (Fin 2) A)⁻¹ * (upperRightHom x)⁻¹ * γ * upperRightHom x * κ) ∂dk ∂dn

variable [TopologicalSpace A] [IsTopologicalRing A] {η : Aˣ →* Circle}

open scoped Classical in
/-- `E(µ, ν, s)`: the projection of `L(s) = ⊕_P B(µα^{s/2}, να^{-s/2})` onto its `p = (µ, ν)`
summand; `T_s` acts summandwise, so on flat families it is the coordinate projection for all `s`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 276, prose.
Catalogue: nt-con-spectral-projection-e-s-onto-a-principal-series-component-of. -/
def EisensteinParameters.componentProjection {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (p : P.carrier) :
    (P.carrier → GL (Fin 2) A → ℂ) →ₗ[ℂ] P.carrier → GL (Fin 2) A → ℂ :=
  LinearMap.single ℂ (fun _ => GL (Fin 2) A → ℂ) p ∘ₗ LinearMap.proj p

variable [LocallyCompactSpace A]

namespace GL2Iwasawa

variable (I : GL2Iwasawa A)

/-- The Siegel-domain truncation `χ`: `χ(g) = 1` if `|α/β| ≥ c₁` for `g = n(x) d(α, β) k`, else `0`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 279-280, prose.
Catalogue: nt-con-siegel-domain-truncation-and-the-reduction-element. -/
def siegelIndicator (c₁ : ℝ) (g : GL (Fin 2) A) : ℝ :=
  if c₁ ≤ Real.exp (I.height g) then 1 else 0

/-- The Bruhat factor `λ(n) = |α'/β'|`, where `w n = n' d(α', β') k'` (Iwasawa), `n = n(x)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 281, prose.
Catalogue: nt-con-the-bruhat-factor-n. -/
def bruhatFactor (x : A) : ℝ :=
  Real.exp (I.height (weylElement A * upperRightHom x))

variable (F) in
/-- `E₁(g, φ, s) = Σ_{δ ∈ P_F\G_F} [T_s⁻¹φ(δg) + M(s)T_s⁻¹φ(δg)] χ(δg)`, `χ` the truncation at `c₁`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16, unnumbered (paragraph defining
E1(g,φ,s) and E2(g,φ,s)), p. 286.
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
def eisensteinLeadingTerm (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) (c₁ : ℝ)
    (φ : GL (Fin 2) A → ℂ) (s : ℂ) (g : GL (Fin 2) A) : ℂ :=
  ∑' γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
    let δg := map (n := Fin 2) (algebraMap F A) γ.out * g
    ((I.toFlat s).symm φ δg + M s ((I.toFlat s).symm φ) δg) * (I.siegelIndicator c₁ δg : ℂ)

variable [MeasurableSpace (GL (Fin 2) A)]
  (dg : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) A)))))

/-- `ρ(Φ, µ, ν, s)` on flat sections: `∫_{Z_A\G_A} Φ(g) T_s ρ(g) T_s⁻¹ φ dg`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 278-279, prose.
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
def flatConvolution (Φ : GL (Fin 2) A → ℂ) (s : ℂ) (φ : GL (Fin 2) A → ℂ) (h : GL (Fin 2) A) :
    ℂ :=
  ∫ q, Φ q.out * I.flatTranslate s q.out φ h ∂dg

/-- The matrix coefficient `ρ_{ij}(Φ, µ, ν, s) = ⟪φ_i, ρ(Φ, µ, ν, s) φ_j⟫`
`= ∫_K (ρ(Φ,s)φ_j) φ̄_i dk`, the coefficient of `φ_i` in `ρ(Φ, s) φ_j`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 278-279, prose.
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
def flatMatrixCoeff (dk : Measure I.K) (Φ : GL (Fin 2) A → ℂ) (s : ℂ)
    (φᵢ φⱼ : GL (Fin 2) A → ℂ) : ℂ :=
  ∫ κ, I.flatConvolution dg Φ s φⱼ κ * conj (φᵢ κ) ∂dk

end GL2Iwasawa

/-- `E₂(g, φ, s) = E(g, φ, s) - E₁(g, φ, s)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16, unnumbered (paragraph defining
E1(g,φ,s) and E2(g,φ,s)), p. 286.
Catalogue: nt-con-decomposition-of-an-eisenstein-series-into-its-leading-terms. -/
def EisensteinSeries.truncationRemainder {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E : EisensteinSeries F I p) (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) (c₁ : ℝ)
    (φ : GL (Fin 2) A → ℂ) (s : ℂ) (g : GL (Fin 2) A) : ℂ :=
  E.E φ s g - I.eisensteinLeadingTerm F M c₁ φ s g

namespace EisensteinParameters

/-- `Σ_{µ,ν,i,j} ∫ ρ_{ij}(s) e₁(g, φ_i, s) \overline{e₂(h, φ_j, s)} dt` (`s = it`), with
`φ_i = b p i`; `dt` carries the normalisation: `(4πc)⁻¹ dt` on `ℝ` for a number field, the
corresponding measure on a period of `t` for a function field.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 278-279, prose.
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
def eisensteinKernel {ℓ : Aˣ →* Multiplicative ℝ} (P : EisensteinParameters F ℓ η)
    {ι : P.carrier → Type*} (ρ : ∀ p, ι p → ι p → ℂ → ℂ) (b : ∀ p, ι p → GL (Fin 2) A → ℂ)
    (e₁ e₂ : P.carrier → (GL (Fin 2) A → ℂ) → ℂ → GL (Fin 2) A → ℂ) (dt : Measure ℝ)
    (g h : GL (Fin 2) A) : ℂ :=
  ∑' x : Σ p, ι p × ι p, ∫ t, ρ x.1 x.2.1 x.2.2 (t * Complex.I) *
    e₁ x.1 (b x.1 x.2.1) (t * Complex.I) g * conj (e₂ x.1 (b x.1 x.2.2) (t * Complex.I) h) ∂dt

variable [MeasurableSpace (GL (Fin 2) A)] {I : GL2Iwasawa A} (P : EisensteinParameters F I.ℓ η)
  (E : ∀ p : P.carrier, EisensteinSeries F I p.1)
  (dg : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) A)))))
  (dk : Measure I.K) (Φ : GL (Fin 2) A → ℂ) {ι : P.carrier → Type*}
  (b : ∀ p, ι p → GL (Fin 2) A → ℂ) (dt : Measure ℝ)

/-- The kernel of `Eρ(Φ)`: `Σ (1/4πc) ∫ ρ_{ij}(Φ,µ,ν,s) E(g,φ_i,s) \overline{E(h,φ_j,s)} d|s|`, with
`{φ_i(µ,ν)} = b p` an orthonormal basis of `B̂(µ,ν)`. The kernel of `ρ(Φ)` is `automorphicKernel`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 278-279, prose.
Catalogue: nt-con-matrix-coefficients-ji-s-and-the-kernel-of-e. -/
def spectralKernel (g h : GL (Fin 2) A) : ℂ :=
  P.eisensteinKernel (fun p i j s => I.flatMatrixCoeff dg dk Φ s (b p i) (b p j)) b
    (fun p => (E p).E) (fun p => (E p).E) dt g h

/-- `Φ_{mn}(g) = Σ (1/4πc) ∫ H_{mn}(g; µ, ν, i, j, s) d|s|`, where
`H_{mn} = ρ_{ij}(Φ,µ,ν,s) E_m(g, φ_i, s) \overline{E_n(g, φ_j, s)}` (`E₁`, `E₂` for `c₁` and `M`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16, unnumbered (paragraph introducing
H(g;µ,ν,i,j,s) and Φmn(g)), p. 286.
Catalogue: nt-con-decomposition-of-the-diagonal-kernel-of-the-eisenstein-contr. -/
def kernelComponent (M : P.carrier → ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) (c₁ : ℝ)
    (m n : Fin 2) (g : GL (Fin 2) A) : ℂ :=
  let piece : Fin 2 → P.carrier → (GL (Fin 2) A → ℂ) → ℂ → GL (Fin 2) A → ℂ :=
    ![fun p => I.eisensteinLeadingTerm F (M p) c₁, fun p => (E p).truncationRemainder (M p) c₁]
  P.eisensteinKernel (fun p i j s => I.flatMatrixCoeff dg dk Φ s (b p i) (b p j)) b
    (piece m) (piece n) dt g g

/-- `φ̃(g) = (1/2π) ∫ E(g, φ(t), it) dt`, `E(g, φ, s) = Σ_P E(g, φ(µ,ν), s)` (number-field
normalisation); `φ̃` is the `L²` limit of these integrals for `φ` truncated to `[-T, T]`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 272.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
def eisensteinWavePacket (φ : ℝ → P.carrier → GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t, ∑ᶠ p, (E p).E (φ t p) (t * Complex.I) g

variable (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))

/-- `A₁(η)`: the `L²`-closure in `A(η)` of the wave packets `φ̃` of simple tensors
`φ(t) = c(t) Φ`, `c ∈ C_c(ℝ)`, `Φ ∈ L̂`. These data lie in `L²(ℝ; L)` and span a dense subspace
of it; their symmetrisations are dense in `H`, so this is the image of `H` under the isometry
`φ ↦ φ̃`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 272.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
def continuousSpectrum : Submodule ℂ (GL (Fin 2) A → ℂ) :=
  l2Closure μ (gl2L2 F A η μ)
    {ψ | ∃ (c : ℝ → ℂ) (Φ : P.carrier → GL (Fin 2) A → ℂ), Continuous c ∧ HasCompactSupport c ∧
      Φ ∈ P.algebraicSum I ∧ ψ = P.eisensteinWavePacket E fun t => c t • Φ}

open scoped Classical in
/-- `E`, the orthogonal projection of `A(η)` onto `A₁(η)`: some `ψ ∈ A₁(η)` with `φ - ψ ⊥ A₁(η)`
(`∫ (φ - ψ) χ̄ dμ = 0` for `χ ∈ A₁(η)`); `0` if there is none.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 272.
Catalogue: nt-con-the-isometry-of-h-onto-the-continuous-spectrum-subspace-a1. -/
def continuousSpectrumProjection (φ : GL (Fin 2) A → ℂ) : GL (Fin 2) A → ℂ :=
  if h : ∃ ψ ∈ P.continuousSpectrum E μ, ∀ χ ∈ P.continuousSpectrum E μ,
      ∫ q, (φ q.out - ψ q.out) * conj (χ q.out) ∂μ = 0 then h.choose else 0

end EisensteinParameters

end AutomorphicForm
