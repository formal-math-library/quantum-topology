import Canon.NumberTheory.ClassFieldTheory.WeilGroup
import Canon.NumberTheory.Automorphic.LocalLanglands
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
open MeasureTheory ValuativeRel

namespace FiniteField

/-- The standard additive character `ψ(a) = exp((2πi/p) Tr_{𝔽_q/𝔽_p}(a))` of a finite field `F`
of characteristic `p` (`q = p^n`; `𝔽_p` is `ZMod p`, acting through the algebra structure).
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 199.
See more: Reis, A note on additive characters of finite fields, arXiv:2005.00911, §1 (χ_a with a = 1)
Catalogue: nt-def-standard-additive-character. -/
def standardAddChar (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] : AddChar F ℂ :=
  (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

end FiniteField

namespace VectorFourier

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [MeasurableSpace V]

/-- The Fourier transform `f̂(Y) = ∫_V f(Z) ψ(B(Y, Z)) dZ` of `f : V → ℂ`, for a pairing
`B : W × V → R`, an additive character `ψ` of `R` and a measure `dZ` on `V`; the inverse
transform `fˇ` is `pairingFourier ψ⁻¹`. The source's `V = W = 𝔤` (a `p`-adic Lie algebra), `B`
`G`-invariant symmetric nondegenerate and `dZ` self-dual (`IsSelfDualMeasure`) are not imposed.
It is Mathlib's `VectorFourier.fourierIntegral` for the pairing `-B.flip`: Mathlib's transform
has `ψ(-L(Z, Y))`, and the source's sign `ψ(+B(Y, Z))` is carried by `L = -B.flip`.
See more: clay-harmonic-analysis-trace-formula, §8.2, equation 8.2.3 and surrounding text, p. 427.
Catalogue: nt-def-fourier-transform. -/
def pairingFourier (ψ : AddChar R Circle) (μ : Measure V) (B : W →ₗ[R] V →ₗ[R] R) (f : V → ℂ)
    (Y : W) : ℂ :=
  VectorFourier.fourierIntegral ψ μ (-B.flip) f Y

/-- `dZ` is a self-dual Haar measure on `V` for `ψ` and `B`: `(f̂)ˇ = f` for every `f ∈ C_c^∞(V)`
(locally constant, compactly supported), i.e. `f ↦ fˇ` inverts `f ↦ f̂`. The notion is meant for
totally disconnected `V` (the source's `p`-adic `𝔤`): on a connected `V` (`ℝ`, `ℂ`) the only such
`f` is `0`, so there the predicate reduces to `μ.IsAddHaarMeasure`.
See more: clay-harmonic-analysis-trace-formula, §8.2, equation 8.2.3 and surrounding text, p. 427.
Catalogue: nt-def-fourier-transform. -/
def IsSelfDualMeasure [TopologicalSpace V] (ψ : AddChar R Circle) (μ : Measure V)
    (B : V →ₗ[R] V →ₗ[R] R) : Prop :=
  (∀ f ∈ compactlySupportedLocallyConstant V ℂ,
    pairingFourier ψ⁻¹ μ B (pairingFourier ψ μ B f) = f) ∧ μ.IsAddHaarMeasure

/-- Arthur's `h_{x,μ}(Y₁) = ∫_{𝔫} f(x⁻¹ μ exp(X₁) x) ψ(⟨Y₁, X₁⟩) dX₁`: the Fourier transform of
`X ↦ f(x⁻¹ m exp(X) x)`, for `𝔫 = V` (the source's `𝔫_{P₁}(𝔸)`), `exp : V → G`, `⟨·,·⟩ = B`,
`ψ` a character of `R` (`𝔸`, trivial on `ℚ`), `f : G → ℂ` (`C_c^∞(G(𝔸))`), `x, m ∈ G` (`m` is
the source's `μ ∈ M_{P₁}(ℚ)`). It is a function of `Y₁`, not asserted Schwartz–Bruhat.
See more: arthur-intro-trace-formula, p. 45, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered, prose, following (8.8), p. 45.
Catalogue: nt-def-the-schwartz-bruhat-function-h-x. -/
def unipotentFourierKernel {G : Type*} [Group G] (ψ : AddChar R Circle) (μ : Measure V)
    (B : W →ₗ[R] V →ₗ[R] R) (exp : V → G) (f : G → ℂ) (x m : G) : W → ℂ :=
  pairingFourier ψ μ B fun X => f (x⁻¹ * m * exp X * x)

end VectorFourier

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable [MeasurableSpace K]

/-- JL's local constant `ε(s, ω, ψ)`: the entire `ε` with
`Z(ω⁻¹α^{1-s}, φ̂)/L(1-s, ω⁻¹) = ε(s, ω, ψ) Z(ωα^s, φ)/L(s, ω)` for `φ ∈ S(K)`, `φ̂` the
`ψ`-Fourier transform for the self-dual `dx = μ`: Canon's `ε(s, ω, ψ, dx)` at that `μ` (the ratio
of zeta integrals does not see `d^×α`). A self-dual `μ` is unique, so the value is `μ`-free. `K`
carries its Borel σ-algebra (under a coarser one no measure is self-dual and `rootNumber` has no
input).
See more: jacquet-langlands-gl2, p. 52, prose.
Catalogue: nt-def-local-epsilon-factor-root-number. -/
def rootNumber [BorelSpace K] (ψ : AddChar K Circle) (μ : Measure K)
    (_hμ : VectorFourier.IsSelfDualMeasure ψ μ (LinearMap.mul K K))
    (ω : ContinuousMonoidHom Kˣ ℂˣ) (s : ℂ) : ℂ :=
  localEpsilonFactor K μ ψ ω.toMonoidHom s

variable (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The local `L`-function `L(s, r) = det(1 - q^{-s} r(Frob) | V^{I_K})⁻¹` of a representation `r`
of the Weil group `W_K` (nonarchimedean `K`): Canon's `L(s, r ∘ pr₁)` for `pr₁ : W'_K → W_K`
(`SL₂(ℂ)` acts trivially, so `V^{I_K × U} = V^{I_K}`; `Frob` arithmetic).
See more: arthur-intro-trace-formula, §28, unnumbered, p. 213.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 213.
Catalogue: nt-def-local-l-function-and-epsilon-factor. -/
def weilLFactor {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ (WeilGroup K Ks) V) (s : ℂ) : ℂ :=
  localLFunction K Ks r (MonoidHom.fst _ _) s

end IsNonarchimedeanLocalField
