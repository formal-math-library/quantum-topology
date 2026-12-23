import Canon.NumberTheory.Automorphic.TraceFormula.TruncatedKernel

noncomputable section

open MeasureTheory Filter Topology

namespace AutomorphicForm

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- `M(w̃_s,λ)`: the integral (7.2) with the representative `w_s ∈ G(ℚ)` of `s` replaced by a
representative `w̃ = w̃_s` in the maximal compact subgroup `K`: `(M(w̃,λ)φ)(x) = ∫ φ(w̃⁻¹nx)
e^{(λ+ρ_P)(H_P(w̃⁻¹nx))} e^{-(sλ+ρ_{P'})(H_{P'}(x))} dn` over `(N' ∩ w̃Nw̃⁻¹)\N'`
(`N = N_P(𝔸)`, `N' = N_{P'}(𝔸)`, `dn = μ`, `λ = ν`).
See more: arthur-intro-trace-formula, pp. 86-87, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, p. 86.
Catalogue: nt-con-the-operator-m-w-s-via-the-k-representative-of-s. -/
def compactIntertwining {E 𝔞 𝔞' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [AddCommGroup 𝔞] [Module ℝ 𝔞] [AddCommGroup 𝔞'] [Module ℝ 𝔞'] (K N N' : Subgroup G) (w : K)
    (μ : Measure (Quotient (QuotientGroup.rightRel
      ((N' ⊓ N.comap (MulAut.conj (w : G)⁻¹).toMonoidHom).subgroupOf N'))))
    (H : G → 𝔞) (hH : ∀ n ∈ N, ∀ y, H (n * y) = H y) (H' : G → 𝔞') (ρ : Module.Dual ℝ 𝔞)
    (ρ' : Module.Dual ℝ 𝔞') (s : 𝔞 ≃ₗ[ℝ] 𝔞') (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → E)
    (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) : G → E :=
  langlandsIntertwining N N' w μ H hH H' ρ ρ' s ν φ hφ

/-- The Fourier transform `Ψ_Q(µ,x) = ∫_{A_Q(ℝ)⁰ ∩ G(𝔸)¹} e^{-(µ+ρ_Q)(H_Q(ax))} ψ_Q(ax) da` of
`ψ = ψ_Q` (a function on `N_Q(𝔸)M_Q(ℚ)\G(𝔸)¹`), `A = A_Q(ℝ)⁰ ∩ G(𝔸)¹`, `H = H_Q`, `ρ = ρ_Q`,
`µ ∈ 𝔞_{Q,ℂ}^*`.
See more: arthur-intro-trace-formula, equation (15.6), pp. 83-84.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered formula, p. 83.
Catalogue: nt-con-the-fourier-transform-q-x-of-q. -/
def parabolicFourierTransform {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (A : Subgroup G)
    (da : Measure A) (H : G → 𝔞) (ρ : Module.Dual ℝ 𝔞) (ψ : G → ℂ) (μ : 𝔞 →ₗ[ℝ] ℂ) (x : G) :
    ℂ :=
  ∫ a : A, Complex.exp (-(μ (H ((a : G) * x)) + ρ (H ((a : G) * x)))) * ψ ((a : G) * x) ∂da

section WeightOperator

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (b : P.Base)
  [∀ Θ : Set b.support, MeasurableSpace (P.rootVanishingSubspace (Subtype.val '' Θ))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

open Classical in
/-- `M_P(π_λ) = lim_{ζ→0} Σ_Q Σ_{s ∈ W(𝔞_P,𝔞_Q)} θ_Q(sζ)⁻¹ M(w̃_s,π_λ)⁻¹ M(w̃_s,π_{λ+ζ})` on the
Hilbert space `V` of `I_P(π_λ)` (`P = Θ`, `Q = Θ'`, `Mw Θ' s λ = M(w̃_s,π_λ) : V → W Θ' s`),
`θ_Q = (dμ Θ').thetaPolynomial (c Θ')`, `c Θ'` the coroots `Δ_Q^∨` (`hc`); the limit is taken
vector by vector, `ζ ∈ i𝔞_P^*` tending to `0` pointwise with every `θ_Q(sζ) ≠ 0`.
See more: arthur-intro-trace-formula, equation (15.14), p. 87.
See more: clay-harmonic-analysis-trace-formula, equation (15.14), p. 87.
Catalogue: nt-con-the-operator-mp. -/
def inducedWeightOperator (Θ : Set b.support)
    (dμ : ∀ Θ' : Set b.support, Measure (P.rootVanishingSubspace (Subtype.val '' Θ')))
    (c : ∀ Θ' : Set b.support, {α : b.support // α ∉ Θ'} →
      P.rootVanishingSubspace (Subtype.val '' Θ'))
    (hc : ∀ Θ' α, (c Θ' α : N) = b.parabolicProjection Θ' (P.coroot α.1.1))
    {W : ∀ Θ' : Set b.support, (P.rootVanishingSubspace (Subtype.val '' Θ) ≃ₗ[ℝ]
      P.rootVanishingSubspace (Subtype.val '' Θ')) → Type*}
    [∀ Θ' s, NormedAddCommGroup (W Θ' s)] [∀ Θ' s, NormedSpace ℂ (W Θ' s)]
    (Mw : ∀ Θ' s, (P.rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → V →L[ℂ] W Θ' s)
    (lam : P.rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) (v : V) : V :=
  limUnder (comap (fun ζ : P.rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ => ⇑ζ) (𝓝 0) ⊓
      𝓟 {ζ | (∀ H, (ζ H).re = 0) ∧ ∀ Θ', ∀ s ∈ P.langlandsWeylSet (Subtype.val '' Θ)
        (Subtype.val '' Θ'), (dμ Θ').thetaPolynomial (c Θ') (ζ ∘ₗ s.symm.toLinearMap) ≠ 0})
    fun ζ => ∑ Θ', ∑ᶠ s ∈ P.langlandsWeylSet (Subtype.val '' Θ) (Subtype.val '' Θ'),
      ((dμ Θ').thetaPolynomial (c Θ') (ζ ∘ₗ s.symm.toLinearMap))⁻¹ •
        (Mw Θ' s lam).inverse (Mw Θ' s (lam + ζ) v)

end WeightOperator

section Truncated

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (b : P.Base) (H₀ : G → N) (Pℚ Nu : Set b.support → Subgroup G)
  (dn : ∀ Θ, Measure (Nu Θ)) (dx : Measure G) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- The linear operator `M^T_{P,χ}(λ)` on `H°_{P,χ}` (`H0`), the dense subspace of the `K`-finite
and `Z_∞`-finite vectors of the Hilbert space `H_{P,χ}` (`V`): `⟨M^T φ'',φ⟩ = ∫_{G(ℚ)\G(𝔸)¹}
E(x,φ'',λ) conj(Λ^T E(x,φ,λ)) dx` for `φ'', φ ∈ H°_{P,χ}`, the integrals being convergent, `E(·,φ,λ)
= Eis φ`, `Λ^T` Arthur's truncation (`hE`, `hH` its invariance hypotheses), `dx` on a fundamental
domain. The operator is defined on `H°_{P,χ}` alone and not asked to be bounded: by the
Maass–Selberg formula it is unbounded already for `SL(2)` and imaginary `λ`. Wider than the source:
`H0` may be any subspace of an inner product space and `Eis φ` any functions with the stated
invariance.
See more: arthur-intro-trace-formula, equation (15.1), §15, p. 81.
See more: clay-harmonic-analysis-trace-formula, equation (15.1), p. 81.
Catalogue: nt-con-the-weighted-character-operator-m-t-p. -/
structure TruncatedEisensteinOperator (H0 : Submodule ℂ V) (Eis : H0 → G → ℂ)
    (hE : ∀ φ Θ, ∀ p ∈ Pℚ Θ, ∀ y, ∫ n, Eis φ (n * (p * y)) ∂dn Θ = ∫ n, Eis φ (n * y) ∂dn Θ)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) where
  /-- The operator `M^T_{P,χ}(λ)`. -/
  toLinearMap : H0 →ₗ[ℂ] H0
  /-- The integrals `∫ E(x,φ'',λ) conj(Λ^T E(x,φ,λ)) dx` converge absolutely. -/
  integrable : ∀ φ'' φ : H0, Integrable (fun x => Eis φ'' x *
    starRingEnd ℂ (arthurTruncation b H₀ Pℚ Nu dn T (Eis φ) (hE φ) hH x)) dx
  /-- `⟨M^T φ'',φ⟩ = ∫ E(x,φ'',λ) conj(Λ^T E(x,φ,λ)) dx` on `H°_{P,χ}`. -/
  inner_apply : ∀ φ'' φ : H0, inner ℂ φ (toLinearMap φ'') =
    ∫ x, Eis φ'' x * starRingEnd ℂ (arthurTruncation b H₀ Pℚ Nu dn T (Eis φ) (hE φ) hH x) ∂dx

variable {b H₀ Pℚ Nu dn dx} in
/-- The weighted character `tr(M^T_{P,χ}(λ) I_{P,χ}(λ,f))`, `I = I_{P,χ}(λ,f)`: the spectral
analogue of a weighted orbital integral. It is the sum of `⟨M^T I e_i, e_i⟩ = ⟨I e_i, M^T e_i⟩`
along a Hilbert basis `e` of `H_{P,χ}` with every `e_i ∈ H°_{P,χ}`. The right-hand form is used,
since `I e_i` lies in `H°_{P,χ}` only if `f` is `K`-finite; it needs `M^T` to be symmetric, as it is
for Eisenstein series.
See more: arthur-intro-trace-formula, §15, p. 81, prose (title and opening); made precise by
Theorem 15.1.
Catalogue: nt-def-weighted-character. -/
def TruncatedEisensteinOperator.weightedCharacter {H0 : Submodule ℂ V} {Eis : H0 → G → ℂ} {hE hH}
    {T : N} (MT : TruncatedEisensteinOperator b H₀ Pℚ Nu dn dx H0 Eis hE hH T) {κ : Type*}
    (e : HilbertBasis κ ℂ V) (he : ∀ i, e i ∈ H0) (I : V →L[ℂ] V) : ℂ :=
  ∑' i, inner ℂ (MT.toLinearMap ⟨e i, he i⟩ : V) (I (e i))

end Truncated

end AutomorphicForm
