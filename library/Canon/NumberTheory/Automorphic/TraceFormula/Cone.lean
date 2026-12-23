import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum
import Canon.RepresentationTheory.Smooth.OrthogonalSet

noncomputable section

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

namespace Base

variable {P : RootPairing ι ℝ M N} (b : P.Base)

open Classical in
/-- `τ_P`: the characteristic function of `𝔞_P^+ = {H | α(H) > 0, α ∈ Δ_P}`, read on `𝔞₀` through
`H ↦ H_P` (`Θ = Δ₀^P`, `α_P(H) = α(H_P)`).
See more: arthur-intro-trace-formula, §6, unnumbered, p. 29.
See more: clay-harmonic-analysis-trace-formula, §6, unnumbered.
Catalogue: nt-def-the-characteristic-functions-p-and-hat-p-of-cones-in-a-p. -/
def chamberIndicator (Θ : Set b.support) (H : N) : ℝ :=
  if ∀ i : {i : b.support // i ∉ Θ}, 0 < P.toLinearMap (b.parabolicSimpleRoot Θ i) H then 1 else 0

open Classical in
/-- `τ̂_P`: the characteristic function of `{H | ϖ(H) > 0, ϖ ∈ Δ̂_P}`, `Δ̂_P = {ϖ_α | α ∈ Δ₀ ∖ Θ}`
(the open cone spanned by `Δ_P^∨`), on `𝔞₀`.
See more: arthur-intro-trace-formula, §6, unnumbered, p. 29.
See more: clay-harmonic-analysis-trace-formula, §6, unnumbered.
Catalogue: nt-def-the-characteristic-functions-p-and-hat-p-of-cones-in-a-p. -/
def corootConeIndicator (Θ : Set b.support) (H : N) : ℝ :=
  if ∀ i : {i : b.support // i ∉ Θ}, 0 < P.toLinearMap (b.rootSpanFundamentalWeight i.1) H
  then 1 else 0

open Classical in
/-- `τ_{P₁}^P = τ_{P₁ ∩ M_P}` (`Θ₁ = Δ₀^{P₁} ⊆ Θ = Δ₀^P`): `α_{P₁}(H) > 0` for `α ∈ Θ ∖ Θ₁`, on
`𝔞₀` (through the `𝔞_{P₁}^P`-component).
See more: arthur-intro-trace-formula, §8, p. 39, prose.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered, prose.
Catalogue: nt-def-relative-characteristic-functions-p-p1-and-p-p1. -/
def relativeChamberIndicator (Θ₁ Θ : Set b.support) (H : N) : ℝ :=
  if ∀ i : Θ, ∀ h : i.1 ∉ Θ₁, 0 < P.toLinearMap (b.parabolicSimpleRoot Θ₁ ⟨i.1, h⟩) H
  then 1 else 0

open Classical in
/-- `τ̂_{P₁}^P = τ̂_{P₁ ∩ M_P}`: `ϖ_α^P(H) > 0` for `α ∈ Θ ∖ Θ₁`, with
`ϖ_α^P = Σ_{β ∈ Θ} (C_Θ⁻¹)_{αβ} β` the fundamental weights of `M_P`.
See more: arthur-intro-trace-formula, §8, p. 39, prose.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered, prose.
Catalogue: nt-def-relative-characteristic-functions-p-p1-and-p-p1. -/
def relativeCorootConeIndicator (Θ₁ Θ : Set b.support) (H : N) : ℝ :=
  if ∀ i : Θ, i.1 ∉ Θ₁ → 0 < ∑ j : Θ, ((b.cartanMatrixIn ℝ).submatrix Subtype.val
      Subtype.val)⁻¹ i j * P.toLinearMap (P.root j.1.1) H
  then 1 else 0

open Classical in
/-- `σ_{P₁}^{P₂}(H) = Σ_{Q ⊇ P₂} (−1)^{dim(A_{P₂}/A_Q)} τ_{P₁}^Q(H) τ̂_Q(H)`.
See more: arthur-intro-trace-formula, p. 41, unnumbered (introduced just before Lemma 8.3).
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered construction leading to identity (8.2).
Catalogue: nt-def-the-function-p1-p2-h1. -/
def arthurSigma (Θ₁ Θ₂ : Set b.support) (H : N) : ℝ :=
  ∑ Θ ∈ Finset.univ.filter (Θ₂ ⊆ ·),
    (-1) ^ (Θ \ Θ₂).ncard * (b.relativeChamberIndicator Θ₁ Θ H * b.corootConeIndicator Θ H)

open Classical in
/-- `Γ'_P(H, X)`, by downward induction on `dim(A_P/A_G)`, from
`τ̂_P(H − X) = Σ_{Q ⊇ P} (−1)^{dim(A_Q/A_G)} τ̂_P^Q(H) Γ'_Q(H, X)` (9.1).
See more: arthur-intro-trace-formula, p. 47, unnumbered; equation (9.1).
See more: clay-harmonic-analysis-trace-formula, (9.1).
Catalogue: nt-def-the-function-p-h-x. -/
def arthurGammaPrime (Θ : Set b.support) (H X : N) : ℝ :=
  (-1) ^ Θᶜ.ncard * (b.corootConeIndicator Θ (H - X) -
    ∑ Q ∈ (Finset.univ.filter (Θ ⊂ ·)).attach,
      (-1) ^ Q.1ᶜ.ncard * b.relativeCorootConeIndicator Θ Q.1 H * arthurGammaPrime Q.1 H X)
termination_by Θᶜ.ncard
decreasing_by
  exact Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 (Finset.mem_filter.1 Q.2).2)

open Classical in
/-- Langlands' `φ_Q(Λ, H)`: for every `α ∈ Δ_Q`, `ϖ_α(H) > 0` if `Λ(α^∨) ≤ 0` and `ϖ_α(H) ≤ 0` if
`Λ(α^∨) > 0`.
See more: arthur-intro-trace-formula, §11, unnumbered, p. 61.
See more: clay-harmonic-analysis-trace-formula, §11, unnumbered, p. 61.
Catalogue: nt-def-langlands-characteristic-function-of-a-chamber-dependent-con. -/
def langlandsChamberIndicator (Θ : Set b.support) (Λ : M) (H : N) : ℝ :=
  if ∀ i : {i : b.support // i ∉ Θ},
      (P.toLinearMap Λ (b.parabolicSimpleCoroot Θ i) ≤ 0 →
        0 < P.toLinearMap (b.rootSpanFundamentalWeight i.1) H) ∧
      (0 < P.toLinearMap Λ (b.parabolicSimpleCoroot Θ i) →
        P.toLinearMap (b.rootSpanFundamentalWeight i.1) H ≤ 0)
  then 1 else 0

/-- Langlands' sign `ε_Q(Λ) = (−1)^{#{α ∈ Δ_Q | Λ(α^∨) ≤ 0}}`.
See more: arthur-intro-trace-formula, §11, unnumbered, p. 61.
See more: clay-harmonic-analysis-trace-formula, §11, unnumbered, p. 61.
Catalogue: nt-def-langlands-sign-character-for-a-chamber-point. -/
def langlandsSign (Θ : Set b.support) (Λ : M) : ℝ :=
  (-1) ^ {i : {i : b.support // i ∉ Θ} |
    P.toLinearMap Λ (b.parabolicSimpleCoroot Θ i) ≤ 0}.ncard

/-- `P^s ⊇ P₁'` for `s : 𝔞_{P₁} ≃ 𝔞_{P₁'}` (`Θ₁ = Δ₀^{P₁}`, `Θ₁' = Δ₀^{P₁'}`):
`Δ_{P₁'}^{P^s} = {α ∈ Δ_{P₁'} | s⁻¹α > 0}`, `s⁻¹α = α ∘ s` a root in `Φ_{P₁}`.
See more: arthur-intro-trace-formula, §11, unnumbered, p. 62.
Catalogue: nt-con-the-parabolic-subgroup-p-s-attached-to-s-and-p1. -/
def weylSetParabolic (Θ₁ Θ₁' : Set b.support)
    (s : P.rootVanishingSubspace (Subtype.val '' Θ₁) ≃ₗ[ℝ]
      P.rootVanishingSubspace (Subtype.val '' Θ₁')) : Set b.support :=
  Θ₁' ∪ {i | ∃ h : i ∉ Θ₁', ∃ φ ∈ b.parabolicRoots Θ₁,
    ∀ H : P.rootVanishingSubspace (Subtype.val '' Θ₁),
      P.toLinearMap φ H = P.toLinearMap (b.parabolicSimpleRoot Θ₁' ⟨i, h⟩) (s H)}

end Base

variable (P : RootPairing ι ℝ M N)

/-- The `(G,M)`-family `c_P(λ, Y) = e^{λ(Y_P)}` of a positive `(G,M)`-orthogonal set `Y` in
`𝔞_M = N ⧸ span(coroots of L)`, at `λ ∈ 𝔞_{M,ℂ}^*`.
See more: arthur-intro-trace-formula, equation (17.2).
Catalogue: nt-con-the-g-m-family-cp-y-e-yp-attached-to-a-positive-orthogonal-s. -/
def orthogonalSetFamily (L : Set ι) (Y : Set ι → N ⧸ Submodule.span ℝ (P.coroot '' L))
    (Ψ : Set ι) (lam : (N ⧸ Submodule.span ℝ (P.coroot '' L)) →ₗ[ℝ] ℂ) : ℂ :=
  Complex.exp (lam (Y Ψ))

end RootPairing
