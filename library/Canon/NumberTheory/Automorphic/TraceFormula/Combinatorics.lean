import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Canon.RepresentationTheory.Smooth.ParabolicLevi.Chamber
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

noncomputable section

open Set MeasureTheory

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The chamber `𝔞_P^+ = {H ∈ 𝔞_M | α(H) > 0 for every root α of (P, A_M)}` of `P ∈ 𝒫(M)` with
roots `Ψ` (`M` its Levi); the roots of `(P, A_M)` restrict those of `N_P`. For `P = G` it is `𝔞_G`.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered, p. 92.
See more: clay-harmonic-analysis-trace-formula, (12.4.1).
See more: arthur-intro-trace-formula, §16, p. 92, unnumbered.
Catalogue: nt-def-weyl-chamber. -/
def parabolicChamber (Ψ : Set ι) : Set N :=
  {H | H ∈ P.rootVanishingSubspace (P.leviRootSet Ψ) ∧
    ∀ i ∈ P.unipotentRadicalRootSet Ψ, 0 < P.toLinearMap (P.root i) H}

/-- The dual chamber `(𝔞_M^*)_P^+ = {λ ∈ 𝔞_M^* | λ(α^∨) > 0 for the roots α of (P, A_M)}`, where
`𝔞_M^* ⊆ 𝔞₀^*` is the set of `λ` vanishing on the coroots of `M`.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered, p. 92.
See more: clay-harmonic-analysis-trace-formula, (12.4.1).
See more: arthur-intro-trace-formula, §16, p. 92, unnumbered.
Catalogue: nt-def-weyl-chamber. -/
def parabolicDualChamber (Ψ : Set ι) : Set M :=
  {ν | (∀ i ∈ P.leviRootSet Ψ, P.toLinearMap ν (P.coroot i) = 0) ∧
    ∀ i ∈ P.unipotentRadicalRootSet Ψ, 0 < P.toLinearMap ν (P.coroot i)}

/-- `W^L(M)_reg` (`M ⊆ L` Levis with roots `Lm ⊆ Ll`), by its preimage in `W₀`: the `w ∈ W₀^L`
stabilising `𝔞_M` whose fixed space `ker(w)` in `𝔞_M` is exactly `𝔞_L`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 129.
See more: arthur-intro-trace-formula, p. 129, prose.
Catalogue: nt-def-regular-element-of-a-weyl-group. -/
def regularWeylSet (Lm Ll : Set ι) : Set P.weylGroup :=
  {w | w ∈ P.reflectionSubgroup Ll ∧ (∀ x ∈ P.rootVanishingSubspace Lm,
      Equiv.coweightEquiv P P w.1 x ∈ P.rootVanishingSubspace Lm) ∧
    {x | x ∈ P.rootVanishingSubspace Lm ∧ Equiv.coweightEquiv P P w.1 x = x} =
      (P.rootVanishingSubspace Ll : Set N)}

namespace Base

variable {P} (b : P.Base)

/-- `Δ_{P₁}^{P₂}` (`Θᵢ = Δ₀^{Pᵢ}`, `P₁ ⊆ P₂`): the restrictions to `𝔞_{P₁}^{P₂} = 𝔞_{P₁} ∩ 𝔞₀^{P₂}`
of the simple roots in `Δ₀^{P₂} ∖ Δ₀^{P₁}`, indexed by them.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 26.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 26.
Catalogue: nt-con-relative-bases-p1-p2-hat-p1-p2-for-nested-standard-parabolic. -/
def relativeSimpleRoots (Θ₁ Θ₂ : Finset ι) (i : {i : b.support // i.1 ∈ Θ₂ ∧ i.1 ∉ Θ₁}) :
    Module.Dual ℝ ↥(P.rootVanishingSubspace Θ₁ ⊓ Submodule.span ℝ (P.coroot '' Θ₂)) :=
  (P.toLinearMap (P.root i.1)).domRestrict _

/-- `Δ̂_{P₁}^{P₂}`: the restrictions to `𝔞_{P₁}^{P₂}` of the weights `ϖ_α ∈ Δ̂_{P₁} ∖ Δ̂_{P₂}`, i.e.
`α ∈ Δ₀^{P₂} ∖ Δ₀^{P₁}`, indexed by them.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 26.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 26.
Catalogue: nt-con-relative-bases-p1-p2-hat-p1-p2-for-nested-standard-parabolic. -/
def relativeFundamentalWeights (Θ₁ Θ₂ : Finset ι) (i : {i : b.support // i.1 ∈ Θ₂ ∧ i.1 ∉ Θ₁}) :
    Module.Dual ℝ ↥(P.rootVanishingSubspace Θ₁ ⊓ Submodule.span ℝ (P.coroot '' Θ₂)) :=
  (P.toLinearMap (b.rootSpanFundamentalWeight i.1)).domRestrict _

open Classical in
/-- `χ^T_{P₁,P₂}(x) = F^{P₁}(x,T) σ_{P₁}^{P₂}(H_{P₁}(x) − T)`, `F` the set where `F^{P₁}(·,T) = 1`,
`H = H_{P₁}` and `T` valued in `𝔞_{P₁}` (for `T ∈ 𝔞₀` pass its projection `T_{P₁}`), with
`σ_{P₁}^{P₂} = Σ_{Q ⊇ P₂} (−1)^{dim(A_{P₂}/A_Q)} τ_{P₁}^Q τ̂_Q` on `𝔞_{P₁}`:
`τ_{P₁}^Q(h) = [α(h) > 0, α ∈ Δ₀^Q ∖ Δ₀^{P₁}]`, `τ̂_Q(h) = [ϖ_α(h) > 0, α ∉ Δ₀^Q]`; on `𝔞_{P₁}`
these `α`, `ϖ_α` are the restricted forms of `Δ_{P₁}^Q`, `Δ̂_Q`.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered, prose, immediately after (8.4).
See more: arthur-intro-trace-formula, p. 43, unnumbered.
Catalogue: nt-def-the-indicator-function-t-p1-p2-x. -/
def truncationIndicator {X : Type*} (Θ₁ Θ₂ : Finset ι) (F : Set X)
    (H : X → P.rootVanishingSubspace (Θ₁ : Set ι)) (T : P.rootVanishingSubspace (Θ₁ : Set ι))
    (x : X) : ℤ :=
  (if x ∈ F then 1 else 0) * ∑ Θ ∈ b.support.powerset with Θ₂ ⊆ Θ, (-1) ^ (Θ.card - Θ₂.card) *
    ((if ∀ i ∈ Θ, i ∉ Θ₁ → 0 < P.toLinearMap (P.root i) ↑(H x - T) then 1 else 0) *
      if ∀ i : b.support, i.1 ∉ Θ → 0 < P.toLinearMap (b.rootSpanFundamentalWeight i) ↑(H x - T)
        then 1 else 0)

/-- `n̄_{P₁}^{P₂}(ℚ)`: the `ξ ∈ n̄_{P₁}^{P₂} = n̄_{P₁} ∩ 𝔪_{P₂}` in no `n̄_{P₁}^P`, `P₁ ⊆ P ⊊ P₂`;
`n̄_{P₁}^P` is the sum of the root spaces `g α` (over any field `K`) of the negative roots in
`Σ_{Δ₀^P} ∖ Σ_{Δ₀^{P₁}}`. For `P₁ = P₂` it is `{0}`.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered, prose, following (8.7).
Catalogue: nt-def-the-lattice-complement-set-n-bar-p1-p2-q. -/
def oppositeNilradicalComplement {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : ι → Submodule K V) (Θ₁ Θ₂ : Finset ι) : Set V :=
  let n : Finset ι → Submodule K V := fun Θ =>
    ⨆ (i) (_ : ¬ b.IsPos i ∧ i ∉ P.rootSubsystem Θ₁ ∧ i ∈ P.rootSubsystem Θ), g i
  {ξ | ξ ∈ n Θ₂ ∧ ∀ Θ : Finset ι, Θ₁ ⊆ Θ → Θ ⊂ Θ₂ → ξ ∉ n Θ}

open Classical in
/-- `ψ^T_{P₁}(y) = Σ_P (−1)^{dim(A_P/A_G)} Σ_{s ∈ W(P₁;P)} τ̂_P(H_P(w_s y) − T)`, `P` standard,
`W(P₁;P)` the `s` with `s(Δ₀^{P₁}) = Δ₀^{P₁'} ⊆ Δ₀^P` and `s⁻¹α > 0` for `α ∈ Δ₀^P ∖ Δ₀^{P₁'}`,
`w_s = rep s`; `ϖ_α(H_P(z)) = ϖ_α(H₀(z))` for `α ∉ Δ₀^P`, so `H = H₀` is passed.
See more: clay-harmonic-analysis-trace-formula, §11, unnumbered, p. 60.
See more: arthur-intro-trace-formula, §11, unnumbered, p. 60.
Catalogue: nt-con-the-weight-function-t-y-p1-t-y. -/
def truncationWeight {X : Type*} [Mul X] (Θ₁ : Finset ι) (rep : Equiv.Perm ι → X) (H : X → N)
    (T : N) (y : X) : ℤ :=
  ∑ Θ ∈ b.support.powerset, (-1) ^ (b.support.card - Θ.card) *
    ∑ᶠ (s ∈ {s : Equiv.Perm ι | s ∈ P.weylGroupToPerm.range ∧ ⇑s '' Θ₁ ⊆ Θ ∧
        ∀ j ∈ Θ, j ∉ ⇑s '' Θ₁ → b.IsPos (s⁻¹ j)}),
      if ∀ i : b.support, i.1 ∉ Θ →
        0 < P.toLinearMap (b.rootSpanFundamentalWeight i) (H (rep s * y) - T) then 1 else 0

/-- The map `(P₁, t) ↦ Q = w_t⁻¹ P₁ w_t` (`P₁ ⊇ P₀` with `Θ' = Δ₀^{P₁}`, `t ∈ W(𝔞_P, 𝔞_{P₁})` by
`w_t`, `w_t(Δ₀^P) = Θ'`) into `𝒫(M_P)`: `Q` has roots `w_t⁻¹(Σ⁺ ∪ Σ_{Θ'})`. A bijection (a result).
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 128.
Catalogue: nt-con-bijection-between-pairs-p1-t-and-the-set-p-m-of-parabolics-w. -/
def weylPairParabolic (Θ : Finset ι) (p : {p : Finset ι × Equiv.Perm ι //
    p.2 ∈ P.weylGroupToPerm.range ∧ p.1 ⊆ b.support ∧ ⇑p.2 '' Θ = p.1}) : Set ι :=
  ⇑p.1.2⁻¹ '' ({i | b.IsPos i} ∪ P.rootSubsystem p.1.1)

end Base

end RootPairing

/-- `θ_P(λ) = vol(𝔞_M^G / ℤ(Δ_P^∨))⁻¹ Π_{α ∈ Δ_P} λ(α^∨)` for `λ ∈ 𝔞_{M,ℂ}^*` (`ℝ`-linear into `ℂ`),
`μ` the Haar measure on `E = 𝔞_M^G`, `c = Δ_P^∨`; also `θ_Q` of (15.7) (`P = Q`, `M = M_Q`) and
`θ_P^Q = θ_{P ∩ M_Q}` (`E = 𝔞_M^Q`, `c = Δ_P^{Q,∨}`).
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 93-94.
See more: arthur-intro-trace-formula, §17, p. 94, unnumbered.
See more: clay-harmonic-analysis-trace-formula, equation (15.7), p. 84.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 96.
Catalogue: nt-con-the-homogeneous-polynomial-p, nt-not-the-function-q,
nt-def-the-polynomial-q-p-for-nested-p-q. -/
def MeasureTheory.Measure.thetaPolynomial {E κ : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (μ : Measure E) (c : κ → E) (ν : E →ₗ[ℝ] ℂ) : ℂ :=
  ((μ (parallelepiped c)).toReal : ℂ)⁻¹ * ∏ i, ν (c i)

open Classical in
/-- `ψ_M(H, Y) = Σ_{P ∈ 𝒫(M)} ε_P(Λ) φ_P(Λ, H − Y_P)` on `E = 𝔞_M^G`, `S = 𝒫(M)`,
`c P` the basis `Δ_P^∨` (its coordinates are the `ϖ_α`): `ε_P(Λ) = (−1)^{#{α | Λ(α^∨) ≤ 0}}`,
`φ_P(Λ, ·)` the indicator of `ϖ_α > 0` where `Λ(α^∨) ≤ 0` and `ϖ_α ≤ 0` elsewhere.
`Λ` is the auxiliary point in general position.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered (equation 17.3), p. 94-95.
See more: arthur-intro-trace-formula, §17, p. 95, unnumbered.
Catalogue: nt-con-the-function-m-h-y. -/
def Module.Basis.orthogonalSetPsi {S E : Type*} [Fintype S] [AddCommGroup E] [Module ℝ E]
    {κ : S → Type*} [∀ p, Fintype (κ p)] (c : ∀ p, Module.Basis (κ p) ℝ E)
    (Λ : Module.Dual ℝ E) (Y : S → E) (H : E) : ℤ :=
  ∑ p, (-1) ^ (Finset.univ.filter fun α => Λ (c p α) ≤ 0).card *
    if ∀ α, (Λ (c p α) ≤ 0 ↔ 0 < (c p).coord α (H - Y p)) then 1 else 0
