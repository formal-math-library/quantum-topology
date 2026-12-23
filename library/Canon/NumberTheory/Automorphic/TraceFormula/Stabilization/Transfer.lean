import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Local
import Mathlib.Algebra.DirectSum.Module

noncomputable section

open scoped DirectSum NNReal

namespace TraceFormula

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- `I(G, V, ζ) = I(G_V, ζ_V) ⧸ N ≅ I^E(G, V, ζ) = I^E(G_V, ζ_V) ⧸ e(N)`, induced by `e : a ↦ a^E`,
`N` the kernel of `I(G_V, ζ_V) → I(G_V^Z, ζ_V)`.
See more: arthur-intro-trace-formula, §29, p. 223, equation (29.9).
Catalogue: nt-con-quotient-isomorphism-i-g-v-i-e-g-v-and-the-associated-inclus. -/
def quotientEndoscopicEquiv {I IE : Type*} [AddCommGroup I] [Module ℂ I] [AddCommGroup IE]
    [Module ℂ IE] (e : I ≃ₗ[ℂ] IE) (N : Submodule ℂ I) :
    (I ⧸ N) ≃ₗ[ℂ] IE ⧸ N.map (e : I →ₗ[ℂ] IE) :=
  Submodule.Quotient.equiv N _ e rfl

/-- `I^E(G'_V, G_V, ζ_V)`: the `a' ∈ ∏_c SI c` over the choices `c` of auxiliary data for
`G'_V` (`SI c = SI(G̃'_V, ζ̃'_V)` for `c`) equivariant under change of choice,
`τ c d (a'_c) = a'_d`.
See more: arthur-intro-trace-formula, §29, p. 223, prose.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 223), formula (29.9).
Catalogue: nt-def-the-spaces-i-e-g-v-gv-v-and-i-e-gv-v. -/
def equivariantTransferSpace {C : Type*} {SI : C → Type*} [∀ c, AddCommGroup (SI c)]
    [∀ c, Module ℂ (SI c)] (τ : ∀ c d, SI c →ₗ[ℂ] SI d) : Submodule ℂ (∀ c, SI c) :=
  ⨅ c, ⨅ d, LinearMap.ker (τ c d ∘ₗ LinearMap.proj c - LinearMap.proj d)

/-- `I^E(G_V, ζ_V)`: the `a ∈ ⊕_{G'_V} I^E(G'_V, G_V, ζ_V)` compatible under restriction to common
Levi subgroups: `r₁ ℓ (a_{s ℓ}) = r₂ ℓ (a_{t ℓ})` for each common Levi `ℓ` of `s ℓ` and `t ℓ`.
See more: arthur-intro-trace-formula, §29, p. 223, prose.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 223), formula (29.9).
Catalogue: nt-def-the-spaces-i-e-g-v-gv-v-and-i-e-gv-v. -/
def endoscopicImageSpace {𝔈 Λ : Type*} {IE : 𝔈 → Type*} [∀ G', AddCommGroup (IE G')]
    [∀ G', Module ℂ (IE G')] {X : Λ → Type*} [∀ ℓ, AddCommGroup (X ℓ)] [∀ ℓ, Module ℂ (X ℓ)]
    (s t : Λ → 𝔈) (r₁ : ∀ ℓ, IE (s ℓ) →ₗ[ℂ] X ℓ) (r₂ : ∀ ℓ, IE (t ℓ) →ₗ[ℂ] X ℓ) :
    Submodule ℂ (⨁ G', IE G') :=
  ⨅ ℓ, LinearMap.ker (r₁ ℓ ∘ₗ DirectSum.component ℂ 𝔈 IE (s ℓ) -
    r₂ ℓ ∘ₗ DirectSum.component ℂ 𝔈 IE (t ℓ))

/-- (29.10) `Δ_G(δ', γ)`, `f'(δ') = Σ_{γ ∈ Γ(G_V^Z, ζ_V)} Δ_G(δ', γ) f_G(γ)`: for `δ' ∈ SD ≤ SI^*`
the distribution `f ↦ δ'(tr f)` lies in `D = D(G_V^Z, ζ_V) ≤ H^*` (`hD`); `Δ_G(δ', ·)` is its
coordinate vector in the basis `b = Γ(G_V^Z, ζ_V)`, linear in `δ'`.
See more: arthur-intro-trace-formula, §29, p. 223, equation (29.10).
See more: clay-harmonic-analysis-trace-formula, (29.10).
Catalogue: nt-con-distributional-transfer-coefficients-g. -/
def distributionalTransferCoefficient {SI Γ : Type*} [AddCommGroup SI] [Module ℂ SI]
    (tr : H →ₗ[ℂ] SI) (SD : Submodule ℂ (Module.Dual ℂ SI)) (D : Submodule ℂ (Module.Dual ℂ H))
    (hD : ∀ δ : SD, tr.dualMap δ ∈ D) (b : Module.Basis Γ ℂ D) : SD →ₗ[ℂ] Γ →₀ ℂ :=
  b.repr.toLinearMap ∘ₗ (tr.dualMap ∘ₗ SD.subtype).codRestrict D hD

/-- `D^E`: the image of the stable distributions `SD ≤ P^*` (`P = ∏ SI`, or `⊕ I^E(G'_V, …)`) under
restriction along `ι : I^E → P`; `SD → D^E` is onto (`LinearMap.submoduleMap`).
See more: arthur-intro-trace-formula, §29, pp. 223-224, prose and unnumbered display.
Catalogue: nt-con-dual-surjective-mappings-of-distribution-spaces-and-the-well,
nt-con-spectral-analogues-of-the-geometric-distribution-spaces. -/
def endoscopicDistributions {IE P : Type*} [AddCommGroup IE] [Module ℂ IE] [AddCommGroup P]
    [Module ℂ P] (ι : IE →ₗ[ℂ] P) (SD : Submodule ℂ (Module.Dual ℂ P)) :
    Submodule ℂ (Module.Dual ℂ IE) :=
  Submodule.map ι.dualMap SD

/-- The bases `bE = Δ^E(G_V^Z, ζ_V)` of `D^E` (`Φ^E` of `F^E`) allowed: the `i` with `bE i ∈ SD`
span `SD = SD(G_V^Z, ζ_V)` (so `Δ^E ∩ SD` is a basis of it), and if `G` is quasisplit (`qs`)
they are the isomorphic image of the basis `bs = Δ*((G*_V)^{Z*}, ζ*_V)` under
`ιs : SD((G*_V)^{Z*}, ζ*_V) → D^E`: `ιs ∘ bs` is injective with range `Δ^E ∩ SD`.
See more: arthur-intro-trace-formula, §29, pp. 226-227, prose.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 226-227).
Catalogue: nt-con-chosen-bases-of-the-geometric-distribution-spaces-compatible,
nt-con-basis-e-gz-v-v-and-the-spectral-coefficients-ag-e-bg. -/
def IsStabilityCompatibleBasis {ΔE Δs DE Ds : Type*} [AddCommGroup DE] [Module ℂ DE]
    [AddCommGroup Ds] [Module ℂ Ds] (SD : Submodule ℂ DE) (bE : Module.Basis ΔE ℂ DE) (qs : Prop)
    (ιs : Ds →ₗ[ℂ] DE) (bs : Module.Basis Δs ℂ Ds) : Prop :=
  Submodule.span ℂ (bE '' {i | bE i ∈ SD}) = SD ∧
    (qs → Function.Injective (ιs ∘ bs) ∧ Set.range (ιs ∘ bs) = bE '' {i | bE i ∈ SD})

/-- `r^{G'_v}_{M_v}(ℓ') = Σ_k Δ_{M_v}(ℓ', k) r^{G_v}_{M_v}(k)`,
`r^{G_v}_{M_v}(k) = J_{M_v}(k, 1_{K_v})` the unramified weighted orbital integral at `k`, with
quotient data `μ k` on `G_{v,k}\G_v` (`A k = G_{v,k}`) and Weyl discriminant `D k`.
See more: arthur-intro-trace-formula, §29, pp. 225-226, unnumbered displays.
Catalogue: nt-con-unramified-local-weighted-orbital-integral-r-gv-mv-and-its-e. -/
def unramifiedEndoscopicOrbitalIntegral {G : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [BorelSpace G] {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (L : Set ι) (Mₗ K : Subgroup G) (U : Set ι → Subgroup G)
    (Hc : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : G → Subgroup G}
    (μ : ∀ k, MeasureTheory.QuotientHaarData G (A k)) (D : G → ℝ) {K' : Type*} (Δ : K' → G →₀ ℂ)
    (ℓ : K') : ℂ :=
  weightedOrbitalTransfer Δ
    (fun k => MeasureTheory.QuotientHaarData.unramifiedWeightedOrbitalIntegral
      P L Mₗ K U Hc e (μ k) (D k) k) ℓ

/-- (29.15) by inversion: `I^E_M(γ, f) = I^E_M(T⁻¹γ, f)` for `γ ∈ D = D(M_V^Z, ζ_V)`,
`IE δ = I^E_M(δ, ·)` on `D^E(M_V^Z, ζ_V)` and `T : D^E(M_V^Z, ζ_V) ≅ D`,
`δ ↦ Σ_γ Δ_M(δ, γ) γ`; bilinear in `(γ, f)`.
See more: arthur-intro-trace-formula, §29, p. 225, equation (29.15).
See more: clay-harmonic-analysis-trace-formula, (29.15).
Catalogue: nt-con-the-bilinear-form-im-e-f-by-inversion. -/
def endoscopicInvariantDistribution {DE D : Type*} [AddCommGroup DE] [Module ℂ DE]
    [AddCommGroup D] [Module ℂ D] (T : DE ≃ₗ[ℂ] D) (IE : DE →ₗ[ℂ] Module.Dual ℂ H) :
    D →ₗ[ℂ] Module.Dual ℂ H :=
  IE ∘ₗ T.symm.toLinearMap

/-- `F(G_V^Z, ζ_V)`: the span in `H^*` of the irreducible characters `Θ t π = (f ↦ f_G(π))`,
`π ∈ Π(G_V^Z, ζ_V) = ⊔_{t ≥ 0} Π_t(G_V^Z, ζ_V)`; its basis is `Module.Basis.span`.
See more: arthur-intro-trace-formula, §29, pp. 227-228, prose.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 227).
Catalogue: nt-con-spectral-analogues-of-the-geometric-distribution-spaces. -/
abbrev spectralDistributions {Pt : ℝ≥0 → Type*} (Θ : ∀ t, Pt t → Module.Dual ℂ H) :
    Submodule ℂ (Module.Dual ℂ H) :=
  Submodule.span ℂ (Set.range fun π : Σ t, Pt t => Θ π.1 π.2)

/-- `Φ_t`: the parameters `φ` whose image `μ φ` has norm `t`
(`Φ = ⊔_{t ≥ 0} Φ_t`); `Φ((G̃'_V)^{Z̃'}, ζ̃'_V)` is `Basis.piTensorProduct` of the local bases.
See more: arthur-intro-trace-formula, §29, p. 228, prose.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 228).
Catalogue: nt-con-langlands-parameter. -/
def parameterLevel {Φ X : Type*} [SeminormedAddCommGroup X] (μ : Φ → X) (t : ℝ≥0) : Set Φ :=
  {φ | ‖μ φ‖₊ = t}

/-- `Δ(φ', π)`, `f'(φ') = Σ_{π ∈ Π(G_V^Z, ζ_V)} Δ(φ', π) f_G(π)` for `φ' ∈ SF`: the coordinates of
`f ↦ φ'(tr f)` in the basis of characters `Θ` (linearly independent, `hΘ`) of
`F(G_V^Z, ζ_V) = spectralDistributions Θ`.
See more: arthur-intro-trace-formula, §29, p. 228, prose and unnumbered display.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 228).
Catalogue: nt-con-spectral-transfer-coefficients. -/
def spectralTransferCoefficient {SI : Type*} [AddCommGroup SI] [Module ℂ SI] {Pt : ℝ≥0 → Type*}
    (tr : H →ₗ[ℂ] SI) (SF : Submodule ℂ (Module.Dual ℂ SI)) (Θ : ∀ t, Pt t → Module.Dual ℂ H)
    (hΘ : LinearIndependent ℂ fun π : Σ t, Pt t => Θ π.1 π.2)
    (hF : ∀ φ : SF, tr.dualMap φ ∈ Submodule.span ℂ (Set.range fun π : Σ t, Pt t => Θ π.1 π.2)) :
    SF →ₗ[ℂ] (Σ t, Pt t) →₀ ℂ :=
  distributionalTransferCoefficient tr SF _ hF (Module.Basis.span hΘ)

/-- `Φ^E(G_V^Z, ζ_V)` is a set of classes in `⊔_{G'} Φ((G̃'_V)^{Z̃'}, ζ̃'_V)`: each `bE i` is the
image under `p G' : SF((G̃'_V)^{Z̃'}, ζ̃'_V) → F^E` of a basis vector `b G' φ`.
See more: arthur-intro-trace-formula, §29, pp. 228-229, prose.
Catalogue: nt-con-basis-e-gz-v-v-and-the-spectral-coefficients-ag-e-bg. -/
def IsParameterClassBasis {𝔈 ΦE FE : Type*} [AddCommGroup FE] [Module ℂ FE] {SF Φ : 𝔈 → Type*}
    [∀ G', AddCommGroup (SF G')] [∀ G', Module ℂ (SF G')] (p : ∀ G', SF G' →ₗ[ℂ] FE)
    (b : ∀ G', Module.Basis (Φ G') ℂ (SF G')) (bE : Module.Basis ΦE ℂ FE) : Prop :=
  ∀ i, ∃ G' φ, p G' (b G' φ) = bE i

/-- `Φ^E_t(G, V, ζ)` (`Π^E_t(G, V, ζ)`): the `φ` at level `t` of `‖μ‖` with `a(φ) ≠ 0`, for
`a = b^G` (`a^{G,E}`); likewise `Γ_E(G, V, ζ) = supp a^{G,E}`, `Δ_E(G, V, ζ) = supp b^G`.
See more: arthur-intro-trace-formula, equations (29.26)(a,b) and (29.27)(a,b), §29, unnumbered,
p. 231.
Catalogue: nt-con-endoscopic-stable-discrete-support-sets-e-e-e-t-and-the-resu. -/
def unitarySupport {Φ X : Type*} [SeminormedAddCommGroup X] (a : Φ → ℂ) (μ : Φ → X) (t : ℝ≥0) :
    Set Φ :=
  Function.support a ∩ parameterLevel μ t

/-- `I(f) = Σ_π a(π) Θ π f` for every `f`, the sum finite for each `f`: `I_{t,disc}` with
`a = a^G_disc` on `Π_{t,disc}(G)` (also `I^E_orb`, `S^G_orb` with `a^{G,E}`, `b^G`).
See more: arthur-intro-trace-formula, §29, unnumbered, p. 233, analogues of (29.20)-(29.22).
Catalogue: nt-con-inductive-definition-of-i-t-disc-e-f-and-s-t-disc-g-f. -/
def HasCharacterExpansion {Rep : Type*} (I : Module.Dual ℂ H) (Θ : Rep → Module.Dual ℂ H)
    (a : Rep → ℂ) : Prop :=
  ∀ f, (Function.support fun π => a π * Θ π f).Finite ∧ I f = ∑ᶠ π, a π * Θ π f

end TraceFormula
