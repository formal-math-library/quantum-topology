import Canon.NumberTheory.Automorphic.TraceFormula.UnramifiedSpectral

noncomputable section

open MeasureTheory

namespace TraceFormula

/-- The invariant distributions `I_M(γ, f)`, `γ ∈ D(M_V^Z, ζ_V)`, `f ∈ H(G, V, ζ)`, defined by
`J_M(γ, f) = Σ_{L ∈ ℒ(M)} Î^L_M(γ, φ_L(f))`: `I_M(γ, f) = J_M(γ, f) − Σ_{L ≠ G} Î^L_M(γ, φ_L(f))`,
for the extended weighted orbital integrals `J`, the maps `φ L = φ_L` and the forms `Ihat L`.
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
Catalogue: nt-con-invariant-distributions-im-f-for-the-geometric-expansion. -/
def invariantOrbitalDistribution {ℒ : Type*} [Fintype ℒ] [DecidableEq ℒ] {D H : Type*}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup H] [Module ℂ H] {IL : ℒ → Type*}
    [∀ L, AddCommGroup (IL L)] [∀ L, Module ℂ (IL L)] (G : ℒ) (J : D →ₗ[ℂ] Module.Dual ℂ H)
    (φ : ∀ L, H →ₗ[ℂ] IL L) (Ihat : ∀ L, D →ₗ[ℂ] Module.Dual ℂ (IL L)) :
    D →ₗ[ℂ] Module.Dual ℂ H :=
  J - ∑ L ∈ Finset.univ.erase G, (φ L).dualMap ∘ₗ Ihat L

/-- The identification of the completion `D̂(M_V^Z, ζ_V)`, the coefficient functions
`a = Σ_γ a(γ) γ` on the basis `Γ(M_V^Z, ζ_V)` (`b`), with the dual of `D(M_V^Z, ζ_V)`:
`a` is the linear form with `b γ ↦ a(γ)`.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-a-basis-mv-z-v-identifying-the-completion-d-mv-z-v-with-the. -/
def coefficientDualEquiv {ι D : Type*} [AddCommGroup D] [Module ℂ D] (b : Module.Basis ι ℂ D) :
    (ι → ℂ) ≃ₗ[ℂ] Module.Dual ℂ D :=
  Module.Basis.constr b ℂ

/-- `Γ_orb(M_V^Z, ζ_V) = Γ(M_V^Z, ζ_V) ∩ D_orb(M_V^Z, ζ_V)`: the indices of the basis vectors
lying in the orbital subspace `Dorb`.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-compressed-coefficient-function-a-ell-m-m-k. -/
def orbitalBasisIndex {ι D : Type*} [AddCommGroup D] [Module ℂ D] (b : Module.Basis ι ℂ D)
    (Dorb : Submodule ℂ D) : Set ι :=
  {i | b i ∈ Dorb}

/-- The compressed coefficient `a^M_ell(γ_M × k)`: the finite linear combination
`Σ_γ a^M(γ) c_γ(γ_M × k)` of the coefficients `a γ = a^M(γ)` of (23.11) over the
`(M, S)`-classes `γ ∈ Γ(M)^S`, `c_γ(γ_M × k)` the coordinate on the basis vector `γ_M × k` of the
image `e γ` of `γ` in `D(M_S, ζ_S)` (basis `bS`), so the `γ` mapping to `γ_M × k` contribute.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-compressed-coefficient-function-a-ell-m-m-k. -/
def compressedCoefficient {X ΓV κ DS : Type*} [AddCommGroup DS] [Module ℂ DS]
    (bS : Module.Basis (ΓV × κ) ℂ DS) (e : X → DS) (a : X → ℂ) (γM : ΓV) (k : κ) : ℂ :=
  ∑ᶠ γ, a γ * bS.repr (e γ) (γM, k)

/-- The projection `f ↦ f^ζ(x) = ∫_Z ζ(z) f(zx) dz` onto the `ζ⁻¹`-equivariant functions
(`f^ζ(zx) = ζ(z)⁻¹ f^ζ(x)` for invariant `dz`); `u^V_S` is its value on `f = 1_{K^V_S}`.
See more: arthur-intro-trace-formula, §29, eq. (29.2).
Catalogue: nt-con-the-unramified-weighted-orbital-integral-rm-g-k. -/
def centralProjection {G : Type*} [Group G] [MeasurableSpace G] {Z : Subgroup G}
    (ν : Measure Z) (ζ : Z →* ℂˣ) (f : G → ℂ) (x : G) : ℂ :=
  ∫ z, (ζ z : ℂ) * f (z * x) ∂ν

/-- The unramified weighted orbital integral `r_M^G(k) = J_M(k, u^V_S)`, for `k` (an element of
the invariant distributions `DS = D(M(F^V_S))`) the class of an element of `M(F^V_S)` meeting
`K = K^V_S`: the value of the extended weighted orbital integral `J = J_M : DS → 𝓗^*` at `k` and at
`u^V_S = centralProjection ν ζ 1_K ∈ 𝓗 = H(G^V_S, ζ^V_S)` (`hu`; `dz = ν` on `Z = Z^V_S`,
`ζ = ζ^V_S`).
See more: arthur-intro-trace-formula, §29, eq. (29.2).
Catalogue: nt-con-the-unramified-weighted-orbital-integral-rm-g-k. -/
def unramifiedGeometricFactor {G DS : Type*} [Group G] [MeasurableSpace G] [AddCommGroup DS]
    [Module ℂ DS] (K : Subgroup G) {Z : Subgroup G} (ν : Measure Z) (ζ : Z →* ℂˣ)
    (𝓗 : Submodule ℂ (G → ℂ)) (hu : centralProjection ν ζ ((K : Set G).indicator 1) ∈ 𝓗)
    (J : DS →ₗ[ℂ] Module.Dual ℂ 𝓗) (k : DS) : ℂ :=
  J k ⟨centralProjection ν ζ ((K : Set G).indicator 1), hu⟩

/-- The geometric coefficient `a^G(γ) = Σ_{M ∈ ℒ} |W_0^M| |W_0^G|⁻¹ Σ_k a^M_ell(γ_M × k) r_M^G(k)`
(29.3), `γ ∈ Γ(G_V, ζ_V)` (basis `bG`), `γ_M = Σ_δ ⟨γ, ind δ⟩ δ` the restriction adjoint to the
induction `ind M : D(M_V) → D(G_V)` (basis `bM M`), `aEll M δ k = a^M_ell(δ × k)`,
`r M k = r_M^G(k)`, `wM M = |W_0^M|`, `wG = |W_0^G|`.
See more: arthur-intro-trace-formula, §29, eq. (29.3).
Catalogue: nt-con-the-geometric-coefficient-ag. -/
def geometricClassCoefficient {ℒ ΓG DG : Type*} [Fintype ℒ] [AddCommGroup DG] [Module ℂ DG]
    {ΓM DM κ : ℒ → Type*} [∀ M, AddCommGroup (DM M)] [∀ M, Module ℂ (DM M)] (wM : ℒ → ℕ)
    (wG : ℕ) (bG : Module.Basis ΓG ℂ DG) (bM : ∀ M, Module.Basis (ΓM M) ℂ (DM M))
    (ind : ∀ M, DM M →ₗ[ℂ] DG) (aEll : ∀ M, ΓM M → κ M → ℂ) (r : ∀ M, κ M → ℂ) (γ : ΓG) : ℂ :=
  geometricCoefficient wM wG (fun M k => ∑ᶠ δ, bG.repr (ind M (bM M δ)) γ * aEll M δ k) r

/-- The summand `I_t(f)` of `I(f) = Σ_{t ≥ 0} I_t(f)`, `t` the norm of the archimedean
infinitesimal character: the invariant version
`I_t(f) = J_t(f) − Σ_{M ≠ G} |W_0^M| |W_0^G|⁻¹ Î^M_t(φ_M(f))` of the form `J t = J_t` of §21.
See more: arthur-intro-trace-formula, §29, eq. (29.4).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (eq. 29.4).
Catalogue: nt-con-decomposition-i-f-t-0-it-f-by-infinitesimal-character-norm. -/
def invariantSpectralSummand {ℒ : Type*} [Fintype ℒ] [DecidableEq ℒ] {H : Type*}
    [AddCommGroup H] [Module ℂ H] {IM : ℒ → Type*} [∀ M, AddCommGroup (IM M)]
    [∀ M, Module ℂ (IM M)] (G : ℒ) (wM : ℒ → ℕ) (J : Set.Ici (0 : ℝ) → Module.Dual ℂ H)
    (φ : ∀ M, H →ₗ[ℂ] IM M) (Ihat : ∀ M, Set.Ici (0 : ℝ) → Module.Dual ℂ (IM M))
    (t : Set.Ici (0 : ℝ)) : Module.Dual ℂ H :=
  invariantLinearForm G wM (J t) φ fun M => Ihat M t

end TraceFormula
