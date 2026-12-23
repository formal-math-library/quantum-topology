import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Local

noncomputable section

open MeasureTheory
open scoped NNReal

namespace TraceFormula

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- (29.18) `a^{G,E}(γ) = Σ_{G' ∈ E_ell(G,V)} Σ_{δ'} ι(G, G') b^{G̃'}(δ') Δ_G(δ', γ)` if `G` is not
quasisplit, and `a^{G,E}(γ) = a^G(γ)` if it is (`qs`), for `E = E_ell(G, V)`, `ι = ι(G, ·)`,
`b G' = b^{G̃'}` on the basis `Δ((G̃'_V)^{Z̃'}, ζ̃'_V)` (`D G'`), `Δ G' γ = Δ_G(·, γ)`, `a = a^G`.
See more: clay-harmonic-analysis-trace-formula, (29.18), (29.19).
See more: clay-harmonic-analysis-trace-formula, (29.19).
See more: arthur-intro-trace-formula, §29, p. 227, equations (29.18)-(29.19).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 228).
Catalogue: nt-con-the-endoscopic-coefficient-ag-e-and-the-stable-coefficient-f,
nt-def-spectral-coefficients-a-g-e-and-b-g. -/
def globalEndoscopicCoefficient {𝔈 Γ : Type*} {D : 𝔈 → Type*} (qs : Prop) [Decidable qs]
    (E : Set 𝔈) (ι : 𝔈 → ℚ) (b : ∀ G', D G' → ℂ) (Δ : ∀ G', Γ → D G' →₀ ℂ) (a : Γ → ℂ)
    (γ : Γ) : ℂ :=
  if qs then a γ else ∑ᶠ G' ∈ E, (ι G' : ℂ) * (Δ G' γ).sum fun δ' c => b G' δ' * c

/-- (29.19), `G` quasisplit: `bG = b^G` on `Δ^E(G_V^Z, ζ_V)` satisfies, for every `γ`,
`Σ_δ b^G(δ) Δ_G(δ, γ) = a^G(γ) − Σ_{G' ∈ E^0_ell(G,V)} Σ_{δ'} ι(G, G') b^{G̃'}(δ') Δ_G(δ', γ)`,
`E^0_ell(G, V) = E − {G*}`; `ΔG γ = Δ_G(·, γ)`, other inputs as in `globalEndoscopicCoefficient`.
See more: clay-harmonic-analysis-trace-formula, (29.18), (29.19).
See more: clay-harmonic-analysis-trace-formula, (29.19).
See more: arthur-intro-trace-formula, §29, p. 227, equations (29.18)-(29.19).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 228).
Catalogue: nt-con-the-endoscopic-coefficient-ag-e-and-the-stable-coefficient-f,
nt-def-spectral-coefficients-a-g-e-and-b-g. -/
def IsGlobalStableCoefficient {𝔈 Γ DE : Type*} {D : 𝔈 → Type*} (E : Set 𝔈) (Gstar : 𝔈)
    (ι : 𝔈 → ℚ) (b : ∀ G', D G' → ℂ) (Δ : ∀ G', Γ → D G' →₀ ℂ) (ΔG : Γ → DE →₀ ℂ) (a : Γ → ℂ)
    (bG : DE → ℂ) : Prop :=
  ∀ γ, ((ΔG γ).sum fun δ c => bG δ * c) =
    a γ - ∑ᶠ G' ∈ E \ {Gstar}, (ι G' : ℂ) * (Δ G' γ).sum fun δ' c => b G' δ' * c

variable {𝔈 : Type*} {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')]

/-- (29.20), (29.22) `I^E(f) = Σ_{G' ∈ E_ell(G,V)} ι(G, G') Ŝ^{G̃'}(f')` if `G` is not quasisplit,
`I^E(f) = I(f)` if it is (`qs`): `S G'` the stable form on `SI(G̃', V, ζ̃')` (`SI G'`), `tr G'` the
transfer `f ↦ f'`, `I` the invariant form of (29.7) on `H = H(G, V, ζ)`.
See more: clay-harmonic-analysis-trace-formula, §29, equations (29.20)-(29.22).
See more: arthur-intro-trace-formula, §29, p. 229, equations (29.20)-(29.22).
Catalogue: nt-con-the-global-linear-forms-i-e-f-and-s-g-f. -/
def globalEndoscopicLinearForm (qs : Prop) [Decidable qs] (E : Set 𝔈) (ι : 𝔈 → ℚ)
    (S : ∀ G', Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) :
    Module.Dual ℂ H :=
  endoscopicLinearForm qs E ι (fun G' => (S G').comp (tr G')) I

/-- (29.21) `S^G(f) = I(f) − Σ_{G' ∈ E^0_ell(G,V)} ι(G, G') Ŝ^{G̃'}(f')`, `G` quasisplit,
`E^0_ell(G, V) = E_ell(G, V) − {G*}`; inputs as in `globalEndoscopicLinearForm`.
See more: clay-harmonic-analysis-trace-formula, §29, equations (29.20)-(29.22).
See more: arthur-intro-trace-formula, §29, p. 229, equations (29.20)-(29.22).
Catalogue: nt-con-the-global-linear-forms-i-e-f-and-s-g-f. -/
def globalStableLinearForm (E : Set 𝔈) (Gstar : 𝔈) (ι : 𝔈 → ℚ)
    (S : ∀ G', Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) :
    Module.Dual ℂ H :=
  stableLinearForm (E \ {Gstar}) ι (fun G' => (S G').comp (tr G')) I

/-- (29.24) `I^E_t(f)`: (29.20), (29.22) for the `t`-th summand `I t = I_t` of (29.7) and the
`t`-th stable forms `S G' t = Ŝ^{G̃'}_t`, `t ≥ 0`.
See more: clay-harmonic-analysis-trace-formula, §29, equations (29.24(a)) and (29.24(b)).
Catalogue: nt-def-the-forms-i-t-e-f-s-t-g-f-and-the-t-decomposition-of-i-e-and. -/
def gradedEndoscopicLinearForm (qs : Prop) [Decidable qs] (E : Set 𝔈) (ι : 𝔈 → ℚ)
    (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G')
    (I : ℝ≥0 → Module.Dual ℂ H) (t : ℝ≥0) : Module.Dual ℂ H :=
  globalEndoscopicLinearForm qs E ι (fun G' => S G' t) tr (I t)

/-- (29.24) `S^G_t(f)`: (29.21) for the `t`-th summand `I t = I_t` of (29.7) and the `t`-th
stable forms `S G' t = Ŝ^{G̃'}_t`, `t ≥ 0`, `G` quasisplit.
See more: clay-harmonic-analysis-trace-formula, §29, equations (29.24(a)) and (29.24(b)).
Catalogue: nt-def-the-forms-i-t-e-f-s-t-g-f-and-the-t-decomposition-of-i-e-and. -/
def gradedStableLinearForm (E : Set 𝔈) (Gstar : 𝔈) (ι : 𝔈 → ℚ)
    (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G')
    (I : ℝ≥0 → Module.Dual ℂ H) (t : ℝ≥0) : Module.Dual ℂ H :=
  globalStableLinearForm E Gstar ι (fun G' => S G' t) tr (I t)

/-- (29.25) `I_{t,unit}(f) = ∫_{Π_t(G,V,ζ)} a^G(π) f_G(π) dπ`, for `dπ = μ`, `Pt = Π_t(G, V, ζ)`,
`a = a^G` and the characters `Θ π = (f ↦ f_G(π))`; `hΘ` is the absolute convergence.
See more: clay-harmonic-analysis-trace-formula, §29, equation (29.25).
See more: arthur-intro-trace-formula, §29, p. 230, equation (29.25).
Catalogue: nt-con-the-unitary-component-it-unit-f-and-its-endoscopic-stable-an. -/
def unitaryComponent {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (Pt : Set Y) (a : Y → ℂ)
    (Θ : Y → Module.Dual ℂ H) (hΘ : ∀ f, IntegrableOn (fun π => a π * Θ π f) Pt μ) :
    Module.Dual ℂ H where
  toFun f := ∫ π in Pt, a π * Θ π f ∂μ
  map_add' f g := by
    simp only [map_add, mul_add]
    exact integral_add (hΘ f) (hΘ g)
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext π
    rw [map_smul, smul_eq_mul]
    ring

end TraceFormula
