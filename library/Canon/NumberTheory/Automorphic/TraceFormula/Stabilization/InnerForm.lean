import Canon.NumberTheory.Automorphic.TraceFormula.InnerFormMatching

noncomputable section

open MeasureTheory

namespace TraceFormula

/-- `G_V^Z = {x ∈ G_V | H_G(x) ∈ image of a_Z → a_G}`, for `HG = H_G : G_V → a_G`, `aZ : a_Z → a_G`.
For `Z = 1` (`aZ = 0`) it is `G(F_V)¹ = ker H_G`.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-equivariant-setup-z-sram-g-gv-z-v. -/
def equivariantSubgroup {GV 𝔞G 𝔞Z : Type*} [Group GV] [AddCommGroup 𝔞G] [Module ℝ 𝔞G]
    [AddCommGroup 𝔞Z] [Module ℝ 𝔞Z] (HG : GV →* Multiplicative 𝔞G) (aZ : 𝔞Z →ₗ[ℝ] 𝔞G) :
    Subgroup GV :=
  Subgroup.comap HG (AddSubgroup.toSubgroup (LinearMap.range aZ).toAddSubgroup)

/-- `Sram(G, ζ)`: places where `G` (`ramG`, containing the archimedean places) or `Z` (`ramZ`)
ramifies, or where `ζ_v` is nontrivial on the maximal compact subgroup `KZ v` of `Z(F_v)`.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-equivariant-setup-z-sram-g-gv-z-v. -/
def equivariantRamifiedPlaces {V : Type*} {Zv : V → Type*} [∀ v, Group (Zv v)] (ramG ramZ : Set V)
    (KZ : ∀ v, Subgroup (Zv v)) (ζ : ∀ v, Zv v →* ℂˣ) : Set V :=
  ramG ∪ ramZ ∪ {v | ∃ z ∈ KZ v, ζ v z ≠ 1}

/-- `L²_disc(π_R, ζ_R)`: for `φ : G(𝔸) → ℂ`, `φ(z x) = ζ_R(z) φ(x)` for `z ∈ A = A_G(ℝ)⁰`, and
`φ|_{G(𝔸)¹} ∈ L` (`L = L²_disc(π_R, G(ℚ)\G(𝔸)¹/K₀)`, `G1 = G(𝔸)¹`).
See more: arthur-intro-trace-formula, equation (24.1), p. 157-158.
See more: clay-harmonic-analysis-trace-formula, §24, equation (24.1), p. 157.
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered (prose, p. 158).
Catalogue: nt-def-r-isotypical-discrete-spectrum-spaces-and-the-multiplicity-m. -/
def centralEquivariantSpace {GA : Type*} [Group GA] (A G1 : Subgroup GA) (ζ : A →* ℂˣ)
    (L : Submodule ℂ (G1 → ℂ)) : Submodule ℂ (GA → ℂ) where
  carrier := {φ | (∀ (z : A) x, φ (z * x) = ζ z * φ x) ∧ (fun x : G1 => φ x) ∈ L}
  zero_mem' := ⟨fun _ _ => by simp only [Pi.zero_apply, mul_zero], L.zero_mem⟩
  add_mem' := fun hφ hψ => ⟨fun z x => by
    simp only [Pi.add_apply, hφ.1 z x, hψ.1 z x, mul_add], L.add_mem hφ.2 hψ.2⟩
  smul_mem' := fun c _ hφ => ⟨fun z x => by
    simp only [Pi.smul_apply, hφ.1 z x, smul_eq_mul, mul_left_comm], L.smul_mem c hφ.2⟩

/-- `R_disc(π_R, h)`, right convolution by `h ∈ H(G(𝔸_fin), K₀)`:
`(R(h)φ)(x) = ∫_{G(𝔸_fin)} h(y) φ(x y) dy`, `ι : G(𝔸_fin) → G(𝔸)`, `μ = dy` a Haar measure.
See more: arthur-intro-trace-formula, p. 158, prose.
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered (prose, p. 158).
Catalogue: nt-def-the-hecke-operator-r-disc-r-h. -/
def rightConvolution {GA Gfin : Type*} [Group GA] [Group Gfin] [MeasurableSpace Gfin]
    (ι : Gfin →* GA) (μ : Measure Gfin) (h : Gfin → ℂ) (φ : GA → ℂ) (x : GA) : ℂ :=
  ∫ y, h y * φ (x * ι y) ∂μ

/-- `χ(M_γ) = (−1)^{q(M_γ)} vol(M̄_γ(ℚ)\M̄_γ(𝔸_fin)) w(M̄_γ)`, `q(M_γ) = d / 2`, `d` the (even)
dimension of `M_γ(ℝ)/K_{γ,ℝ} A_M(ℝ)⁰`; `vol` the `QuotientHaarData.covolume`, `w = w(M̄_γ)`.
See more: arthur-intro-trace-formula, equation (24.4), p. 160.
See more: clay-harmonic-analysis-trace-formula, equation (24.4), p. 160.
Catalogue: nt-def-the-global-factor-m. -/
def globalFactor (d : ℕ) (_hd : Even d) (vol : ℝ) (w : ℕ) : ℝ :=
  (-1) ^ (d / 2) * vol * w

/-- (25.8): `IE = I^E_M` satisfies `Î_{M*}(τ, X, f*) = Σ_π δ_M(τ, π) I^E_M(π, X, f) + Σ_{L ≠ M} J_L`
for all `τ, X, f`: `IStar τ X f = Î_{M*}(τ, X, f*)`, `δ τ = δ_M(τ, ·)`, `J L` the `L`-term
`Σ_π ∫ r^L_M(τ_λ, π_λ) I^E_L(π^L_λ, X_L, f) e^{−λ(X)} dλ`, `L ∈ L(M) = LM`, `Mlev = M`.
See more: arthur-intro-trace-formula, §25, eq. (25.8).
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered (formula (25.8)).
Catalogue: nt-def-inductively-defined-linear-form-i-e-m-x-f. -/
def IsInductiveLinearForm {T P 𝔞 H 𝓛 : Type*} [DecidableEq 𝓛] (Mlev : 𝓛) (LM : Finset 𝓛)
    (IStar : T → 𝔞 → H → ℂ) (δ : T → P →₀ ℂ) (J : 𝓛 → T → 𝔞 → H → ℂ) (IE : P → 𝔞 → H → ℂ) :
    Prop :=
  ∀ τ X f, IStar τ X f = ((δ τ).sum fun π c => c * IE π X f) + ∑ L ∈ LM.erase Mlev, J L τ X f

/-- `ε_M(f_v, γ_v) = I^E_M(γ_v, f_v) − I_M(γ_v, f_v)`.
See more: arthur-intro-trace-formula, §25, unnumbered, p. 175.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
Catalogue: nt-def-local-discrepancy-m-f-v-v. -/
def localDiscrepancy {Γ H : Type*} (IE I : Γ → H → ℂ) (γ : Γ) (f : H) : ℂ :=
  IE γ f - I γ f

open Classical in
/-- (22.2) `a^M(γ) = a^M(S, γ)` (`aS γ`) if some `M(𝔸^S)`-conjugate `m⁻¹ γ_s m` of `γ_s` (`γs γ`)
lies in `K = K_M^S`, and `0` otherwise.
See more: clay-harmonic-analysis-trace-formula, §22, eq. (22.2).
Catalogue: nt-def-modified-coefficient-a-m-on-m-s. -/
def modifiedCoefficient {Γ MS : Type*} [Group MS] (aS : Γ → ℂ) (γs : Γ → MS) (K : Subgroup MS)
    (γ : Γ) : ℂ :=
  if ∃ m : MS, m⁻¹ * γs γ * m ∈ K then aS γ else 0

/-- `ω(γ, f_v) = ∫_{N_v} ∫_{K_v} f_v(k⁻¹ n⁻¹ γ n k) dn dk`, `N_v = {n x}` with `dn` on `x`, `dk` the
Haar measure of `K_v` as a measure on `G_v`.
See more: jacquet-langlands-gl2, §16.1, unnumbered, p. 274.
Catalogue: nt-con-the-orbital-integral-factors-fv-1-fv-and-the-function-n. -/
def unipotentOrbitalIntegral {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    (dn : Measure X) (dk : Measure G) (n : X → G) (γ : G) (f : G → ℂ) : ℂ :=
  ∫ x, ∫ k, f (k⁻¹ * (n x)⁻¹ * γ * n x * k) ∂dk ∂dn

/-- `ω₁(γ, f_v) = ∫_{N_v} ∫_{K_v} f_v(k⁻¹ n⁻¹ γ n k) log λ(n) dn dk`, `lam = λ`
(`GL2Iwasawa.bruhatFactor`); other inputs as in `unipotentOrbitalIntegral`.
See more: jacquet-langlands-gl2, §16.1, unnumbered, p. 274.
Catalogue: nt-con-the-orbital-integral-factors-fv-1-fv-and-the-function-n. -/
def logUnipotentOrbitalIntegral {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    (dn : Measure X) (dk : Measure G) (n : X → G) (lam : X → ℝ) (γ : G) (f : G → ℂ) : ℂ :=
  ∫ x, ∫ k, f (k⁻¹ * (n x)⁻¹ * γ * n x * k) * (Real.log (lam x) : ℂ) ∂dk ∂dn

/-- (27.1) `I_reg,ell(f) = Σ_{γ ∈ Γ_reg,ell(G)} a^G(γ) f_G(γ)`, `Γre = Γ_reg,ell(G)`
(`stronglyRegularEllipticClasses`), `a = a^G`, `fG = f_G`.
See more: arthur-intro-trace-formula, (27.1), §27, p. 194.
See more: clay-harmonic-analysis-trace-formula, (27.1).
Catalogue: nt-con-the-regular-elliptic-part-i-reg-ell-f-of-the-invariant-trace. -/
def regularEllipticPart {Γ : Type*} (Γre : Set Γ) (a fG : Γ → ℂ) : ℂ :=
  ∑ᶠ γ ∈ Γre, a γ * fG γ

/-- (27.13): the stable forms `S G' = Ŝ^{G'}_*` on `SI(G')` are stable components of `I = I_*`:
`I_*(f) = Σ_{G' ∈ E_ell(G)} ι(G, G') Ŝ'_*(f')` for all `f`, `E = E_ell(G)`, `tr G' = (f ↦ f')`.
See more: arthur-intro-trace-formula, equation (27.13), p. 204.
See more: clay-harmonic-analysis-trace-formula, Formula (27.13).
Catalogue: nt-con-stable-component-s-of-a-term-i-in-the-invariant-trace-formul. -/
def IsStableComponent {𝔈 H : Type*} [AddCommGroup H] [Module ℂ H] {SI : 𝔈 → Type*}
    [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (E : Set 𝔈) (ι : 𝔈 → ℚ)
    (S : ∀ G', Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) : Prop :=
  ∀ f, I f = ∑ᶠ G' ∈ E, (ι G' : ℂ) * S G' (tr G' f)

end TraceFormula

namespace Representation

variable {H V W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [ContinuousConstSMul ℂ W]

/-- The `π`-isotypic component of `ρ` (`L²_disc(π_R, G(ℚ)\G(𝔸)¹/K₀)` for `π = π_R|G(ℝ)¹`): the
closure of the span of the images of all continuous intertwiners `T : π → ρ`.
See more: arthur-intro-trace-formula, equation (24.1), p. 157-158.
See more: clay-harmonic-analysis-trace-formula, §24, equation (24.1), p. 157.
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered (prose, p. 158).
Catalogue: nt-def-r-isotypical-discrete-spectrum-spaces-and-the-multiplicity-m. -/
def continuousIsotypicComponent (π : Representation ℂ H V) (ρ : Representation ℂ H W) :
    Submodule ℂ W :=
  (⨆ T : {T : V →L[ℂ] W // ∀ h v, T (π h v) = ρ h (T v)},
    LinearMap.range (T.1 : V →ₗ[ℂ] W)).topologicalClosure

end Representation

namespace Endoscopy

/-- `f'` is a Langlands–Shelstad transfer of `f`: `SO f' δ' = Σ_γ Δ(δ', γ) f_G(γ)` for every
`G`-regular stable class `δ' ∈ reg` of `G'`, with `O f = f_G`, `SO f' = f'^{G'}`, `Δ` the
transfer factors.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered.
Catalogue: nt-con-endoscopic-transfer-of-test-functions. -/
def IsEndoscopicTransfer {H H' Γ Δ' : Type*} (reg : Set Δ') (Δ : Δ' → Γ →₀ ℂ) (O : H → Γ → ℂ)
    (SO : H' → Δ' → ℂ) (f : H) (f' : H') : Prop :=
  ∀ δ' ∈ reg, SO f' δ' = (Δ δ').sum fun γ c => c * O f γ

end Endoscopy
