import Canon.NumberTheory.Automorphic.TraceFormula.ArchimedeanPaleyWiener
import Canon.NumberTheory.Automorphic.TraceFormula.WeightedCharacter

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TraceFormula

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  [MeasurableSpace F] {S : Type*} [Fintype S] {κ : S → Type*} [∀ p, Fintype (κ p)]

/-- Arthur's weight function `v_M(x) = lim_{λ → 0} Σ_{P ∈ 𝒫(M)} v_P(λ,x) θ_P(λ)⁻¹`, for the
`(G,M)`-family `v_P(λ,x) = e^{-λ(H_P(x))}` (`weightFamily`, `H_P = harishChandraMap Mₗ (U P) K H`),
`x ∈ G(F_v)` or `G(𝔸)`: it measures the polytope in `𝔞_M^G` with corners `-H_P(x)`.
See more: arthur-intro-trace-formula, §18, p. 102, prose.
Catalogue: nt-con-arthur-s-weight-function. -/
def weightFunction (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) {G : Type*} [Group G]
    (Mₗ K : Subgroup G) (U : S → Subgroup G) (H : Mₗ →* Multiplicative E) (x : G) : ℂ :=
  gmFamilyValue μ j Δ (weightFamily Mₗ K U H x) 0

/-- The weighted orbital integral `J_M(γ,f) = |D(γ)|^{1/2} ∫_{G_γ(F_S)\G(F_S)} f(x⁻¹γx) v_M(x) dx`
for `γ ∈ M(F_S)` with `G_γ = M_γ`, `dx` quotient Haar data, `D(γ) = Π_{v ∈ V} |D^G(γ_v)|_v`
(`absv v = |·|_v`, `ρ v` the adjoint action of `G(F_S)` on `𝔤(F_v)`).
See more: arthur-intro-trace-formula, equation (18.3), p. 104.
Catalogue: nt-def-weighted-orbital-integral. -/
def weightedOrbitalIntegral (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) {G : Type*}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] (Mₗ K : Subgroup G)
    (U : S → Subgroup G) (H : Mₗ →* Multiplicative E) {Gγ : Subgroup G} (dx : QuotientHaarData G Gγ)
    {ι : Type*} (V : Finset ι) {k 𝔤 : ι → Type*} [∀ v, Field (k v)] [∀ v, AddCommGroup (𝔤 v)]
    [∀ v, Module (k v) (𝔤 v)] [∀ v, FiniteDimensional (k v) (𝔤 v)] (absv : ∀ v, k v →*₀ NNReal)
    (ρ : ∀ v, Representation (k v) G (𝔤 v)) (γ : G) (f : G → ℂ) : ℂ :=
  ((Representation.normWeylDiscriminant V absv ρ fun _ => γ) ^ (1 / 2 : ℝ) : ℝ) *
    leviWeightedOrbitalIntegral μ j Δ Mₗ K U H dx γ f

/-- The global normalised intertwining operator `R_{Q|P}(λ) : H_P → H_Q`: on each `H_{P,π}` (the
image of the orthogonal projection `E π`) it is `r_{Q|P}(π_λ)⁻¹ M_{Q|P}(λ)` (`r π`, `M`), so
`R_{Q|P}(λ) v = Σ_π r_{Q|P}(π_λ)⁻¹ M_{Q|P}(λ)(E_π v)`.
See more: arthur-intro-trace-formula, §21, p. 136, unnumbered, equations (21.13)-(21.15).
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 136.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 136, equations (21.15).
Catalogue: nt-con-normalized-intertwining-operators. -/
def normalizedIntertwining {D V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : V →L[ℂ] W) (E : D → V →L[ℂ] V) (r : D → ℂ)
    (v : V) : W :=
  ∑' π, (r π)⁻¹ • M (E π v)

/-- A linear form `T` on `H(G)` is invariant: `T(h * f) = T(f * h)` for all `h, f ∈ H(G)`, with
`(h * f)(x) = ∫_G h(y) f(y⁻¹x) dy` (`L_h f = h * f`, `R_h f = f * h`).
See more: arthur-intro-trace-formula, §22, unnumbered, p. 142.
See more: clay-harmonic-analysis-trace-formula, §22, p.142, unnumbered (introducing invariance).
Catalogue: nt-def-invariant-distribution-2. -/
def IsConvolutionInvariant {G : Type*} [Group G] [MeasurableSpace G] (dy : Measure G)
    {H : Submodule ℂ (G → ℂ)} (T : Module.Dual ℂ H) : Prop :=
  ∀ h f a c : H, (∀ x, (a : G → ℂ) x = ∫ y, (h : G → ℂ) y * (f : G → ℂ) (y⁻¹ * x) ∂dy) →
    (∀ x, (c : G → ℂ) x = ∫ y, (f : G → ℂ) y * (h : G → ℂ) (y⁻¹ * x) ∂dy) → T a = T c

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {ι : Type*}

/-- `J_M(π_λ,f) = tr(R_M(π_λ,P) I_P(π_λ,f))`: `R_M(π_λ,P)` is the value at `Λ = 0` of the
`(G,M)`-family `R_Q(Λ,π_λ,P) = R_{Q|P}(π_λ)⁻¹ R_{Q|P}(π_{λ+Λ})` (`R`, `Λ ↦ iΛ = emb`) of operators
on the space `V₀ = H_P^0(π)` of `K`-finite vectors of `V = H_P(π)`. The limit is taken vector by
vector: in general `R_M(π_λ,P)` is unbounded, so that there is none for the operator norm.
`I_P(π_λ,f) = ∫ f(x) ρ(x) dx`, for the induced `ρ = I_P(π_λ)`, has its values in `V₀` when `f` lies
in the Hecke algebra; `hf` asks this on the Hilbert basis `b`, along which the trace is taken.
See more: arthur-intro-trace-formula, equations (22.3)-(22.4), §22, p. 139-140.
See more: clay-harmonic-analysis-trace-formula, §22, eqs. (22.3)-(22.4).
Catalogue: nt-con-arthur-s-weighted-character. -/
def weightedCharacter (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) {X : Type*}
    [AddCommGroup X] (emb : (E →L[ℝ] ℝ) →+ X) {V₀ : Submodule ℂ V}
    (R : S → X → (V₀ →ₗ[ℂ] V₀)ˣ) (lam : X) (ρ : G →* (V →L[ℂ] V)) (dx : Measure G)
    (b : HilbertBasis ι ℂ V) (f : G → ℂ)
    (hf : ∀ i, Representation.integratedOperator ρ dx f (b i) ∈ V₀) : ℂ :=
  ∑' i, ⟪b i, gmFamilyValue μ j Δ
    (fun q Λ => (normalizedIntertwiningFamily R lam q (emb Λ) ⟨_, hf i⟩ : V)) 0⟫_ℂ

/-- `J_M(π,f) = ∫_{i𝔞_M^*} J_M(π_λ,f) dλ`, `λ = iν`, `ρ ν = I_P(π_{iν})`, `dν` on `𝔞_M^*`.
See more: arthur-intro-trace-formula, equations (22.3)-(22.4), §22, p. 139-140.
See more: clay-harmonic-analysis-trace-formula, §22, eqs. (22.3)-(22.4).
Catalogue: nt-con-arthur-s-weighted-character. -/
def integratedWeightedCharacter (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    {V₀ : Submodule ℂ V} (R : S → (E →L[ℝ] ℝ) → (V₀ →ₗ[ℂ] V₀)ˣ) [MeasurableSpace (E →L[ℝ] ℝ)]
    (dν : Measure (E →L[ℝ] ℝ)) (ρ : (E →L[ℝ] ℝ) → G →* (V →L[ℂ] V)) (dx : Measure G)
    (b : HilbertBasis ι ℂ V) (f : G → ℂ)
    (hf : ∀ ν i, Representation.integratedOperator (ρ ν) dx f (b i) ∈ V₀) : ℂ :=
  ∫ ν, weightedCharacter μ j Δ (AddMonoidHom.id _) R ν (ρ ν) dx b f (hf ν) ∂dν

/-- The meromorphic function `λ ↦ J_M(π_λ,f^Z) = tr(R_M(π_λ,P) I_P(π_λ,f^Z))`, `f^Z` the
restriction of `f` to `G(F_S)_Z = {x | H_G(x) = Z}`, integrated against `μZ Z` on that fibre.
See more: arthur-intro-trace-formula, equation (23.1), p. 148.
See more: clay-harmonic-analysis-trace-formula, §23, eq. (23.1).
Catalogue: nt-con-the-meromorphic-function-j-m-f-z. -/
def fiberWeightedCharacter (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) {X : Type*}
    [AddCommGroup X] (emb : (E →L[ℝ] ℝ) →+ X) {V₀ : Submodule ℂ V}
    (R : S → X → (V₀ →ₗ[ℂ] V₀)ˣ) (lam : X) (ρ : G →* (V →L[ℂ] V)) {𝔞 : Type*} [AddCommGroup 𝔞]
    (μZ : 𝔞 → Measure G) (b : HilbertBasis ι ℂ V) (HG : G →* Multiplicative 𝔞) (f : G → ℂ) (Z : 𝔞)
    (hf : ∀ i, Representation.integratedOperator ρ (μZ Z) ({x | (HG x).toAdd = Z}.indicator f)
      (b i) ∈ V₀) : ℂ :=
  weightedCharacter μ j Δ emb R lam ρ (μZ Z) b ({x | (HG x).toAdd = Z}.indicator f) hf

/-- `J_M(π,X,f) = ∫ J_M(π_λ,f^Z) e^{-λ(X)} dλ` over the contour `λ = ε + iν`, `ν ∈ 𝔞_M^*` (`dν`,
on `i𝔞^*_{M,S}/i𝔞^*_{G,S}`), `J λ = J_M(π_λ,f^Z)` for `λ ∈ 𝔞^*_{M,ℂ}`; `ε = 0` when it is analytic
on `i𝔞_M^*`. `φ_M(f)(π,X) = J_M(π,X,f)` on `Π_temp(M(F_S)) × 𝔞_{M,S}`.
See more: arthur-intro-trace-formula, equation (23.2), p. 148.
See more: clay-harmonic-analysis-trace-formula, §23, eq. (23.2).
See more: clay-harmonic-analysis-trace-formula, §23, p.148, unnumbered (defining φ_M(f)).
Catalogue: nt-con-the-weighted-character-j-m-x-f-and-the-transform-m-f. -/
def weightedCharacterTransform {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    [MeasurableSpace (Module.Dual ℝ 𝔞)] (dν : Measure (Module.Dual ℝ 𝔞)) (J : (𝔞 →ₗ[ℝ] ℂ) → ℂ)
    (ε : Module.Dual ℝ 𝔞) (X : 𝔞) : ℂ :=
  ∫ ν, J (Complex.ofRealCLM.toLinearMap ∘ₗ ε + Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν)) *
    Complex.exp (-((ε X : ℂ) + Complex.I * ν X)) ∂dν

/-- `I(G(F_S))`: the image of `f ↦ f_G = (π ↦ Θ_π(f))`, `Θ_π(f) = tr π(f)` for `π ∈ Π_temp(G(F_S))`.
See more: arthur-intro-trace-formula, §23, unnumbered, pp. 145-146.
See more: clay-harmonic-analysis-trace-formula, §23, pp.145-146, unnumbered.
Catalogue: nt-con-the-space-of-invariant-tempered-characters-i-g-f-s. -/
def temperedCharacterSpace {Hk Pt : Type*} [AddCommGroup Hk] [Module ℂ Hk]
    (Θ : Pt → Module.Dual ℂ Hk) : Submodule ℂ (Pt → ℂ) :=
  LinearMap.range (LinearMap.pi Θ)

/-- The adelic forms `I_M(γ,f) = I_M(γ,f_S)` and `I_M(π,f) = I_M(π_S,0,f_S)` on `H(G) = H(G(𝔸)¹)`:
the local form `I` (`I_M(γ,·)` or `I_M(π_S,0,·)`) at the restriction `f_S = f ∘ ι` of `f` along
`ι : G(F_S)¹ → G(𝔸)¹`.
See more: arthur-intro-trace-formula, Theorem 23.2/23.3, Remark 7, p. 150.
See more: clay-harmonic-analysis-trace-formula, §23, Remark 7, p. 150.
Catalogue: nt-def-global-adelic-invariant-linear-forms-i-m-f-and-i-m-f-for-the. -/
def adelicInvariantForm {GS GA : Type*} [Group GS] [Group GA] (ι : GS →* GA)
    (I : (GS → ℂ) → ℂ) (f : GA → ℂ) : ℂ :=
  I fun x => f (ι x)

/-- `I(f) = J(f) - Σ_{L ∈ ℒ, L ≠ G} |W_0^L| |W_0^G|⁻¹ Î^L(φ_L(f))` (23.10): `w L = |W_0^L|`, the
forms `I^L` on `H(L)` supported on characters (`hI`), `Î^L` their invariant Fourier transforms
through `fL L = (f ↦ f_L)`, and `φ L = φ_L : H(G) → I(L(F_S))`.
See more: arthur-intro-trace-formula, equation (23.10).
See more: clay-harmonic-analysis-trace-formula, §23, equation (23.10), p. 151.
Catalogue: nt-def-inductive-definition-of-the-invariant-linear-form-i-f. -/
def inductiveInvariantForm {ℒ : Type*} [Fintype ℒ] [DecidableEq ℒ] (G₀ : ℒ) (w : ℒ → ℕ)
    {Hk : Type*} [AddCommGroup Hk] [Module ℂ Hk] {HL IL : ℒ → Type*} [∀ L, AddCommGroup (HL L)]
    [∀ L, Module ℂ (HL L)] [∀ L, AddCommGroup (IL L)] [∀ L, Module ℂ (IL L)]
    (J : Module.Dual ℂ Hk) (φ : ∀ L, Hk →ₗ[ℂ] IL L) (fL : ∀ L, HL L →ₗ[ℂ] IL L)
    (hfL : ∀ L, Function.Surjective (fL L)) (I : ∀ L, Module.Dual ℂ (HL L))
    (hI : ∀ L, LinearMap.ker (fL L) ≤ LinearMap.ker (I L)) : Module.Dual ℂ Hk :=
  J - ∑ L ∈ Finset.univ.erase G₀,
    ((w L : ℂ) / w G₀) • (invariantFourierTransform (fL L) (hfL L) (I L) (hI L)).comp (φ L)

/-- `I_t(f) = Σ_{M ∈ ℒ} |W_0^M| |W_0^G|⁻¹ ∫_{Π_t(M)} a^M(π) I_M(π,f) dπ`: `w M = |W_0^M|`,
`wG = |W_0^G|`, `Pt M t = Π_t(M)`, `a M = a^M`, `IM M π = I_M(π,f)`.
See more: arthur-intro-trace-formula, p. 152, prose (Remark 10).
See more: clay-harmonic-analysis-trace-formula, §23, Remark 10, p. 152.
Catalogue: nt-def-decomposition-of-i-f-by-multiplier-degree. -/
def multiplierDegreeComponent {ℒ : Type*} [Fintype ℒ] (w : ℒ → ℕ) (wG : ℕ) {P : ℒ → Type*}
    [∀ M, MeasurableSpace (P M)] (dπ : ∀ M, Measure (P M)) (Pt : ∀ M, ℝ → Set (P M))
    (a IM : ∀ M, P M → ℂ) (t : ℝ) : ℂ :=
  ∑ M, ((w M : ℂ) / wG) * ∫ π in Pt M t, a M π * IM M π ∂dπ M

end TraceFormula
