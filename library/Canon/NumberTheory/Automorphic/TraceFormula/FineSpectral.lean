import Canon.NumberTheory.Automorphic.TraceFormula.Coarse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace

noncomputable section

open MeasureTheory

namespace TraceFormula

/-- `Ψ^T_π(λ,f) = n_P⁻¹ tr(M^T_{P,χ}(λ) I_{P,χ,π}(λ,f))` (`n`, `MT`, `I`), on the finite-dimensional
space `V` of the `K`-types of `H_{P,χ,π}` carrying `I_{P,χ,π}(λ,f)`.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 117.
See more: arthur-intro-trace-formula, §20, p. 117, unnumbered.
Catalogue: nt-con-the-function-t-f. -/
def truncatedCharacter {X V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (n : ℕ+) (MT I : X → Module.End ℂ V) (ν : X) : ℂ :=
  ((n : ℕ) : ℂ)⁻¹ * LinearMap.trace ℂ V (MT ν * I ν)

/-- `ψ^T_π(H,f) = ∫_{i𝔞_P^*/i𝔞_G^*} Ψ^T_π(λ,f) e^{λ(H)} dλ`, `λ = iν` with `ν ∈ A` (`μ`), `H ∈ 𝔥₁`,
`λ(H) = i pair ν H`.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 121.
Catalogue: nt-con-the-function-t-h-f. -/
def truncatedCharacterTransform {A H : Type*} [AddCommGroup A] [Module ℝ A] [MeasurableSpace A]
    [AddCommGroup H] [Module ℝ H] (μ : Measure A) (pair : A →ₗ[ℝ] H →ₗ[ℝ] ℝ) (Ψ : A → ℂ) (h : H) :
    ℂ :=
  ∫ ν, Ψ ν * Complex.exp (Complex.I * pair ν h) ∂μ

/-- `ω^T(λ,λ',φ,φ') = Σ_Q Σ_s Σ_{s'} θ_Q(sλ + s'λ̄')⁻¹ e^{(sλ+s'λ̄')(T)} ⟨M(s,λ)φ, M(s',λ')φ'⟩`
(21.1): `Q ⊇ P₀`, `s ∈ W(𝔞_P,𝔞_Q)` (`W Q`), `s' ∈ W(𝔞_{P'},𝔞_Q)` (`W' Q`), `act Q s λ = sλ`,
`M Q s λ = M(s,λ) : H_P → H_Q`, `θ_Q = thetaPolynomial (μ Q) (Δ Q)`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 127.
See more: arthur-intro-trace-formula, p. 127, prose.
Catalogue: nt-not-the-function-omega-t-lambda-lambda-phi-phi. -/
def truncatedInnerProductApprox {𝔞 Q Λ Λ' HP HP' : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    [MeasurableSpace 𝔞] [Fintype Q] {κ W W' : Q → Type*} [∀ q, Fintype (κ q)]
    [∀ q, Fintype (W q)] [∀ q, Fintype (W' q)] {H : Q → Type*} [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [AddCommGroup HP] [Module ℂ HP] [AddCommGroup HP']
    [Module ℂ HP'] (μ : Q → Measure 𝔞) (Δ : ∀ q, κ q → 𝔞) (T : 𝔞)
    (act : ∀ q, W q → Λ → 𝔞 →ₗ[ℝ] ℂ) (act' : ∀ q, W' q → Λ' → 𝔞 →ₗ[ℝ] ℂ)
    (M : ∀ q, W q → Λ → HP →ₗ[ℂ] H q) (M' : ∀ q, W' q → Λ' → HP' →ₗ[ℂ] H q)
    (ν : Λ) (ν' : Λ') (φ : HP) (φ' : HP') : ℂ :=
  ∑ q, ∑ s, ∑ s', ((μ q).thetaPolynomial (Δ q)
      (act q s ν + (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ act' q s' ν'))⁻¹ *
    Complex.exp ((act q s ν + (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ act' q s' ν') T) *
      inner ℂ (M' q s' ν' φ') (M q s ν φ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type*}

/-- `M^T_Q(Λ,λ,P) = e^{Λ(Y_Q(T))} M_{Q|P}(λ)⁻¹ M_{Q|P}(λ+Λ) = c_Q(Λ,T) M_Q(Λ,λ,P)`, `Q ∈ 𝒫(M)`,
`Λ = iν'`, `Y q = Y_Q(T)`, `M q = M_{Q|P}` (`M_Q(Λ,λ,P)` is `normalizedIntertwiningFamily M`).
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, pp. 132-134.
See more: arthur-intro-trace-formula, §21, p. 132-133, unnumbered.
Catalogue: nt-con-the-g-m-families-m-q-p-and-m-q-t-p-built-from-the-global-int. -/
def truncatedIntertwiningFamily {A : Type*} [Ring A] [Algebra ℂ A] (Y : S → E)
    (M : S → (E →L[ℝ] ℝ) → Aˣ) (ν : E →L[ℝ] ℝ) (q : S) (Λ : E →L[ℝ] ℝ) : A :=
  Complex.exp (Complex.I * Λ (Y q)) • normalizedIntertwiningFamily M ν q Λ

/-- `M^T_L(λ,P) = lim_{Λ→0} Σ_{Q₁ ∈ 𝒫(L)} M^T_{Q₁}(Λ,λ,P) θ_{Q₁}(Λ)⁻¹` (`E = 𝔞_L`, `F = 𝔞_L^G`);
`M_L(λ,P)` is its value at `T = T_0`, i.e. for `Y Q₁ = (T_0)_L`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, pp. 132-134.
See more: arthur-intro-trace-formula, §21, p. 132-133, unnumbered.
Catalogue: nt-con-the-g-m-families-m-q-p-and-m-q-t-p-built-from-the-global-int. -/
def leviIntertwiningValue {F : Type*} [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
    {κ : S → Type*} (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) [Fintype S]
    [∀ p, Fintype (κ p)] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (Y : S → E)
    (M : S → (E →L[ℝ] ℝ) → Aˣ) (ν : E →L[ℝ] ℝ) : A :=
  gmFamilyValue μ j Δ (truncatedIntertwiningFamily Y M ν) 0

/-- `γ'` is (M,S)-equivalent to `γ` (`σ = ss γ`): some `δ ∈ M(F)` has `σ` as the semisimple part of
`δ⁻¹γ'δ`, and `σ⁻¹γ`, `σ⁻¹δ⁻¹γ'δ` are `M_σ(F_S)`-conjugate (`C σ`) in `M(F_S)` (`ι`).
See more: clay-harmonic-analysis-trace-formula, §22, eq. (22.1).
Catalogue: nt-not-notation-m-s-for-m-s-equivalence-classes. -/
def IsMSEquivalent {MF MS : Type*} [Group MF] [Group MS] (ι : MF →* MS) (ss : MF → MF)
    (C : MF → Subgroup MS) (γ γ' : MF) : Prop :=
  ∃ δ : MF, ss (δ⁻¹ * γ' * δ) = ss γ ∧
    ∃ c ∈ C (ss γ), c⁻¹ * ι ((ss γ)⁻¹ * γ) * c = ι ((ss γ)⁻¹ * (δ⁻¹ * γ' * δ))

/-- `Γ(M)_S = (M(F))_{M,S}`: the set of (M,S)-equivalence classes in `M(F)`, a quotient of the
set `Γ(M)` of conjugacy classes.
See more: clay-harmonic-analysis-trace-formula, §22, eq. (22.1).
Catalogue: nt-not-notation-m-s-for-m-s-equivalence-classes. -/
def msEquivalenceClasses {MF MS : Type*} [Group MF] [Group MS] (ι : MF →* MS) (ss : MF → MF)
    (C : MF → Subgroup MS) : Type _ :=
  Quot (IsMSEquivalent ι ss C)

/-- `I_{t,disc}(f) = Σ_{M ∈ 𝓛} |W_0^M||W_0^G|⁻¹ Σ_{s ∈ W(M)_reg} |det(s−1)_{𝔞_M^G}|⁻¹
tr(M_P(s,0) I_{P,t}(0,f))` (21.19): `s M w` is `w ∈ W(M)` on `𝔞_M^G`, `Ms M w = M_P(s,0)`,
`I M = I_{P,t}(0,f)` on the `K`-types `H M` of `H_{P,t}`, `P` with `M_P = M`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, equation (21.19), p. 138.
See more: arthur-intro-trace-formula, equation (21.19), §21, p. 138.
Catalogue: nt-con-the-t-discrete-part-i-t-disc-f-of-the-fine-spectral-expansio. -/
def discretePart {Lv : Type*} [Fintype Lv] {W A H : Lv → Type*} [∀ M, Fintype (W M)]
    [∀ M, AddCommGroup (A M)] [∀ M, Module ℝ (A M)] [∀ M, FiniteDimensional ℝ (A M)]
    [∀ M, AddCommGroup (H M)] [∀ M, Module ℂ (H M)] [∀ M, FiniteDimensional ℂ (H M)]
    (wM : Lv → ℕ+) (wG : ℕ+) (s : ∀ M, W M → Module.End ℝ (A M))
    (Ms : ∀ M, W M → Module.End ℂ (H M)) (I : ∀ M, Module.End ℂ (H M)) : ℂ :=
  ∑ M, ((wM M : ℕ) : ℂ) / ((wG : ℕ) : ℂ) *
    ∑ w ∈ Finset.univ.filter (fun w => LinearMap.det (s M w - 1) ≠ 0),
      ((|LinearMap.det (s M w - 1)| : ℝ) : ℂ)⁻¹ * LinearMap.trace ℂ (H M) (Ms M w * I M)

/-- The fine spectral expansion (Corollary 21.7) `Σ_{t ≥ 0} Σ_{M ∈ 𝓛} Σ_{L ∈ 𝓛(M)}
Σ_{s ∈ W^L(M)_reg} |W_0^M||W_0^G|⁻¹ |det(s−1)_{𝔞_M^L}|⁻¹ ∫_{i𝔞_L^*/i𝔞_G^*}
tr(M_L(λ,P) M_P(s,0) I_{P,t}(λ,f)) dλ`: `s M L w` is `w ∈ W^L(M)` on `𝔞_M^L`, `dν M L` on
`X M L = 𝔞_L^*/𝔞_G^*`, the operators on the `K`-types `H t M` of `H_{P,t}`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-def-fine-spectral-expansion-of-the-trace-formula. -/
def fineSpectralExpansion {Lv : Type*} [Fintype Lv] {Ls : Lv → Type*} [∀ M, Fintype (Ls M)]
    {W A X : ∀ M, Ls M → Type*} [∀ M L, Fintype (W M L)] [∀ M L, AddCommGroup (A M L)]
    [∀ M L, Module ℝ (A M L)] [∀ M L, FiniteDimensional ℝ (A M L)] [∀ M L, MeasurableSpace (X M L)]
    {H : NNReal → Lv → Type*} [∀ t M, AddCommGroup (H t M)] [∀ t M, Module ℂ (H t M)]
    [∀ t M, FiniteDimensional ℂ (H t M)] (wM : Lv → ℕ+) (wG : ℕ+)
    (s : ∀ M L, W M L → Module.End ℝ (A M L)) (dν : ∀ M L, Measure (X M L))
    (ML : ∀ t M L, X M L → Module.End ℂ (H t M)) (Ms : ∀ t M L, W M L → Module.End ℂ (H t M))
    (I : ∀ t M L, X M L → Module.End ℂ (H t M)) : ℂ :=
  ∑' t, ∑ M, ∑ L, ∑ w ∈ Finset.univ.filter (fun w => LinearMap.det (s M L w - 1) ≠ 0),
    ((wM M : ℕ) : ℂ) / ((wG : ℕ) : ℂ) * ((|LinearMap.det (s M L w - 1)| : ℝ) : ℂ)⁻¹ *
      ∫ ν, LinearMap.trace ℂ (H t M) (ML t M L ν * Ms t M L w * I t M L ν) ∂dν M L

end TraceFormula

namespace AutomorphicForm

/-- The operator `t : H_Q → H_{P₁}`, `(tφ)(x) = φ(w_t⁻¹ x)`, `w = w_t ∈ G(F)` representing
`t ∈ W(𝔞_P, 𝔞_{P₁})`, on functions on `G(𝔸)`.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 128.
Catalogue: nt-con-the-operator-t-h-q-h-p1. -/
def weylTranslate {G V : Type*} [Group G] [AddCommMonoid V] [Module ℂ V] (w : G) :
    (G → V) →ₗ[ℂ] G → V :=
  LinearMap.funLeft ℂ V (w⁻¹ * ·)

/-- `H_{P,t} = ⊕_{(χ,π) : ‖Im ν_χ‖ = t} H_{P,χ,π}` (Hilbert sum: the closure of the sum in
`H_P = V`), `Im ν_χ = Y` of `infinitesimalCharacterParts (a χ) (ν χ)`, where `a χ = 𝔞_{M₁}` for
`χ ∋ (M₁, π₁)`: `Im ν_χ` is determined only modulo `𝔞_{M₁}^*` (pp. 121, 138), so the subspace
projected away depends on the class.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
See more: arthur-intro-trace-formula, §21, p. 138, unnumbered.
Catalogue: nt-con-the-t-part-h-p-t-of-h-p-and-the-operator-i-p-t-f. -/
def tPartSubspace {V Ξ R h : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup h] [InnerProductSpace ℝ h] [CompleteSpace h] (a : Ξ → Submodule ℝ h)
    [∀ χ, (a χ).HasOrthogonalProjection] (ν : Ξ → h →L[ℝ] ℂ) (Hcp : Ξ → R → Submodule ℂ V)
    (t : ℝ) : Submodule ℂ V :=
  Submodule.topologicalClosure (⨆ (c : Ξ × R)
    (_ : ‖(AutomorphicRepresentation.infinitesimalCharacterParts (a c.1) (ν c.1)).2‖ = t),
      Hcp c.1 c.2)

end AutomorphicForm

namespace AutomorphicRepresentation

/-- `ν_χ = ν_{π₁}` for a spectral class `χ`, a `W_0`-orbit of pairs `(M₁, π₁)` (`P`), the
archimedean infinitesimal character `ν` being `W_0`-invariant (`hν`).
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-def-the-infinitesimal-character-of-a-spectral-class. -/
def spectralClassInfinitesimalCharacter {W P N : Type*} [Group W] [MulAction W P] (ν : P → N)
    (hν : ∀ (w : W) p, ν (w • p) = ν p) : MulAction.orbitRel.Quotient W P → N :=
  Quotient.lift ν (by rintro a b ⟨w, rfl⟩; simp only [hν])

end AutomorphicRepresentation
