import Canon.NumberTheory.Automorphic.TraceFormula.GMFamily
import Canon.NumberTheory.Automorphic.TraceFormula.Eisenstein

noncomputable section

open MeasureTheory

namespace TraceFormula

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {S : Type*} {κ : S → Type*}

/-- `P₁ ⊂ P`: every `ν` in the open dual chamber of `P` (`ν(α^∨) > 0`, `α^∨ ∈ ΔQ`, coroots in
`𝔞_M^G` via `j`) has `ν ∘ pr` in the closed dual chamber of `P₁` (coroots `ΔP` in `𝔞_{M₁}^G`),
`pr : 𝔞_{M₁} → 𝔞_M`.
See more: arthur-intro-trace-formula, §17, p. 99, unnumbered.
See more: arthur-intro-trace-formula, §17, p. 97, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 97.
Catalogue: nt-con-a-g-m-family-induced-from-a-g-m1-family,
nt-con-restriction-of-a-g-m-family-to-a-g-l-family,
nt-con-restriction-of-a-g-m-family-to-an-mq-m-family. -/
def IsSubparabolic {E₁ F₁ κQ κP : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [AddCommGroup F₁] [Module ℝ F₁] (j : F →ₗ[ℝ] E) (ΔQ : κQ → F) (pr : E₁ →L[ℝ] E)
    (j₁ : F₁ →ₗ[ℝ] E₁) (ΔP : κP → F₁) : Prop :=
  ∀ ν : E →L[ℝ] ℝ, (∀ α, 0 < ν (j (ΔQ α))) → ∀ β, 0 ≤ ν (pr (j₁ (ΔP β)))

/-- The `(G,M)`-family `c_P(λ) = c_{P₁}(λ)`, `P ∈ 𝒫(M)`, `λ ∈ i𝔞_M^* ⊆ i𝔞_{M₁}^*` (`ν ↦ ν ∘ pr`),
of a `(G,M₁)`-family `c`, `M₁ ⊆ M`, with `σ P = P₁ ⊂ P`; for `M₁ = M`, `M = L ∈ ℒ(M)` it is the
restriction `c_Q(λ) = c_P(λ)`, `P ⊂ Q ∈ 𝒫(L)`, `λ ∈ i𝔞_L^*`.
See more: arthur-intro-trace-formula, §17, p. 99, unnumbered.
See more: arthur-intro-trace-formula, §17, p. 97, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 97.
Catalogue: nt-con-a-g-m-family-induced-from-a-g-m1-family,
nt-con-restriction-of-a-g-m-family-to-a-g-l-family. -/
def restrictGMFamily {E₁ F₁ S₁ : Type*} {κ₁ : S₁ → Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    (pr : E₁ →L[ℝ] E) (j₁ : F₁ →ₗ[ℝ] E₁) (Δ₁ : ∀ p, κ₁ p → F₁) {V : Type*}
    (c : S₁ → (E₁ →L[ℝ] ℝ) → V)
    (σ : ∀ q : S, {p : S₁ // IsSubparabolic j (Δ q) pr j₁ (Δ₁ p)}) (q : S) (ν : E →L[ℝ] ℝ) : V :=
  c (σ q) (ν.comp pr)

/-- The `(M_Q,M)`-family `c^Q_R(λ) = c_{Q(R)}(λ)`, `R ∈ 𝒫^{M_Q}(M)` (coroots `ΔR R` via `jR`), of a
`(G,M)`-family `c`, `Q ∈ ℱ(M)` (coroots `ΔQ` in `𝔞_{M_Q}^G` via `jL`, `pr : 𝔞_M → 𝔞_{M_Q}`),
`τ R = Q(R)`: the `P ∈ 𝒫(M)` with `P ⊂ Q` and `Δ_R^∨ ⊆ Δ_P^∨`.
See more: arthur-intro-trace-formula, §17, p. 97, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 97.
Catalogue: nt-con-restriction-of-a-g-m-family-to-an-mq-m-family. -/
def restrictLeviFamily {EL FL FR κQ SR : Type*} {κR : SR → Type*} [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [AddCommGroup FL] [Module ℝ FL] [AddCommGroup FR] [Module ℝ FR]
    (jL : FL →ₗ[ℝ] EL) (ΔQ : κQ → FL) (pr : E →L[ℝ] EL) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    (jR : FR →ₗ[ℝ] E) (ΔR : ∀ r, κR r → FR) {V : Type*} (c : S → (E →L[ℝ] ℝ) → V)
    (τ : ∀ r : SR, {p : S // IsSubparabolic jL ΔQ pr j (Δ p) ∧ ∀ β, ∃ α, j (Δ p α) = jR (ΔR r β)})
    (r : SR) (ν : E →L[ℝ] ℝ) : V :=
  c (τ r) ν

variable (E) in
/-- The diagonal embedding `𝔞_M ↪ 𝔞_{M×M} = 𝔞_M ⊕ 𝔞_M`, `H ↦ (H, H)`, of `M ↪ M × M ⊆ G × G`.
See more: arthur-intro-trace-formula, §17, p. 100, unnumbered.
Catalogue: nt-def-diagonal-embedding-of-m-in-g-g. -/
def diagonalEmbedding : E →L[ℝ] E × E :=
  ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)

end TraceFormula

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `µ q p = µ_{q|p}(π_·)` is Harish-Chandra's µ-function of `J q p λ = J_{q|p}(π_λ)`:
`µ_{Q|P}(π_λ) = (J_{Q|P}(π_λ) J_{P|Q}(π_λ))⁻¹`, i.e. `µ_{Q|P}(π_λ) J_{Q|P}(π_λ) J_{P|Q}(π_λ) = 1`,
at every `λ ∈ i𝔞_M^*` where both are analytic and `J_{Q|P}(π_λ) J_{P|Q}(π_λ)` is invertible. At
the `λ` where that product is not invertible (the poles of the meromorphic `µ` on `i𝔞_M^*`, e.g.
`GL(2)`, `π = |·|^{1/2} ⊗ |·|^{-1/2}`, `λ = 0`) the value `µ_{Q|P}(π_λ)` is left free.
See more: arthur-intro-trace-formula, §28, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered.
Catalogue: nt-con-harish-chandra-function. -/
def IsMuFunction {Q ι : Type*} [Fintype ι] (J : Q → Q → (ι → ℂ) → Module.End ℂ V)
    (μ : Q → Q → (ι → ℂ) → ℂ) : Prop :=
  ∀ p q ν, (∀ i, (ν i).re = 0) → (∀ (v : V) (w : Module.Dual ℂ V),
    AnalyticAt ℂ (fun ν' => w (J p q ν' v)) ν ∧ AnalyticAt ℂ (fun ν' => w (J q p ν' v)) ν) →
      IsUnit (J q p ν * J p q ν) → μ q p ν • (J q p ν * J p q ν) = 1

/-- `J_Q(Λ, π, P) = J_{Q|P}(π)⁻¹ J_{Q|P}(π_Λ)` for `J q Λ = J_{q|P}(π_Λ)` (`⁻¹` is
`Ring.inverse`); `M_Q(Λ, π, P) = µ_Q(Λ, π, P) J_Q(Λ, π, P)` is `muFamily`, `R_Q(Λ, π, P)` is
`TraceFormula.normalizedIntertwiningFamily`.
See more: arthur-intro-trace-formula, §28, eq. (28.13), unnumbered.
Catalogue: nt-con-the-g-m-family-mq-p-built-from-functions. -/
def intertwiningRatioFamily {Q X A : Type*} [Zero X] [MonoidWithZero A] (J : Q → X → A) (q : Q)
    (Λ : X) : A :=
  Ring.inverse (J q 0) * J q Λ

end Representation

namespace AutomorphicForm

variable {G : Type*} [Group G]

/-- `T λ = M_{Q|P}(s, λ)` on `HP = H_P^0`: for every left-`N`-invariant `φ ∈ HP`, analytic in `λ`
(`λ(H) = Σ_i λ_i H_i`) on a connected open set containing `i𝔞_M^*` and the cone
`Re λ(α^∨) > ρ_P(α^∨)`, `α^∨ ∈ Δ` (`Δ_P^∨`), on which it is (7.2) with `P' = Q`: `N = N_P(𝔸)`,
`N' = N_Q(𝔸)`, `w = w_s`, `H = H_P`, `H' = H_Q`, `ρ = ρ_P`, `ρ' = ρ_Q`. `HP` is the source's
`H_P^0`, the `K`-finite, `Z`-finite vectors of `H_P` (`parabolicInducedSpace`): (7.2) converges
on the whole cone for `φ ∈ H_P^0`, which is what makes the predicate satisfiable; for an arbitrary
left-`N`-invariant `φ` it may diverge on part of the cone, where the Bochner integral is `0`.
See more: arthur-intro-trace-formula, p. 128, prose.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 128.
Catalogue: nt-con-unitary-intertwining-operator-m-q-p-s-lambda. -/
def IsIntertwiningContinuation [MeasurableSpace G] {ι E κ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (N N' : Subgroup G) (w : G)
    (μ : Measure (Quotient (QuotientGroup.rightRel
      ((N' ⊓ N.comap (MulAut.conj w⁻¹).toMonoidHom).subgroupOf N'))))
    (H : G → ι → ℝ) (hH : ∀ n ∈ N, ∀ y, H (n * y) = H y) (H' : G → ι → ℝ)
    (ρ ρ' : Module.Dual ℝ (ι → ℝ)) (s : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (Δ : κ → ι → ℝ)
    (HP : Submodule ℂ (G → E)) (T : (ι → ℂ) → (G → E) → G → E) : Prop :=
  ∀ φ ∈ HP, ∀ (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) x, ∃ U : Set (ι → ℂ), IsOpen U ∧
    IsPreconnected U ∧ {z | ∀ i, (z i).re = 0} ⊆ U ∧
    {z | ∀ α, ρ (Δ α) < (∑ i, z i * (Δ α i : ℂ)).re} ⊆ U ∧
    AnalyticOnNhd ℂ (fun z => T z φ x) U ∧ ∀ z, (∀ α, ρ (Δ α) < (∑ i, z i * (Δ α i : ℂ)).re) →
      T z φ x = langlandsIntertwining N N' w μ H hH H' ρ ρ' s
        (∑ i, z i • (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i)) φ hφ x

/-- `M_P(s, 0) = M_{P|P}(s, λ + Λ)` for `T λ = M_{P|P}(s, λ)`, `s` fixing `i𝔞_L^* ∋ λ + Λ`
pointwise: the value at `λ + Λ = 0`.
See more: arthur-intro-trace-formula, §21, p. 133, unnumbered.
Catalogue: nt-not-the-operator-m-p-s-0-independent-of-and. -/
def intertwiningAtZero {ι Y : Type*} (T : (ι → ℂ) → Y) : Y :=
  T 0

end AutomorphicForm
