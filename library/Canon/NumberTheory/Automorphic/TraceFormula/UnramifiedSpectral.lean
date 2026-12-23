import Canon.NumberTheory.Automorphic.TraceFormula.Invariant
import Canon.NumberTheory.Automorphic.TraceFormula.GMFamily
import Canon.NumberTheory.Automorphic.TraceFormula.FineSpectral
import Canon.NumberTheory.Automorphic.LGroup

noncomputable section

open MeasureTheory

namespace TraceFormula

section OrbitalIntegrals

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The equivariant weighted orbital integral
`J_M(γ, f) = |D(γ)|^{1/2} ∫_{G_γ\G} f(x⁻¹γx) v_M(x) dx` for `f ∈ 𝓗 = H(G, V, ζ)`, `γ ∈ M_V^Z`
(`G = G_V^Z`), defined as in §18 (`G_γ ≤ M`, `D = D(γ)`).
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
Catalogue: nt-con-weighted-orbital-integral. -/
def equivariantWeightedOrbitalIntegral {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] [Fintype S] {κ : S → Type*}
    [∀ p, Fintype (κ p)] (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) (Mₗ K : Subgroup G)
    (U : S → Subgroup G) (H : Mₗ →* Multiplicative E) {Gγ : Subgroup G}
    (dx : QuotientHaarData G Gγ) (D : ℝ) (γ : G) (𝓗 : Submodule ℂ (G → ℂ)) (f : 𝓗) : ℂ :=
  ((|D| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * leviWeightedOrbitalIntegral μ j Δ Mₗ K U H dx γ f

/-- `D_orb(G, ζ)`: the subspace of `𝓗^*` (`𝓗 = H(G, V, ζ)`) spanned by the conjugacy classes, i.e.
by the forms equal on `𝓗` to an orbital integral `f ↦ ∫_{G_γ\G} f(x⁻¹γx) dx`, `G_γ = Gγ γ` with
quotient data `μ γ`.
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
Catalogue: nt-con-weighted-orbital-integral. -/
def equivariantOrbitalDistributions (𝓗 : Submodule ℂ (G → ℂ)) {Gγ : G → Subgroup G}
    (μ : ∀ γ, QuotientHaarData G (Gγ γ)) : Submodule ℂ (Module.Dual ℂ 𝓗) :=
  Submodule.span ℂ {T | ∃ γ, ∀ f : 𝓗, T f =
    letI : MulAction G G := MulAction.compHom G MulAut.conj
    (μ γ).orbitalIntegral γ f}

end OrbitalIntegrals

section UnramifiedFamilies

variable {LM P : Type*} [Group LM]

/-- The families `c = {c_v : v ∉ V}` of (semisimple) classes in `^L M` of the form `c = c(π^V)`,
`π^V` unramified with `Z^V`-central character `ζ^V`: `sat π = c(π)`, `ωZ π` its central character.
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-con-families-of-semisimple-classes-c-the-representation-c-and-t. -/
def unramifiedFamilies {U Ξ : Type*} (sat : U → P → ConjClasses LM) (ωZ : U → Ξ) (ζV : Ξ) :
    Set (P → ConjClasses LM) :=
  sat '' (ωZ ⁻¹' {ζV})

/-- The twist `c ↦ c_λ`, `c_{v,λ} = z_v(λ) c_v`, by the central `z_v(λ) = q_v^{-λ}` of `^L M`
attached to `e^{λ(H_M(·))}` at `v`, so that `π^V(c_λ) = π^V(c)_λ`.
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-con-families-of-semisimple-classes-c-the-representation-c-and-t. -/
def unramifiedTwist {Λ : Type*} (z : P → Λ → Subgroup.center LM) (c : P → ConjClasses LM)
    (ν : Λ) : P → ConjClasses LM :=
  fun v => Quotient.map' (s₁ := IsConj.setoid LM) (s₂ := IsConj.setoid LM)
    (fun g => (z v ν : LM) * g) (fun a b (h : IsConj a b) => by
      obtain ⟨x, rfl⟩ := isConj_iff.1 h
      have hz := Subgroup.mem_center_iff.1 (z v ν).2 x
      exact isConj_iff.2 ⟨x, by simp only [← mul_assoc, hz]⟩) (c v)

/-- `Π_{t,disc}(M, V, ζ)`: the `π ∈ Π_unit(M_V^Z, ζ_V)` with `π × c ∈ Π_{t,disc}(M, ζ)` (`Pdisc`)
for some family `c`.
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-con-families-of-semisimple-classes-c-the-representation-c-and-t. -/
def discreteLocalComponents {X C Y : Type*} (times : X → C → Y) (Pdisc : Set Y) : Set X :=
  {π | ∃ c, times π c ∈ Pdisc}

/-- The unramified L-function `L(s, c, ρ) = ∏_{v ∉ V} det(1 − ρ(c_v) q_v^{−s})⁻¹` of a family `c`
(for `c_λ`: `unramifiedTwist z c λ`) and a representation `ρ` of `^L M`; `q v = q_v`.
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-con-automorphic-l-function-unramified-euler-product. -/
def unramifiedLFunction {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ LM W)
    (q : P → ℕ) (c : P → ConjClasses LM) (s : ℂ) : ℂ :=
  ∏' v, Quotient.lift (s := IsConj.setoid LM)
    (fun g => (LinearMap.det (1 - ((q v : ℂ) ^ (-s)) • ρ g))⁻¹) (fun a b (h : IsConj a b) => by
      obtain ⟨u, hu⟩ := ρ.map_isConj h
      exact congrArg Inv.inv (isConj_iff_eq.1 (MonoidHom.map_isConj LinearMap.det
        ⟨u, (SemiconjBy.one_right _).sub_right (hu.smul_right _)⟩))) (c v)

end UnramifiedFamilies

/-- `r_M^G(c_λ) = lim_{Λ → 0} Σ_{Q ∈ 𝒫(M)} r_Q(Λ, c_λ) θ_Q(Λ)⁻¹` (29.5), for the `(G, M)`-family
`r_Q(Λ, c_λ) = r_{Q|Q̄}(c_λ)⁻¹ r_{Q|Q̄}(c_{λ+Λ/2})` built from the continued L-functions
`L q λ s = L(s, c_λ, ρ_{q|q̄})`, where `r_{Q|Q̄}(c_λ) = L(0, c_λ, ρ_{Q|Q̄}) L(1, c_λ, ρ_{Q|Q̄})⁻¹`
(`Representation.unramifiedNormalizingFactor`, whose formal version differs from the formula as we read it on p. 219); `Λ = iν` has
coordinates `iν(e_i)`.
See more: arthur-intro-trace-formula, §29, eq. (29.5).
See more: clay-harmonic-analysis-trace-formula, (29.5).
Catalogue: nt-con-the-g-m-family-rq-c-and-the-function-rm-g-c. -/
def unramifiedSpectralFactor {E F S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] [Fintype S] {κ : S → Type*}
    [∀ p, Fintype (κ p)] (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    (L : S → (ι → ℂ) → ℂ → ℂ) (e : ι → E) (ν : ι → ℂ) : ℂ :=
  gmFamilyValue μ j Δ
    (fun q ν' => Representation.unramifiedGMFamily L q ν fun i => Complex.I * ν' (e i)) 0

/-- The spectral coefficient `a^G(π) = Σ_{M ∈ ℒ} |W_0^M| |W_0^G|⁻¹ Σ_c a^M_disc(π_M × c) r_M^G(c)`
(29.6), for `π ∈ Π_{t,unit}(G_V, ζ_V)`: `res M π = π_M`, `times M`, `aDisc M = a^M_disc`,
`r M c = r_M^G(c)`, `wM M = |W_0^M|`, `wG = |W_0^G|`.
See more: arthur-intro-trace-formula, §29, eq. (29.6).
See more: clay-harmonic-analysis-trace-formula, (29.6).
Catalogue: nt-con-the-spectral-coefficient-ag-and-the-measured-set-t-g-v. -/
def spectralCoefficient {ℒ Ω : Type*} [Fintype ℒ] {X C Y : ℒ → Type*} (wM : ℒ → ℕ) (wG : ℕ)
    (res : ∀ M, Ω → X M) (times : ∀ M, X M → C M → Y M) (aDisc : ∀ M, Y M → ℂ)
    (r : ∀ M, C M → ℂ) (π : Ω) : ℂ :=
  geometricCoefficient wM wG (fun M c => aDisc M (times M (res M π) c)) r

end TraceFormula
