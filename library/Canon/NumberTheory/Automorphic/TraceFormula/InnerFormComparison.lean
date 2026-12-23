import Canon.NumberTheory.Automorphic.TraceFormula.InvariantSpectral
import Canon.NumberTheory.Automorphic.TraceFormula.InnerForm

noncomputable section

open MeasureTheory

namespace TraceFormula

/-- The transfer `f_v ↦ f_v*` of orbital integrals: `f_v*(γ_v*) = f_{v,G}(γ_v)` when `γ_v* = γ_v^*`
is the image of `γ_v ∈ Γ_reg(G(F_v))` under the class transfer `star`, and `f_v*(γ_v*) = 0` when
`γ_v*` is not in the image; `orb f = f_{v,G}`.
See more: arthur-intro-trace-formula, p. 168, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered, p. 168.
Catalogue: nt-con-transfer-of-orbital-integrals-jacquet-langlands-transfer. -/
def orbitalIntegralTransfer {H C C' : Type*} (star : C ↪ C') (orb : H → C → ℂ) (f : H) :
    C' → ℂ :=
  Function.extend star (orb f) 0

/-- The distribution `I^E(f) = Î*(f*)` on `H(G)`: `Î*` the invariant Fourier transform of the
distribution `I* = I^{G*}` (`IStar`, supported on characters: `hI`) of the invariant trace formula
of `G*` through `f ↦ f_{G*}` (`fGS`, onto `I(G*)`), evaluated at the transfer `f* = fStar f`.
See more: arthur-intro-trace-formula, p. 169, unnumbered.
See more: arthur-intro-trace-formula, p. 169, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered.
Catalogue: nt-def-the-distribution-i-e-f. -/
def transferredDistribution {H HS 𝓘S : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup HS]
    [Module ℂ HS] [AddCommGroup 𝓘S] [Module ℂ 𝓘S] (fGS : HS →ₗ[ℂ] 𝓘S)
    (hfGS : Function.Surjective fGS) (IStar : Module.Dual ℂ HS)
    (hI : LinearMap.ker fGS ≤ LinearMap.ker IStar) (fStar : H →ₗ[ℂ] 𝓘S) : Module.Dual ℂ H :=
  invariantFourierTransform fGS hfGS IStar hI ∘ₗ fStar

/-- `δ = δ_G` are the coefficients comparing characters of `G*` and `G`: for every irreducible `τ`
of `G*(𝔸)¹` (`PS`) and `f ∈ H(G)`, `f*_{G*}(τ) = Σ_{π ∈ Π(G(𝔸)¹)} δ_G(τ,π) f_G(π)` with finitely
many nonzero terms (`evS τ φ = φ(τ)` on `I(G*)`, `fStar f = f*`, `fG π f = f_G(π)`).
See more: arthur-intro-trace-formula, p. 170, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered
(prose following the proof of Lemma 25.3).
Catalogue: nt-def-the-coefficients-g-comparing-characters-of-g-and-g. -/
def IsSpectralTransferCoefficient {H P PS 𝓘S : Type*} (fStar : H → 𝓘S) (evS : PS → 𝓘S → ℂ)
    (fG : P → H → ℂ) (δ : PS → P → ℂ) : Prop :=
  ∀ τ f, (Function.support fun π => δ τ π * fG π f).Finite ∧
    evS τ (fStar f) = ∑ᶠ π, δ τ π * fG π f

/-- `a^{G,E}_disc(π) = Σ_{τ ∈ Π_disc(G*)} a^{G*}_disc(τ) δ_G(τ,π)` (`PdiscS`, `aS`, `δ`), the sum
over the finite set (`hfin`) of `τ ∈ Π_disc(G*)` with a nonzero term.
See more: arthur-intro-trace-formula, §25, eq. (25.5).
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered (formula (25.5)).
Catalogue: nt-def-discrete-coefficient-a-g-e-disc-for-an-inner-form. -/
def transferredDiscreteCoefficient {P PS : Type*} (PdiscS : Set PS) (aS : PS → ℂ)
    (δ : PS → P → ℂ) (hfin : ∀ π, (PdiscS ∩ Function.support fun τ => aS τ * δ τ π).Finite)
    (π : P) : ℂ :=
  ∑ τ ∈ (hfin π).toFinset, aS τ * δ τ π

/-- `Π^E_{t,disc}(G)`: the §22 set `Π_{t,disc}(G)` (`discreteSpectrumSupport`) with the coefficient
`a^{M,E}_disc` (from `Π_disc(M*)`, `a^{M*}_disc`, `δ_M`: `PdiscS M`, `aS M`, `δ M`) in place of
`a^M_disc`, for the Levis `M` of `G`.
See more: arthur-intro-trace-formula, §25, unnumbered, p. 171.
Catalogue: nt-def-discrete-packet-e-t-disc-g-for-an-inner-form. -/
def transferredDiscreteSupport {Lv Pg : Type*} {P PS Λ T W : Lv → Type*} [∀ M, Group (W M)]
    [∀ M, MulAction (W M) (T M)] (Pt : ∀ M, NNReal → Set (P M)) (PdiscS : ∀ M, Set (PS M))
    (aS : ∀ M, PS M → ℂ) (δ : ∀ M, PS M → P M → ℂ)
    (hfin : ∀ M π, (PdiscS M ∩ Function.support fun τ => aS M τ * δ M τ π).Finite)
    (tw : ∀ M, P M → Λ M → T M) (reg : ∀ M, Set (W M)) (cons : ∀ M, T M → Set Pg) (t : NNReal) :
    Set Pg :=
  discreteSpectrumSupport Pt (fun M => transferredDiscreteCoefficient (PdiscS M) (aS M) (δ M)
    (hfin M)) tw reg cons t

/-- `Π^E_t(G) = {π^G_λ : M ∈ 𝓛, π ∈ Π^E_{t,disc}(M), λ ∈ i𝔞*_M/i𝔞*_G}` (`discE M`,
`ind M π λ = π^G_λ`).
See more: arthur-intro-trace-formula, §25, unnumbered, p. 171.
Catalogue: nt-con-induced-packet-e-t-g. -/
def transferredInducedPacket {Lv D : Type*} {P X : Lv → Type*} (discE : ∀ M, Set (P M))
    (ind : ∀ M, P M → X M → D) : Set D :=
  inducedDomain (Pd := fun M => discE M) fun M π => ind M π

/-- The measure `dπ^G_λ` on `Π^E_t(G)`, as in (22.7): `Σ_M |W_0^M||W_0^G|⁻¹ Σ_{π ∈ Π^E_{t,disc}(M)}`
of the image of `dλ` under `λ ↦ π^G_λ`.
See more: arthur-intro-trace-formula, §25, unnumbered, p. 171.
Catalogue: nt-con-induced-packet-e-t-g. -/
def transferredInducedMeasure {Lv D : Type*} {P X : Lv → Type*} [MeasurableSpace D]
    [∀ M, MeasurableSpace (X M)] (wM : Lv → ℕ+) (wG : ℕ+) (dν : ∀ M, Measure (X M))
    (discE : ∀ M, Set (P M)) (ind : ∀ M, P M → X M → D) : Measure D :=
  inducedMeasure (Pd := fun M => discE M) wM wG dν fun M π => ind M π

/-- `a^{G,E}(π^G_λ) = a^{M,E}_disc(π) r^G_M(π_λ)` (25.6), as (22.8): `r^G_M(π_λ)` the value at
`Λ = 0` of the `(G,M)`-family `r Q Λ = r_Q(Λ, π_λ)`; `a^{M,E}_disc` from `PdiscS`, `aS`, `δ`.
See more: arthur-intro-trace-formula, §25, eq. (25.6).
See more: clay-harmonic-analysis-trace-formula, §25, unnumbered (formula (25.6)).
Catalogue: nt-def-coefficient-function-a-g-e-on-e-t-g. -/
def transferredInducedCoefficient {E F S P PS : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] [Fintype S] {κ : S → Type*}
    [∀ p, Fintype (κ p)] (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) (PdiscS : Set PS)
    (aS : PS → ℂ) (δ : PS → P → ℂ)
    (hfin : ∀ π, (PdiscS ∩ Function.support fun τ => aS τ * δ τ π).Finite) (π : P)
    (r : S → (E →L[ℝ] ℝ) → ℂ) : ℂ :=
  inducedCoefficient μ j Δ (transferredDiscreteCoefficient PdiscS aS δ hfin π) r

end TraceFormula
