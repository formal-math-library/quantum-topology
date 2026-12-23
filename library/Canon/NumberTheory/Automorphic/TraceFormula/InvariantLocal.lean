import Canon.NumberTheory.Automorphic.TraceFormula.FineGeometric
import Canon.NumberTheory.Automorphic.TraceFormula.FineSpectral
import Canon.RepresentationTheory.Smooth.InvariantDistribution
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Representation
variable {G V ι : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- `π(f) v = ∫ f(g) π(g) v dg` (`μ`), a Bochner integral in the Hilbert space `V`, for `π` (`ρ`)
acting by bounded operators (strongly continuous in `g`, and `f ∈ C_c^∞(G(ℝ))`: hypotheses).
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered (prose, p. 158).
Catalogue: nt-def-character-of-a-representation-2. -/
def integratedOperator (ρ : G →* (V →L[ℂ] V)) (μ : Measure G) (f : G → ℂ) (v : V) : V :=
  ∫ g, f g • ρ g v ∂μ

/-- The distribution character `f ↦ tr π(f)` of `π` on the Hilbert space `V`: the trace
`Σ_i ⟨b_i, π(f) b_i⟩` of `π(f)` (`integratedOperator`) in a Hilbert basis `b` of `V`. For `b`
adapted to the `K`-types this is `Σ_δ tr(E_δ π(f) E_δ)`, `E_δ` the orthogonal projection onto the
`δ`-isotypic subspace (complete, pairwise orthogonal); for admissible `π` and `f ∈ C_c^∞(G(ℝ))`
the operator is of trace class, the sum converges absolutely and does not depend on `b`.
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered (prose, p. 158).
Catalogue: nt-def-character-of-a-representation-2. -/
def distributionCharacter (ρ : G →* (V →L[ℂ] V)) (μ : Measure G) (b : HilbertBasis ι ℂ V)
    (f : G → ℂ) : ℂ :=
  ∑' i, ⟪b i, integratedOperator ρ μ f (b i)⟫_ℂ

/-- `f_G(π, Z) = tr π(f^Z) = tr ∫_{G(F_S)_Z} f(x) π(x) dx`, `f^Z` the restriction of `f` to
`G(F_S)_Z = {x | H_G(x) = Z}`, integrated against the measure `μZ Z` on that fibre (carried by it:
a translate of the Haar measure of `G(F_S)^1 = ker H_G`); `f_G(π, 0)` is the character of `π`
restricted to `G(F_S)^1`.
See more: clay-harmonic-analysis-trace-formula, §23, p.147, unnumbered.
Catalogue: nt-def-f-g-z-via-restriction-to-g-f-s-z. -/
def restrictedCharacter {𝔞 : Type*} [AddCommGroup 𝔞] (ρ : G →* (V →L[ℂ] V))
    (μZ : 𝔞 → Measure G) (b : HilbertBasis ι ℂ V) (HG : G →* Multiplicative 𝔞) (f : G → ℂ)
    (Z : 𝔞) : ℂ :=
  distributionCharacter ρ (μZ Z) b ({x | (HG x).toAdd = Z}.indicator f)

end Representation

namespace TraceFormula
variable {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] {Lv D : Type*} {Pd X : Lv → Type*} {P κ : Type*}
  {H 𝓘 : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup 𝓘] [Module ℂ 𝓘]

/-- `𝔞_{G,S} = H_G(G(F_S))`, the image of the Harish-Chandra map `H_G` in `𝔞_G`.
See more: clay-harmonic-analysis-trace-formula, §23, p.146, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
Catalogue: nt-con-the-subgroup-a-g-s-and-the-quotient-torus-ia-g-s. -/
def harishChandraImage {GS : Type*} [Group GS] (HG : GS →* Multiplicative 𝔞) : AddSubgroup 𝔞 :=
  (MonoidHom.toAdditiveLeft HG).range

/-- `𝔞^∨_{G,S} = Hom(𝔞_{G,S}, 2πℤ)`: the `ν ∈ 𝔞_G^*` with `ν(Z) ∈ 2πℤ` for all `Z ∈ 𝔞_{G,S}`.
The quotient torus `ia*_{G,S}` is `Module.Dual ℝ 𝔞 ⧸ dualLattice A`.
See more: clay-harmonic-analysis-trace-formula, §23, p.146, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
Catalogue: nt-con-the-subgroup-a-g-s-and-the-quotient-torus-ia-g-s. -/
def dualLattice (A : AddSubgroup 𝔞) : AddSubgroup (Module.Dual ℝ 𝔞) where
  carrier := {ν | ∀ Z ∈ A, ∃ n : ℤ, ν Z = 2 * Real.pi * n}
  zero_mem' _ _ := ⟨0, by simp only [LinearMap.zero_apply, Int.cast_zero, mul_zero]⟩
  add_mem' {ν ν'} hν hν' Z hZ := let ⟨n, hn⟩ := hν Z hZ; let ⟨n', hn'⟩ := hν' Z hZ
    ⟨n + n', by simp only [LinearMap.add_apply, hn, hn']; push_cast; ring⟩
  neg_mem' {ν} hν Z hZ := let ⟨n, hn⟩ := hν Z hZ
    ⟨-n, by simp only [LinearMap.neg_apply, hn]; push_cast; ring⟩

/-- `e^{λ(Z)} = e^{iν(Z)}` for `λ = iν ∈ ia*_{G,S}` and `Z ∈ 𝔞_{G,S}`.
See more: clay-harmonic-analysis-trace-formula, §23, p.146, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
Catalogue: nt-con-realisation-of-i-g-f-s-as-periodic-functions-on-temp-g-f-s-a. -/
def torusCharacter (A : AddSubgroup 𝔞) (Z : A) : Module.Dual ℝ 𝔞 ⧸ dualLattice A → ℂ :=
  Quotient.lift (s := QuotientAddGroup.leftRel (dualLattice A))
    (fun ν => Complex.exp (ν Z * Complex.I)) fun ν ν' h => by
    obtain ⟨n, hn⟩ := QuotientAddGroup.leftRel_apply.mp h Z Z.2
    have e : ((ν' Z : ℝ) : ℂ) * Complex.I = ν Z * Complex.I + n * (2 * Real.pi * Complex.I) := by
      rw [show ν' Z = ν Z + 2 * Real.pi * n by
        rw [← hn, LinearMap.add_apply, LinearMap.neg_apply]; ring]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `φ(π, Z) = ∫_{ia*_{G,S}} φ(π_λ) e^{-λ(Z)} dλ` for `φ ∈ I(G(F_S))`, `π ∈ Π_temp(G(F_S))`
(`P`), `Z ∈ 𝔞_{G,S}`; `act λ π = π_λ`.
See more: clay-harmonic-analysis-trace-formula, §23, p.146, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
Catalogue: nt-con-realisation-of-i-g-f-s-as-periodic-functions-on-temp-g-f-s-a. -/
def periodicRealisation {Ptemp : Type*} (A : AddSubgroup 𝔞)
    [MeasurableSpace (Module.Dual ℝ 𝔞 ⧸ dualLattice A)]
    (dν : Measure (Module.Dual ℝ 𝔞 ⧸ dualLattice A))
    (act : Module.Dual ℝ 𝔞 ⧸ dualLattice A → Ptemp → Ptemp) (φ : Ptemp → ℂ) (π : Ptemp)
    (Z : A) : ℂ :=
  ∫ ν, φ (act ν π) * torusCharacter A Z (-ν) ∂dν

/-- `Π_t(G) = {π_λ^G : M ∈ 𝓛, π ∈ Π_{t,disc}(M), λ ∈ ia*_M/ia*_G}`, `ind M π λ = π_λ^G`.
See more: clay-harmonic-analysis-trace-formula, §22, eqs. (22.6)-(22.7).
See more: arthur-intro-trace-formula, equations (22.6)-(22.7), §22, p. 140.
Catalogue: nt-con-the-domain-t-g-of-induced-representations-and-its-measure-d. -/
def inducedDomain (ind : ∀ M, Pd M → X M → D) : Set D := {x | ∃ M π ν, ind M π ν = x}

/-- The measure `dπ_λ^G` on `Π_t(G)`: `Σ_{M ∈ 𝓛} |W_0^M||W_0^G|⁻¹ Σ_{π ∈ Π_{t,disc}(M)}` of the
image under `λ ↦ π_λ^G` of `dλ` on `ia*_M/ia*_G`.
See more: clay-harmonic-analysis-trace-formula, §22, eqs. (22.6)-(22.7).
See more: arthur-intro-trace-formula, equations (22.6)-(22.7), §22, p. 140.
Catalogue: nt-con-the-domain-t-g-of-induced-representations-and-its-measure-d. -/
def inducedMeasure [MeasurableSpace D] [∀ M, MeasurableSpace (X M)] (wM : Lv → ℕ+) (wG : ℕ+)
    (dν : ∀ M, Measure (X M)) (ind : ∀ M, Pd M → X M → D) : Measure D :=
  Measure.sum fun p : Σ M, Pd M =>
    (((wM p.1 : ℕ) : ENNReal) / ((wG : ℕ) : ENNReal)) • (dν p.1).map (ind p.1 p.2)

/-- `Π(M) = ⋃_{t ≥ 0} Π_t(M)`, for `Pt t = Π_t(M)`.
See more: clay-harmonic-analysis-trace-formula, §22, p.141, unnumbered (before Corollary 22.1).
See more: arthur-intro-trace-formula, §22, unnumbered, p. 141.
Catalogue: nt-not-the-sets-m-and-m-t-of-spectral-parameters-for-a-levi-subgrou. -/
def spectralUnion (Pt : NNReal → Set D) : Set D := ⋃ t, Pt t

/-- `Π(M)^T = ⋃_{t ≤ T} Π_t(M)`.
See more: clay-harmonic-analysis-trace-formula, §22, p.141, unnumbered (before Corollary 22.1).
See more: arthur-intro-trace-formula, §22, unnumbered, p. 141.
Catalogue: nt-not-the-sets-m-and-m-t-of-spectral-parameters-for-a-levi-subgrou. -/
def truncatedSpectralUnion (Pt : NNReal → Set D) (T : ℝ) : Set D :=
  ⋃ (t : NNReal) (_ : (t : ℝ) ≤ T), Pt t

/-- `a^G(π_λ^G) = a^M_disc(π) r_M^G(π_λ)`, `r_M^G(π_λ)` the value at `Λ = 0` of the `(G,M)`-family
`r Q Λ = r_Q(Λ, π_λ)` (`gmFamilyValue`, for `μ`, `j`, `Δ`); with `M` for `G`, `a^M` on `Π(M)`.
See more: clay-harmonic-analysis-trace-formula, §22, eq. (22.8).
See more: arthur-intro-trace-formula, equation (22.8), §22, p. 140.
Catalogue: nt-con-the-coefficient-function-a-g-on-t-g,
nt-not-the-sets-m-and-m-t-of-spectral-parameters-for-a-levi-subgrou. -/
def inducedCoefficient {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F]
    [Module ℝ F] [MeasurableSpace F] [Fintype S] {κ : S → Type*} [∀ p, Fintype (κ p)]
    (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) (aDisc : ℂ) (r : S → (E →L[ℝ] ℝ) → ℂ) : ℂ :=
  aDisc * gmFamilyValue μ j Δ r 0

/-- An invariant linear form `I` on `H(G(F_S))` is supported on characters: `I(f) = 0` whenever
`f_G = 0` (`fG f = f_G`).
See more: clay-harmonic-analysis-trace-formula, §23, p.146, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
Catalogue: nt-def-invariant-fourier-transform-of-an-invariant-distribution. -/
def IsSupportedOnCharacters (fG : H →ₗ[ℂ] 𝓘) (I : Module.Dual ℂ H) : Prop := ∀ f, fG f = 0 → I f = 0

/-- The invariant Fourier transform `Ĩ` of `I` supported on characters (`ker f_G ≤ ker I`, which is
`IsSupportedOnCharacters`): `Ĩ(f_G) = I(f)`.
See more: clay-harmonic-analysis-trace-formula, §23, p.146, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
Catalogue: nt-def-invariant-fourier-transform-of-an-invariant-distribution. -/
def invariantFourierTransform (fG : H →ₗ[ℂ] 𝓘) (hfG : Function.Surjective fG)
    (I : Module.Dual ℂ H) (hI : LinearMap.ker fG ≤ LinearMap.ker I) : Module.Dual ℂ 𝓘 :=
  Submodule.liftQ (LinearMap.ker fG) I hI ∘ₗ (fG.quotKerEquivOfSurjective hfG).symm.toLinearMap

/-- `I(G(F_S))_Γ`: the `φ ∈ I(G(F_S))` (`𝓘`) with `φ(π, Z) = 0` for every `π` whose restriction to
`K_S` contains no `K_S`-type in `Γ` (`kTypes π`, the `K_S`-types of `π`).
See more: clay-harmonic-analysis-trace-formula, §23, p.147, unnumbered.
Catalogue: nt-def-i-g-f-s-and-the-filtration-i-g-f-s-lim-i-g-f-s. -/
def kTypeFiltration {A : Type*} (𝓘 : Submodule ℂ (P → A → ℂ)) (kTypes : P → Set κ) (Γ : Finset κ) :
    Submodule ℂ (P → A → ℂ) :=
  𝓘 ⊓ { carrier := {φ | ∀ π, Disjoint (kTypes π) ↑Γ → ∀ Z, φ π Z = 0}
        zero_mem' := fun _ _ _ => rfl
        add_mem' := fun ha hb π hπ Z => by
          simp only [Pi.add_apply, ha π hπ Z, hb π hπ Z, add_zero]
        smul_mem' := fun c φ hφ π hπ Z => by simp only [Pi.smul_apply, hφ π hπ Z, smul_zero] }

/-- `I_ac(G(F_S))_Γ`: the `φ` on `Π_temp × 𝔞_{G,S}` with `φ(π, Z) b(Z) ∈ I(G(F_S))_Γ` for every
`b ∈ C_c^∞(𝔞_{G,S})` (restrictions of `b ∈ C_c^∞(𝔞_G)`).
See more: clay-harmonic-analysis-trace-formula, §23, p.147, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 147.
Catalogue: nt-con-the-almost-compactly-supported-spaces-i-ac-g-f-s-and-h-ac-g. -/
def almostCompactFiltration {𝔟 : Type*} [NormedAddCommGroup 𝔟] [NormedSpace ℝ 𝔟]
    (A : AddSubgroup 𝔟) (𝓘 : Submodule ℂ (P → A → ℂ))
    (kTypes : P → Set κ) (Γ : Finset κ) : Submodule ℂ (P → A → ℂ) where
  carrier := {φ | ∀ b : 𝔟 → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
    (fun π Z => φ π Z * b Z) ∈ kTypeFiltration 𝓘 kTypes Γ}
  zero_mem' b _ _ := by
    convert (kTypeFiltration 𝓘 kTypes Γ).zero_mem using 1; funext π Z
    simp only [Pi.zero_apply, zero_mul]
  add_mem' ha hb b h₁ h₂ := by
    convert add_mem (ha b h₁ h₂) (hb b h₁ h₂) using 1; funext π Z
    simp only [Pi.add_apply, add_mul]
  smul_mem' c φ hφ b h₁ h₂ := by
    convert Submodule.smul_mem _ c (hφ b h₁ h₂) using 1; funext π Z
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- `I_ac(G(F_S)) = lim_Γ I_ac(G(F_S))_Γ`, the union over the finite sets `Γ` of `K_S`-types.
See more: clay-harmonic-analysis-trace-formula, §23, p.147, unnumbered.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 147.
Catalogue: nt-con-the-almost-compactly-supported-spaces-i-ac-g-f-s-and-h-ac-g. -/
def almostCompactSpace {𝔟 : Type*} [NormedAddCommGroup 𝔟] [NormedSpace ℝ 𝔟] (A : AddSubgroup 𝔟)
    (𝓘 : Submodule ℂ (P → A → ℂ)) (kTypes : P → Set κ) : Submodule ℂ (P → A → ℂ) :=
  ⨆ Γ : Finset κ, almostCompactFiltration A 𝓘 kTypes Γ

/-- `f_L(π) = f_G(π^G)`, `π ∈ Π_temp(L(F_S))`: the pull-back of `φ = f_G` along `ind π = π^G`.
See more: clay-harmonic-analysis-trace-formula, §23, p. 151, prose (between Remark 8 and Thm 23.4).
Catalogue: nt-con-the-character-descent-map-f-f-l. -/
def characterDescent {PL PG : Type*} (ind : PL → PG) : (PG → ℂ) →ₗ[ℂ] PL → ℂ :=
  LinearMap.funLeft ℂ ℂ ind

end TraceFormula
