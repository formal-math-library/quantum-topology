import Canon.NumberTheory.Automorphic.TraceFormula.Combinatorics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace TraceFormula

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {S : Type*} {κ : S → Type*}

/-- A `(G,M)`-family: smooth functions `c_P(λ)`, `λ = iν ∈ i𝔞_M^*`, `P ∈ 𝒫(M)`, with
`c_P = c_{P'}` on the common wall of the chambers of adjacent `P`, `P'`
(chambers `ν(α^∨) > 0`, `α^∨ ∈ Δ_P^∨ = Δ p`; adjacent: two of their open walls meet).
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 93.
See more: arthur-intro-trace-formula, §17, p. 93, unnumbered.
Catalogue: nt-def-g-m-family. -/
def IsGMFamily (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (c : S → (E →L[ℝ] ℝ) → V) : Prop :=
  (∀ p, ContDiff ℝ ∞ (c p)) ∧ ∀ p p' α α', (∃ ν₀ : E →L[ℝ] ℝ, ν₀ (j (Δ p α)) = 0 ∧
    ν₀ (j (Δ p' α')) = 0 ∧ (∀ β, β ≠ α → 0 < ν₀ (j (Δ p β))) ∧
      ∀ β, β ≠ α' → 0 < ν₀ (j (Δ p' β))) →
    ∀ ν : E →L[ℝ] ℝ, ν (j (Δ p α)) = 0 → c p ν = c p' ν

/-- `c_M(λ) = lim_{Λ → λ} Σ_{P ∈ 𝒫(M)} c_P(Λ) θ_P(Λ)⁻¹` (`λ = iν`), the limit taken along the
`Λ` off the hyperplanes where some `θ_P(Λ) = 0`; `v_M(λ, x)`, `v_M(x) = v_M(0, x)` and
`r_M^G(γ, a)` are its values for `c_P = v_P(·, x)`, `r_P(·, γ, a)`.
See more: clay-harmonic-analysis-trace-formula, §18, unnumbered, p. 102.
See more: clay-harmonic-analysis-trace-formula, equations (18.1)-(18.2), p. 102.
See more: clay-harmonic-analysis-trace-formula, §18, unnumbered, p. 108.
Catalogue: nt-def-arthur-s-weight-function-2, nt-def-arthur-s-weight-function,
nt-con-the-function-r-m-g-a-and-the-g-m-family-r-p-a. -/
def gmFamilyValue [MeasurableSpace F] (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    [Fintype S] [∀ p, Fintype (κ p)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : S → (E →L[ℝ] ℝ) → V) (ν : E →L[ℝ] ℝ) : V :=
  limUnder (𝓝[{ν' | ∀ p, μ.thetaPolynomial (Δ p)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν'.toLinearMap ∘ₗ j)) ≠ 0}] ν)
    fun ν' => ∑ p, (μ.thetaPolynomial (Δ p)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν'.toLinearMap ∘ₗ j)))⁻¹ • c p ν'

/-- The `(G,M)`-family `R_Q(Λ, π_λ, P) = R_{Q|P}(π_λ)⁻¹ R_{Q|P}(π_{λ+Λ})`, `Q ∈ 𝒫(M)`, of
operators on `H_P(π)`, for the invertible normalised intertwining operators `R q λ = R_{Q|P}(π_λ)`.
See more: clay-harmonic-analysis-trace-formula, §22, p.140, unnumbered display preceding (22.3).
Catalogue: nt-con-g-m-family-2. -/
def normalizedIntertwiningFamily {X A : Type*} [Add X] [Monoid A] (R : S → X → Aˣ) (ν : X)
    (q : S) (Λ : X) : A :=
  ↑(R q ν)⁻¹ * ↑(R q (ν + Λ))

/-- The descent `c'_P(λ) = Σ_{Q ⊇ P} (−1)^{dim(A_P/A_Q)} c_Q(λ_Q) θ̂_P^Q(λ)⁻¹ θ_Q(λ_Q)⁻¹` of a
function `c = c_P`, with `c_Q` its restriction to `i𝔞_Q^*`: `d Q = dim(A_P/A_Q)`,
`proj Q λ = λ_Q`, `θhat Q = θ̂_P^Q`, `θ Q = θ_Q`.
See more: clay-harmonic-analysis-trace-formula, (17.7).
See more: arthur-intro-trace-formula, equation (17.7).
Catalogue: nt-con-the-descent-construction-c-p-from-a-function-cp. -/
def descentFamily {X V T : Type*} [AddCommMonoid V] [Module ℂ V] [Fintype T] (d : T → ℕ)
    (proj : T → X → X) (θhat θ : T → X → ℂ) (c : X → V) (ν : X) : V :=
  ∑ Q, ((-1 : ℂ) ^ d Q * (θhat Q ν * θ Q (proj Q ν))⁻¹) • c (proj Q ν)

open Classical in
/-- `d^G_{M₁}(M, L₁)`: `0` unless `𝔞^M_{M₁} ⊕ 𝔞^{L₁}_{M₁} → 𝔞^G_{M₁}`, `(a, b) ↦ iA a + iB b`, is
bijective; then the factor `d` with `μW = d · (iA + iB)_*(μA × μB)`, read on the product of the
unit balls.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, pp. 99–100.
See more: arthur-intro-trace-formula, §17, p. 99–100, unnumbered.
Catalogue: nt-con-the-coefficient-dg-m1-m-l1. -/
def splittingCoefficient {A B W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [MeasurableSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
    [AddCommGroup W] [Module ℝ W] [MeasurableSpace W] (iA : A →ₗ[ℝ] W) (iB : B →ₗ[ℝ] W)
    (μA : Measure A) (μB : Measure B) (μW : Measure W) : ℝ :=
  if Function.Bijective (iA.coprod iB) then
    (μW (iA.coprod iB '' (Metric.ball 0 1 ×ˢ Metric.ball 0 1))).toReal /
      ((μA (Metric.ball 0 1)).toReal * (μB (Metric.ball 0 1)).toReal)
  else 0

/-- The section `L₁ ↦ Q₁`: the `Q₁ ∈ 𝒫(L₁)` whose open chamber `chamber Q₁` contains a point of
`(ξ + 𝔞^G_M) ∩ 𝔞^G_{L₁}` (`aGM = 𝔞^G_M`, `aGL = 𝔞^G_{L₁}`, `ξ ∈ 𝔞^M_{M₁}`).
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered, p. 100.
See more: arthur-intro-trace-formula, §17, p. 100, unnumbered.
Catalogue: nt-con-the-section-l1-q1-determined-by-a-generic-vector. -/
def sectionParabolics {W T : Type*} [AddCommGroup W] [Module ℝ W] (aGM aGL : Submodule ℝ W)
    (chamber : T → Set W) (ξ : W) : Set T :=
  {q | ∃ H ∈ aGL, H - ξ ∈ aGM ∧ H ∈ chamber q}

/-- Arthur's `(G,M)`-family `v_P(λ, x) = e^{−λ(H_P(x))}`, `λ = iν`, with
`H_P = Subgroup.harishChandraMap M U_P K H_M` (`x` in `G(F_v)` or `G(𝔸)`).
See more: clay-harmonic-analysis-trace-formula, equations (18.1)-(18.2), p. 102.
See more: clay-harmonic-analysis-trace-formula, §18, unnumbered, p. 102.
Catalogue: nt-def-arthur-s-weight-function, nt-def-arthur-s-weight-function-2. -/
def weightFamily {G : Type*} [Group G] (Mₗ K : Subgroup G) (U : S → Subgroup G)
    (H : Mₗ →* Multiplicative E) (x : G) (p : S) (ν : E →L[ℝ] ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ν (Subgroup.harishChandraMap Mₗ (U p) K H x)))

/-- The `(G,M)`-family `r_P(λ, γ, a) = Π_{(v, β_v)} |a_v^{β_v} − a_v^{−β_v}|^{ρ(β_v,u_v) Λ(β_v^∨)}`,
`Λ = λ/2`, `λ = iν`, over the pairs `roots p` of `P`: `t i = |a_v^{β_v} − a_v^{−β_v}|_v`,
`ρ i = ρ(β_v, u_v)`, `β i` the image of `β_v^∨` in `𝔞_M`.
See more: clay-harmonic-analysis-trace-formula, §18, unnumbered, p. 108.
Catalogue: nt-con-the-function-r-m-g-a-and-the-g-m-family-r-p-a. -/
def rootFactorFamily {J : Type*} (roots : S → Finset J) (t ρ : J → ℝ) (β : J → E) (p : S)
    (ν : E →L[ℝ] ℝ) : ℂ :=
  ∏ i ∈ roots p, (t i : ℂ) ^ ((ρ i : ℂ) * (Complex.I * ν (β i) / 2))

/-- The weighted orbital integral `J_M(γ, f) = ∫_{G_γ\G} f(x⁻¹γx) v_M(x) dx` of (18.3) (without
the factor `|D(γ)|^{1/2}`), `dx` quotient Haar data on `G_γ\G`, `v_M(x)` Arthur's weight function
(`gmFamilyValue` of `v_P(·, x)` at `0`). It is `J_M(γ, f)` only under the condition of (18.3):
`γ ∈ M`, `Gγ` the connected centralizer of `γ` and `Gγ ≤ M`, so that `f(x⁻¹γx)` and `v_M(x)` are
left `Gγ`-invariant; for any other `Gγ` the value depends on the representatives `q.out`.
See more: clay-harmonic-analysis-trace-formula, §6, unnumbered (prose).
See more: arthur-intro-trace-formula, equation (18.3), p. 104.
Catalogue: nt-def-weighted-orbital-integral-6. -/
def leviWeightedOrbitalIntegral {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace F] [Fintype S] [∀ p, Fintype (κ p)] (μ : Measure F)
    (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) (Mₗ K : Subgroup G) (U : S → Subgroup G)
    (H : Mₗ →* Multiplicative E) {Gγ : Subgroup G} (dx : QuotientHaarData G Gγ) (γ : G)
    (f : G → ℂ) : ℂ :=
  ∫ q, f (q.out⁻¹ * γ * q.out) * gmFamilyValue μ j Δ (weightFamily Mₗ K U H q.out) 0 ∂dx.quot

end TraceFormula
