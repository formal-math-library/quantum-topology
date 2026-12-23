import Canon.NumberTheory.Automorphic.TraceFormula.ReductionTheory
import Canon.NumberTheory.Automorphic.TraceFormula.Eisenstein

noncomputable section

open MeasureTheory Set

namespace AutomorphicForm

variable {G : Type*} [Group G] [MeasurableSpace G] {ι M N : Type*} [AddCommGroup M]
  [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H₀ : G → N)
  (Pℚ Nu : Set b.support → Subgroup G) (dn : ∀ Θ, Measure (Nu Θ))

open Classical in
/-- Arthur's truncation operator (13.1): `(Λ^T φ)(x) = Σ_P (−1)^{dim(A_P/A_G)}
Σ_{δ ∈ P(ℚ)\G(ℚ)} ∫_{N_P(ℚ)\N_P(𝔸)} φ(nδx) τ̂_P(H_P(δx) − T) dn`, `G(ℚ) = Pℚ univ`; `hφ`, `hH`
make the summand left `P(ℚ)`-invariant.
See more: arthur-intro-trace-formula, equation (13.1), §13, p. 68.
See more: clay-harmonic-analysis-trace-formula, §13, equation (13.1), p. 68.
Catalogue: nt-def-arthur-s-truncation-operator. -/
def arthurTruncation (T : N) (φ : G → ℂ)
    (hφ : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, ∫ n, φ (n * (p * y)) ∂dn Θ = ∫ n, φ (n * y) ∂dn Θ)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (x : G) : ℂ :=
  ∑ Θ : Set b.support, (-1 : ℂ) ^ Θᶜ.ncard *
    ∑' δ : Quotient (QuotientGroup.rightRel ((Pℚ Θ).subgroupOf (Pℚ univ))), Quotient.lift
      (fun δ : Pℚ univ => (∫ n, φ (n * (δ * x)) ∂dn Θ) *
        (b.corootConeIndicator Θ (b.parabolicProjection Θ (H₀ (δ * x)) - T) : ℂ))
      (fun a c hac => by
        have hp := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hac)
        have e : (c : G) * x = ((c * a⁻¹ : Pℚ univ) : G) * (a * x) := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
        rw [e, hφ Θ _ hp, hH Θ _ hp]) δ

open Classical in
/-- The partial truncation operator `(Λ^{T,P₁} φ)(x) = Σ_{P₀ ⊆ Q ⊆ P₁} (−1)^{dim(A_Q/A_{P₁})}
Σ_{δ ∈ Q(ℚ)\P₁(ℚ)} ∫_{N_Q(ℚ)\N_Q(𝔸)} φ(nδx) τ̂_Q^{P₁}(H_Q(δx) − T) dn` (`Θ₁ = Δ₀^{P₁}`); `hφ`,
`hH` make the summand left `Q(ℚ)`-invariant for `Q ⊆ P₁` only, so `φ` need only be a function
on `P₁(ℚ)\G(𝔸)¹`.
See more: arthur-intro-trace-formula, p. 73, unnumbered, prose preceding Proposition 13.3.
See more: clay-harmonic-analysis-trace-formula, §13, p. 73, prose.
Catalogue: nt-con-the-partial-truncation-operator-t-p1. -/
def partialTruncation (Θ₁ : Set b.support) (T : N) (φ : G → ℂ)
    (hφ : ∀ Θ ⊆ Θ₁, ∀ p ∈ Pℚ Θ, ∀ y, ∫ n, φ (n * (p * y)) ∂dn Θ = ∫ n, φ (n * y) ∂dn Θ)
    (hH : ∀ Θ ⊆ Θ₁, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (x : G) : ℂ :=
  ∑ Θ : {Θ : Set b.support // Θ ⊆ Θ₁}, (-1 : ℂ) ^ (Θ₁ \ Θ.1).ncard *
    ∑' δ : Quotient (QuotientGroup.rightRel ((Pℚ Θ.1).subgroupOf (Pℚ Θ₁))), Quotient.lift
      (fun δ : Pℚ Θ₁ => (∫ n, φ (n * (δ * x)) ∂dn Θ.1) *
        (b.relativeCorootConeIndicator Θ.1 Θ₁ (b.parabolicProjection Θ.1 (H₀ (δ * x)) - T) : ℂ))
      (fun a c hac => by
        have hp := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hac)
        have e : (c : G) * x = ((c * a⁻¹ : Pℚ Θ₁) : G) * (a * x) := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
        rw [e, hφ Θ.1 Θ.2 _ hp, hH Θ.1 Θ.2 _ hp]) δ

/-- `F(P₁,P₂)` (`Θᵢ = Δ₀^{Pᵢ}`): the cosets in `P₁(ℚ)\P₂(ℚ)` lying in no `P₁(ℚ)\P(ℚ)`,
`P₁ ⊆ P ⊊ P₂` standard, i.e. with no representative in `P(ℚ)`.
See more: arthur-intro-trace-formula, p. 78, unnumbered, prose preceding (14.5).
Catalogue: nt-def-the-coset-set-f-p1-p2. -/
def essentialParabolicCosets (Θ₁ Θ₂ : Set b.support) :
    Set (Quotient (QuotientGroup.rightRel ((Pℚ Θ₁).subgroupOf (Pℚ Θ₂)))) :=
  {q | ∀ Θ, Θ₁ ⊆ Θ → Θ ⊂ Θ₂ → ∀ δ : Pℚ Θ₂, Quotient.mk _ δ = q → (δ : G) ∉ Pℚ Θ}

end AutomorphicForm

namespace AutomorphicForm

variable {G : Type*} [Group G] {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
  [MeasurableSpace (Module.Dual ℝ 𝔞)] (dμ : Measure (Module.Dual ℝ 𝔞)) (H : G → 𝔞)
  (ρ Λ : Module.Dual ℝ 𝔞) (Ψ : (𝔞 →ₗ[ℝ] ℂ) → G → ℂ)

/-- Langlands' `ψ(x) = ∫_{Λ + i𝔞_P^*} e^{(λ+ρ_P)(H_P(x))} Ψ(λ,x) dλ`, `λ = Λ + iμ` over
`μ ∈ 𝔞_P^*` with measure `dμ` (`H = H_P`, `ρ = ρ_P`).
See more: arthur-intro-trace-formula, §12, unnumbered, p. 65.
See more: clay-harmonic-analysis-trace-formula, §12, unnumbered, p. 65.
Catalogue: nt-con-pseudo-eisenstein-series. -/
def pseudoEisensteinSection (x : G) : ℂ :=
  ∫ μ, (fun l : 𝔞 →ₗ[ℝ] ℂ => Complex.exp (l (H x) + ρ (H x)) * Ψ l x)
    (Complex.ofRealCLM.toLinearMap ∘ₗ Λ + Complex.I • Complex.ofRealCLM.toLinearMap ∘ₗ μ) ∂dμ

/-- The pseudo-Eisenstein series `(Eψ)(x) = Σ_{δ ∈ P(ℚ)\G(ℚ)} ψ(δx)` of `ψ =
pseudoEisensteinSection`, the summand left `P(ℚ)`-invariant by `hH`, `hΨ`.
See more: arthur-intro-trace-formula, §12, unnumbered, p. 65.
See more: clay-harmonic-analysis-trace-formula, §12, unnumbered, p. 65.
Catalogue: nt-con-pseudo-eisenstein-series. -/
def pseudoEisensteinSeries (Gℚ Pℚ : Subgroup G) (hH : ∀ p ∈ Pℚ, ∀ y, H (p * y) = H y)
    (hΨ : ∀ p ∈ Pℚ, ∀ l y, Ψ l (p * y) = Ψ l y) (x : G) : ℂ :=
  ∑' δ : Quotient (QuotientGroup.rightRel (Pℚ.subgroupOf Gℚ)), Quotient.lift
    (fun δ : Gℚ => pseudoEisensteinSection dμ H ρ Λ Ψ (δ * x)) (fun a c hac => by
      have hp := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hac)
      have e : (c : G) * x = ((c * a⁻¹ : Gℚ) : G) * (a * x) := by
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
      simp only [pseudoEisensteinSection, e, hH _ hp, hΨ _ hp]) δ

end AutomorphicForm

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (b : P.Base)

open Classical in
/-- The relative multiplicity `n_P^Q = n_{M_Q ∩ P} = Σ_{P'} |W^{M_Q}(𝔞_P, 𝔞_{P'})|` (`Θ = Δ₀^P`,
`ΘQ = Δ₀^Q`): over standard `P' ⊆ Q`, the number of maps `𝔞_P ≃ 𝔞_{P'}` that are restrictions of
elements of the Weyl group `⟨s_α | α ∈ Δ₀^Q⟩` of `M_Q`; `ΘQ = univ` gives `n_P`.
See more: arthur-intro-trace-formula, §7, p. 36-37, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
See more: arthur-intro-trace-formula, p. 82, notation introduced for equation (15.3).
Catalogue: nt-def-relative-eisenstein-series-e-p-q-x-and-relative-multiplicity. -/
def relativeMultiplicity (Θ ΘQ : Set b.support) : ℕ :=
  ∑ Θ' ∈ Finset.univ.filter (· ⊆ ΘQ),
    Nat.card {e : P.rootVanishingSubspace (Subtype.val '' Θ) ≃ₗ[ℝ]
      P.rootVanishingSubspace (Subtype.val '' Θ') //
    ∃ w ∈ P.reflectionSubgroup (Subtype.val '' ΘQ), ∀ H, (e H : N) = Equiv.coweightEquiv P P w.1 H}

end RootPairing.Base
