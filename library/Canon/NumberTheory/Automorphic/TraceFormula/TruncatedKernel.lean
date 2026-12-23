import Canon.NumberTheory.Automorphic.TraceFormula.CuspidalDatum

noncomputable section

open MeasureTheory Set

namespace AutomorphicForm

variable {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
  [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H₀ : G → N) (Pℚ : Set b.support → Subgroup G)

open Classical in
/-- Arthur's truncated kernel `k^T(x) = Σ_P (−1)^{dim(A_P/A_G)} Σ_{δ ∈ P(ℚ)\G(ℚ)} K_P(δx,δx)
τ̂_P(H_P(δx) − T)` of the kernels `K Θ = K_P` (`k^T(x,f)` for `K_P` the kernel of `R_P(f)`);
the `P = G` term is `K(x,x)`. `hK`, `hH` make the summand left `P(ℚ)`-invariant.
See more: arthur-intro-trace-formula, equation (6.1), p. 29.
See more: clay-harmonic-analysis-trace-formula, equation (6.1).
Catalogue: nt-con-arthur-s-truncated-kernel. -/
def truncatedKernel (K : Set b.support → G → G → ℂ)
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, K Θ (p * y) (p * y) = K Θ y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) (x : G) : ℂ :=
  ∑ Θ : Set b.support, (-1 : ℂ) ^ Θᶜ.ncard *
    ∑' δ : Quotient (QuotientGroup.rightRel ((Pℚ Θ).subgroupOf (Pℚ univ))), Quotient.lift
      (fun δ : Pℚ univ => K Θ (δ * x) (δ * x) *
        (b.corootConeIndicator Θ (b.parabolicProjection Θ (H₀ (δ * x)) - T) : ℂ))
      (fun a c hac => by
        have hp := Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 hac)
        have e : (c : G) * x = ((c * a⁻¹ : Pℚ univ) : G) * (a * x) := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
        rw [e, hK Θ _ hp, hH Θ _ hp]) δ

open Classical in
/-- The alternating-sum kernel `K_{P₁,P₂}(x,y) = Σ_{P₁ ⊆ P ⊆ P₂} (−1)^{dim(A_P/A_G)} K_P(x,y)`
(`Θ₁ ⊆ Θ ⊆ Θ₂`, `K Θ = K_P`, `K_P(x,y) = Σ_{γ ∈ M_P(ℚ)} ∫_{N_P(𝔸)} f(x⁻¹γny) dn`).
See more: arthur-intro-trace-formula, p. 43, unnumbered; equation (8.4).
See more: clay-harmonic-analysis-trace-formula, (8.4).
Catalogue: nt-def-the-alternating-sum-kernels-k-p1-p2-x-y-and-k-p1-p2. -/
def alternatingKernel (Θ₁ Θ₂ : Set b.support) (K : Set b.support → G → G → ℂ) (x y : G) : ℂ :=
  ∑ Θ ∈ Finset.univ.filter (fun Θ : Set b.support => Θ₁ ⊆ Θ ∧ Θ ⊆ Θ₂),
    (-1 : ℂ) ^ Θᶜ.ncard * K Θ x y

/-- `k_{P₁,P₂}(x) = K_{P₁,P₂}(x,x)`, the alternating-sum kernel on the diagonal.
See more: arthur-intro-trace-formula, p. 43, unnumbered; equation (8.4).
See more: clay-harmonic-analysis-trace-formula, (8.4).
Catalogue: nt-def-the-alternating-sum-kernels-k-p1-p2-x-y-and-k-p1-p2. -/
def alternatingDiagonalKernel (Θ₁ Θ₂ : Set b.support) (K : Set b.support → G → G → ℂ) (x : G) :
    ℂ :=
  alternatingKernel b Θ₁ Θ₂ K x x

section Distribution

variable [MeasurableSpace G] (dx : Measure G)

/-- Arthur's truncated distribution `J^T(f) = ∫_{G(ℚ)\G(𝔸)¹} k^T(x,f) dx` (`dx` on a fundamental
domain, `K Θ = K_P`).
See more: arthur-intro-trace-formula, p. 46, unnumbered (opening of §9).
See more: clay-harmonic-analysis-trace-formula, §9, unnumbered, prose.
Catalogue: nt-def-arthur-s-truncated-distribution-j-t. -/
def truncatedDistribution (K : Set b.support → G → G → ℂ)
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, K Θ (p * y) (p * y) = K Θ y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) : ℂ :=
  ∫ x, truncatedKernel b H₀ Pℚ K hK hH T x ∂dx

end Distribution

section Datum

variable [∀ Θ : Set b.support,
    MeasurableSpace (Module.Dual ℝ (P.rootVanishingSubspace (Subtype.val '' Θ)))]
  (dΛ : ∀ Θ : Set b.support, Measure (Module.Dual ℝ (P.rootVanishingSubspace (Subtype.val '' Θ))))
  (B : Set b.support → Set (G → ℂ))
  (Eis : Set b.support → ∀ Θ : Set b.support,
    (P.rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) → (G → ℂ) → G → ℂ)
  (I : ∀ Θ : Set b.support, (P.rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) →
    (G → ℂ) → G → ℂ)

/-- `k^T_χ(x) = Σ_P (−1)^{dim(A_P/A_G)} Σ_{δ ∈ P(ℚ)\G(ℚ)} K_{P,χ}(δx,δx) τ̂_P(H_P(δx) − T)`:
the truncation of the `χ`-kernels `K_{P,χ} = datumKernel dΛ Θ B (Eis Θ) I` (`B = B_{·,χ}`).  The
Eisenstein series `E^P_{P₁}` in `K_{P,χ}` are sums over `P₁(ℚ)\P(ℚ)`, so they depend on `P`:
`Eis Θ Θ₁ = E^P_{P₁}` for `Θ = Δ₀^P` and `Θ₁ = Δ₀^{P₁}`.
See more: arthur-intro-trace-formula, equation (12.9), §12, p. 67.
Catalogue: nt-def-the-component-k-t-x-of-the-truncated-kernel-and-its-decompos. -/
def truncatedDatumKernel
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, datumKernel dΛ Θ B (Eis Θ) I (p * y) (p * y) =
      datumKernel dΛ Θ B (Eis Θ) I y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) (x : G) : ℂ :=
  truncatedKernel b H₀ Pℚ (fun Θ => datumKernel dΛ Θ B (Eis Θ) I) hK hH T x

variable [MeasurableSpace G] (dx : Measure G)

/-- `J^T_χ(f) = ∫_{G(ℚ)\G(𝔸)¹} k^T_χ(x,f) dx` (`dx` on a fundamental domain), with the Eisenstein
series `Eis Θ` of each `P` as in `truncatedDatumKernel`.
See more: arthur-intro-trace-formula, equation (14.6), p. 80, prose.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, p. 80.
See more: clay-harmonic-analysis-trace-formula, equation (14.6), p. 80.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
def truncatedDatumDistribution
    (hK : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y, datumKernel dΛ Θ B (Eis Θ) I (p * y) (p * y) =
      datumKernel dΛ Θ B (Eis Θ) I y y)
    (hH : ∀ Θ, ∀ p ∈ Pℚ Θ, ∀ y,
      b.parabolicProjection Θ (H₀ (p * y)) = b.parabolicProjection Θ (H₀ y)) (T : N) : ℂ :=
  ∫ x, truncatedDatumKernel b H₀ Pℚ dΛ B Eis I hK hH T x ∂dx

end Datum

/-- A polynomial extension of `T ↦ J(T)` (e.g. `J^T_χ(f)`, `J^T(f)`) from the suitably regular
`T`: a polynomial `poly` in the coordinates `α(T)`, `α ∈ Δ₀`, equal to `J(T)` whenever every
`α(T)` exceeds some `d`.
See more: arthur-intro-trace-formula, equation (14.6), p. 80, prose.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, p. 80.
See more: clay-harmonic-analysis-trace-formula, equation (14.6), p. 80.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
structure RegularPolynomialExtension (J : N → ℂ) where
  /-- The polynomial, in the variables `α ∈ Δ₀`. -/
  poly : MvPolynomial b.support ℂ
  /-- It agrees with `J` at every sufficiently regular `T`. -/
  eventually_eq : ∃ d : ℝ, ∀ T : N, (∀ α : b.support, d < P.toLinearMap (P.root α.1) T) →
    MvPolynomial.eval (fun α : b.support => (P.toLinearMap (P.root α.1) T : ℂ)) poly = J T

variable {b} in
/-- See more: arthur-intro-trace-formula, equation (14.6), p. 80, prose.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, p. 80.
See more: clay-harmonic-analysis-trace-formula, equation (14.6), p. 80.
Catalogue: nt-con-the-component-distributions-j-t-f-and-j-f. -/
def RegularPolynomialExtension.value {J : N → ℂ} (e : RegularPolynomialExtension b J) (T₀ : N) :
    ℂ :=
  MvPolynomial.eval (fun α : b.support => (P.toLinearMap (P.root α.1) T₀ : ℂ)) e.poly

end AutomorphicForm
