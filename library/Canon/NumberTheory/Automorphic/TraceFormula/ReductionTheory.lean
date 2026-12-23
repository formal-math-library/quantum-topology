import Canon.NumberTheory.Automorphic.TraceFormula.Cone
import Canon.NumberTheory.Automorphic.TraceFormula.Kernel
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

noncomputable section

open MeasureTheory NumberField
open scoped Manifold

namespace AutomorphicForm

variable {G : Type*} [Group G]

/-- The height `‖x‖ = ‖r x‖` on `G(𝔸)` along `r : G →* GL(m, 𝔸)`, where on `GL(m, 𝔸)`
`‖y‖ = ∏_v ‖y_v‖_v` with `‖y_∞‖_∞ = (Σ_{i,j} |y_{ij,∞}|²)^{1/2}` and
`‖y_p‖_p = max_{i,j} |y_{ij,p}|_p` (`r = id`: the height of `GL(m, 𝔸)`).
See more: arthur-intro-trace-formula, §13, unnumbered, p. 70.
See more: clay-harmonic-analysis-trace-formula, §13, p. 70, prose (equation (13.1) and surrounding
text).
Catalogue: nt-def-height-function-on-adelic-points. -/
def adelicHeight {m : ℕ} [NeZero m] (r : G →* GL (Fin m) (AdeleRing ℤ ℚ)) (x : G) : ℝ :=
  (∏ᶠ v : InfinitePlace ℚ,
      √(∑ i, ∑ j, ‖((r x : Matrix (Fin m) (Fin m) (AdeleRing ℤ ℚ)) i j).1 v‖ ^ 2)) *
    ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum ℤ, Finset.univ.sup' Finset.univ_nonempty
      fun ij : Fin m × Fin m =>
        ‖((r x : Matrix (Fin m) (Fin m) (AdeleRing ℤ ℚ)) ij.1 ij.2).2 v‖

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (b : P.Base) (H₀ : G → N) (A K : Subgroup G)

/-- The Siegel set `S^P(T₁, ω) = {pak | p ∈ ω, a ∈ A₀(ℝ)⁰, k ∈ K, β(H_{P₀}(a) − T₁) > 0, β ∈ Δ₀^P}`
(`Θ = Δ₀^P`, `τ_{P₀}^P(H_{P₀}(a) − T₁) = 1`); `Θ = univ` gives `S^G(T₁, ω)`.
See more: arthur-intro-trace-formula, §8, p. 37, prose.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered.
Catalogue: nt-def-siegel-set, nt-def-siegel-sets-and-truncation-attached-to-a-standard-parabolic. -/
def siegelSet (Θ : Set b.support) (T₁ : N) (ω : Set G) : Set G :=
  {x | ∃ p ∈ ω, ∃ a ∈ A, ∃ k ∈ K, x = p * a * k ∧
    b.relativeChamberIndicator ∅ Θ (H₀ a - T₁) = 1}

open Classical in
/-- The truncated Siegel set `S^P(T₁, T, ω) = {x ∈ S^P(T₁, ω) | ϖ(H_{P₀}(x) − T) ≤ 0, ϖ ∈ Δ̂₀^P}`,
`ϖ_α^P = Σ_{β ∈ Θ} (C_Θ⁻¹)_{αβ} β`; `Θ = univ` gives `S^G(T₁, T, ω)`.
See more: arthur-intro-trace-formula, §8, p. 37, prose.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered.
Catalogue: nt-def-truncated-siegel-set-s-g-t-1-t-and-the-function-f-g-x-t,
nt-def-siegel-sets-and-truncation-attached-to-a-standard-parabolic. -/
def truncatedSiegelSet (Θ : Set b.support) (T₁ T : N) (ω : Set G) : Set G :=
  {x | x ∈ siegelSet b H₀ A K Θ T₁ ω ∧ ∀ i : Θ, ∑ j : Θ,
    ((b.cartanMatrixIn ℝ).submatrix Subtype.val Subtype.val)⁻¹ i j *
      P.toLinearMap (P.root j.1.1) (H₀ x - T) ≤ 0}

open Classical in
/-- `F^P(x, T)`: the characteristic function of the image of `S^P(T₁, T, ω)` in `P(ℚ)\G(𝔸)`
(`Γ = P(ℚ)`), i.e. `1` when `γx ∈ S^P(T₁, T, ω)` for some `γ ∈ Γ`; `Θ = univ`, `Γ = G(ℚ)` gives
`F^G(x, T)`.
See more: arthur-intro-trace-formula, §8, p. 37, prose.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered.
Catalogue: nt-def-truncated-siegel-set-s-g-t-1-t-and-the-function-f-g-x-t,
nt-def-siegel-sets-and-truncation-attached-to-a-standard-parabolic. -/
def truncationIndicator (Γ : Subgroup G) (Θ : Set b.support) (T₁ T : N) (ω : Set G) (x : G) :
    ℝ :=
  if ∃ γ ∈ Γ, γ * x ∈ truncatedSiegelSet b H₀ A K Θ T₁ T ω then 1 else 0

/-- `G_P(T) = {x ∈ P(ℚ)\G(𝔸) | F^P(x, T) = 1, τ_P(H_P(x) − T) = 1}` (`ΓP = P(ℚ)`), as a subset of
`Γ\G(𝔸)`: `Γ = P(ℚ)` gives `G_P(T)`, `Γ = G(ℚ)` its image `G^P(T)`.
See more: arthur-intro-trace-formula, §8, p. 38-39, prose.
See more: clay-harmonic-analysis-trace-formula, §8, unnumbered, prose.
Catalogue: nt-def-the-sets-g-p-t-and-g-p-t. -/
def truncatedParabolicSet (ΓP Γ : Subgroup G) (Θ : Set b.support) (T₁ T : N) (ω : Set G) :
    Set (Quotient (QuotientGroup.rightRel Γ)) :=
  {q | ∃ x, Quotient.mk _ x = q ∧ truncationIndicator b H₀ A K ΓP Θ T₁ T ω x = 1 ∧
    b.chamberIndicator Θ (H₀ x - T) = 1}

/-- `φ` on `Γ\G(𝔸)` (`Γ = G(ℚ)`) is rapidly decreasing: for every `n` and every Siegel set
`S^G(T₁, ω)` (`ω ⊆ U = N_{P₀}(𝔸)M_{P₀}(𝔸)¹` compact) there is `C` with `|φ(x)| ≤ C‖x‖^{-n}` on
`S^G(T₁, ω) ∩ G(𝔸)¹` (`G₁ = G(𝔸)¹`).
See more: arthur-intro-trace-formula, §13, unnumbered, p. 70.
See more: clay-harmonic-analysis-trace-formula, §13, p. 70, prose.
Catalogue: nt-def-rapidly-decreasing-automorphic-function. -/
def IsRapidlyDecreasing [TopologicalSpace G] (U : Set G) (G₁ Γ : Subgroup G) {m : ℕ} [NeZero m]
    (r : G →* GL (Fin m) (AdeleRing ℤ ℚ)) (φ : Quotient (QuotientGroup.rightRel Γ) → ℂ) : Prop :=
  ∀ (n : ℕ) (T₁ : N) (ω : Set G), ω ⊆ U → IsCompact ω → ∃ C : ℝ,
    ∀ x ∈ siegelSet b H₀ A K Set.univ T₁ ω, x ∈ G₁ →
      ‖φ (Quotient.mk _ x)‖ ≤ C * (adelicHeight r x ^ n)⁻¹

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] (ι : Ginf →* G) {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
  (j : Gfin →* G)

/-- `φ ∈ C^∞(G(ℚ)\G(𝔸)¹)` (`G = G(𝔸)¹`, `Γ = G(ℚ)`) is uniformly tempered: there is `N₀` such that
for every left invariant differential operator `X = X₁ ⋯ X_k` on `G(ℝ)¹` some `c_X` has
`|(Xφ)(x)| ≤ c_X ‖x‖^{N₀}` for every `x ∈ G(𝔸)¹`.
See more: arthur-intro-trace-formula, §13, unnumbered, p. 70.
See more: clay-harmonic-analysis-trace-formula, §13, pp. 70-71, prose.
Catalogue: nt-def-uniformly-tempered-automorphic-function. -/
def IsUniformlyTempered (Γ : Subgroup G) {m : ℕ} [NeZero m] (r : G →* GL (Fin m) (AdeleRing ℤ ℚ))
    (φ : G → ℂ) : Prop :=
  φ ∈ contMDiffFunctions Γ 𝓜 ι j ⊤ ∧ ∃ N₀ : ℕ, ∀ l : List E, ∃ c : ℝ, ∀ x,
    ‖l.foldr (fun X ψ y => (mfderiv 𝓜 𝓘(ℝ, ℂ) (fun g => ψ (y * ι g)) 1 X : ℂ)) φ x‖ ≤
      c * adelicHeight r x ^ N₀

/-- The map `N_P(ℚ)\N_P(𝔸) → G(ℚ)\G(𝔸)` that the inclusion of `U = N_P(𝔸)` induces, for `Γ = G(ℚ)`
and `N_P(ℚ) = U ∩ Γ`.
See more: arthur-intro-trace-formula, equation (12.1), §12, p. 64.
See more: clay-harmonic-analysis-trace-formula, §12, equation (12.1), p. 64.
Catalogue: nt-def-cusp-form-cuspidal-function. -/
def unipotentCosetMap (Γ U : Subgroup G) :
    Quotient (QuotientGroup.rightRel (Γ.subgroupOf U)) → Quotient (QuotientGroup.rightRel Γ) :=
  Quotient.map' (↑) fun _ _ h =>
    QuotientGroup.rightRel_apply.2 (Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1 h))

/-- `L²_cusp(Γ\G)` (`G = G(𝔸)¹`, `Γ = G(ℚ)`): the `φ ∈ L²(Γ\G, μ)` with `∫ φ(nx) dn = 0` over the
quotient `N_P(ℚ)\N_P(𝔸)` for `dx`-almost every `x` and every proper standard `P` (`Θ ≠ univ`). Here
`N_P(𝔸) = Nu Θ`, `N_P(ℚ) = Nu Θ ∩ Γ`, and `dn Θ` is the invariant measure on the quotient, which is
compact. The source writes the integral over `N_P(𝔸)`, where `n ↦ φ(nx)` is periodic under `N_P(ℚ)`
and not integrable.
See more: arthur-intro-trace-formula, equation (12.1), §12, p. 64.
See more: clay-harmonic-analysis-trace-formula, §12, equation (12.1), p. 64.
Catalogue: nt-def-cusp-form-cuspidal-function. -/
def cuspidalFunctions [MeasurableSpace G] (Γ : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel Γ))) (dx : Measure G)
    (Nu : Set b.support → Subgroup G)
    (dn : ∀ Θ, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf (Nu Θ))))) :
    Set (Lp ℂ 2 μ) :=
  {φ | ∀ Θ : Set b.support, Θ ≠ Set.univ → ∀ᵐ x ∂dx,
    ∫ n, φ (Γ.rightCosetTranslate x (unipotentCosetMap Γ (Nu Θ) n)) ∂dn Θ = 0}

end AutomorphicForm
