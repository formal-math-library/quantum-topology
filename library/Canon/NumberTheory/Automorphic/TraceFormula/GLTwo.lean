import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Global
import Canon.RepresentationTheory.Lie.RelativeCohomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.InfiniteSum.Defs

noncomputable section

open scoped NNReal TensorProduct DirectSum

namespace TraceFormula

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- (29.24) The decomposition `J(f) = Σ_{t ≥ 0} J_t(f)` of a linear form `J` on `H = H(G, V, ζ)`
by the spectral parameter `t ∈ ℝ≥0`: for every `f`, the family `t ↦ J_t(f)` is (absolutely)
summable with sum `J(f)`. (29.24(a)) is this for `J = I^E`, `J_t = I^E_t`
(`gradedEndoscopicLinearForm`); (29.24(b)) for `J = S^G`, `J_t = S^G_t`
(`gradedStableLinearForm`).
See more: arthur-intro-trace-formula, §29, p. 230, equations (29.24(a))-(29.24(b)).
Catalogue: nt-con-decomposition-of-i-e-f-and-s-g-f-by-the-spectral-parameter-t. -/
def HasSpectralExpansion (J : Module.Dual ℂ H) (Jt : ℝ≥0 → Module.Dual ℂ H) : Prop :=
  ∀ f, HasSum (fun t => Jt t f) (J f)

/-- The linear functional `λ_M : H^•(Y_M, ℂ) → ℂ` projecting the graded cohomology
`H^•(Y_M, ℂ) = ⨁_i H^i` onto its top-degree summand `H^{2s}(Y_M, ℂ)`, identified with `ℂ` by
`e`, where `s = dim Y_M = dim(A_M/A_G)`.
See more: clay-harmonic-analysis-trace-formula, §24.6.
Catalogue: nt-def-linear-functional-m-on-h-y-m-c. -/
def topDegreeFunctional {Hq : ℕ → Type*} [∀ i, AddCommGroup (Hq i)] [∀ i, Module ℂ (Hq i)]
    (s : ℕ) (e : Hq (2 * s) ≃ₗ[ℂ] ℂ) : Module.Dual ℂ (⨁ i, Hq i) :=
  e.toLinearMap ∘ₗ DirectSum.component ℂ ℕ Hq (2 * s)

/-- `λ_M(x) = e(x_{2s})`: `λ_M` evaluates the identification `e` on the degree-`2s` component.
See more: clay-harmonic-analysis-trace-formula, §24.6.
Catalogue: nt-def-linear-functional-m-on-h-y-m-c. -/
@[simp]
theorem topDegreeFunctional_apply {Hq : ℕ → Type*} [∀ i, AddCommGroup (Hq i)]
    [∀ i, Module ℂ (Hq i)] (s : ℕ) (e : Hq (2 * s) ≃ₗ[ℂ] ℂ) (x : ⨁ i, Hq i) :
    topDegreeFunctional s e x = e (x (2 * s)) :=
  rfl

end TraceFormula

namespace LieModule

variable (L V W : Type*) [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

/-- The Euler characteristic `χ_µ(π) = Σ_q (-1)^q dim H^q(𝔤, K; π ⊗ µ)` of the
`(𝔤, K)`-cohomology of `π ⊗ µ`, for a `(𝔤, K)`-module `π` (`V`, with `K` acting by `ρ`), a
finite-dimensional representation `µ` (`W`, with `K` acting by `σ`), `𝔨 = Lie K` and
`Ad : K → End(𝔤)`. It is Mathlib's `GradedObject.eulerChar` for the cochain shape
`ComplexShape.up ℕ` (sign `(-1)^q` in degree `q`), a `finsum` over all `q ≥ 0`; for
finite-dimensional `𝔤` only the degrees `q ≤ dim 𝔤` contribute.
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered, p. 165.
See more: arthur-intro-trace-formula, p. 165, unnumbered.
Catalogue: nt-def-euler-characteristic-of-g-k-cohomology. -/
def gKEulerCharacteristic (𝔨 : LieSubalgebra ℂ L) {K : Type*} [Group K]
    (Ad : K →* Module.End ℂ L) (ρ : Representation ℂ K V) (σ : Representation ℂ K W) : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℕ)
    (fun q => ModuleCat.of ℂ (gKCohomology ℂ L (V ⊗[ℂ] W) 𝔨 Ad (ρ.tprod σ) q))

end LieModule
