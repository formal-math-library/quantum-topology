import Canon.NumberTheory.Automorphic.TraceFormula.Coarse
import Canon.NumberTheory.Automorphic.TraceFormula.Kernel
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Basic

noncomputable section

open MeasureTheory

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Hilbert–Schmidt norm `|A|_HS = √(Σ_i ‖A e_i‖²)` of a Hilbert–Schmidt operator
(`ContinuousLinearMap.IsHilbertSchmidt`) on a Hilbert space, `(e_i)` a Hilbert basis. The basis is
chosen once for the space, and every other one gives the same value; the value is `0` when the sum
diverges. For a normal operator it is `√(Σ_i |λ_i|²)` over the eigenvalues, each with its
multiplicity, the form in which the page writes it.
See more: getz-hahn, Definition 12.7, p. 60.
Catalogue: nt-def-hilbert-schmidt-operator. -/
def hilbertSchmidtNorm [CompleteSpace V] (A : V →L[ℂ] V) : ℝ :=
  √(∑' i, ‖A ((exists_hilbertBasis ℂ V).choose_spec.choose i)‖ ^ 2)

/-- The trace `tr A = Σ_i λ_i` of an operator of trace class (`ContinuousLinearMap.IsTraceClass`),
written without a basis as `Σ_λ m(λ) · λ` with `m(λ)` the algebraic multiplicity
`dim ⋃_N ker(A - λ)^N` (Lidskii's trace; `LinearMap.trace` when `V` is finite-dimensional, also for
`A` not diagonalisable).
See more: getz-hahn, Definition 12.7, p. 60.
Catalogue: nt-def-trace-class-operator. -/
def spectralTrace (A : V →L[ℂ] V) : ℂ :=
  ∑' lam : ℂ, (Module.finrank ℂ (Module.End.maxGenEigenspace (A : V →ₗ[ℂ] V) lam) : ℂ) * lam

end ContinuousLinearMap

namespace TraceFormula

variable {H V : Type*} [Group H] [MeasurableSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- `π(f) = ∫_H f(y) π(y) dy`, i.e. `π(f) v = ∫_H f(y) π(y) v dy` (`dy = μ`), for `π` isometric
and each `y ↦ f(y) π(y) v` integrable; `‖π(f)‖ ≤ ∫_H |f|`.
See more: clay-harmonic-analysis-trace-formula, equation (1.5), p. 9.
See more: arthur-intro-trace-formula, equation (1.5), p. 9.
Catalogue: nt-def-irreducible-character-of-f. -/
def integratedOperator (μ : Measure H) (π : H →* (V →L[ℂ] V)) (hπ : ∀ y v, ‖π y v‖ = ‖v‖)
    (f : H → ℂ) (hf : ∀ v, Integrable (fun y => f y • π y v) μ) : V →L[ℂ] V :=
  ({ toFun := fun v => ∫ y, f y • π y v ∂μ
     map_add' := fun v w => by
       simp only [map_add, smul_add]
       exact integral_add (hf v) (hf w)
     map_smul' := fun c v => by
       simp only [map_smul, smul_comm (f _) c, RingHom.id_apply]
       exact integral_smul c _ } : V →ₗ[ℂ] V).mkContinuous (∫ y, ‖f y‖ ∂μ) fun v => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul, hπ]
    exact integral_mul_const _ _

/-- The irreducible character `f_H(π) = tr π(f) = tr(∫_H f(y) π(y) dy)` of `π` at the test
function `f`, the trace counting eigenvalues of `π(f)` with algebraic multiplicity.
See more: clay-harmonic-analysis-trace-formula, equation (1.5), p. 9.
See more: arthur-intro-trace-formula, equation (1.5), p. 9.
Catalogue: nt-def-irreducible-character-of-f. -/
def irreducibleCharacter (μ : Measure H) (π : H →* (V →L[ℂ] V)) (hπ : ∀ y v, ‖π y v‖ = ‖v‖)
    (f : H → ℂ) (hf : ∀ v, Integrable (fun y => f y • π y v) μ) : ℂ :=
  (integratedOperator μ π hπ f hf).spectralTrace

end TraceFormula

namespace Representation

variable {k X M : Type*} [Field k] [Group X] [AddCommGroup M] [Module k M]

/-- The `κ`-isotypic component `M_κ` of `(ρ, M)` for a character `κ : X → kˣ`: the `m` with
`(ρ(α) - κ(α))^N m = 0` for every `α ∈ X` and some `N` (`N` may depend on `α`), the summand of
`M = ⊕_κ M_κ` on which each `α` acts with the single eigenvalue `κ(α)`.
See more: ngo-lemme-fondamental, §7.2, unnumbered, p. 114.
Catalogue: nt-def-isotypic-decomposition. -/
def genIsotypicComponent (ρ : Representation k X M) (κ : X →* kˣ) : Submodule k M :=
  ⨅ α, Module.End.maxGenEigenspace (ρ α) (κ α : k)

end Representation
