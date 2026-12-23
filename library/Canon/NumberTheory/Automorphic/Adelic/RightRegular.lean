import Canon.NumberTheory.Automorphic.AdelicQuotient
import Canon.NumberTheory.Automorphic.TraceFormula.Kernel
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

section TestFunctions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- `C_c^∞(M)`: the smooth compactly supported complex functions on the manifold `M` (the source:
`M = G(ℝ)`, a real Lie group).
See more: arthur-intro-trace-formula, §2, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §2, unnumbered.
Catalogue: nt-def-space-cc-infty-g-a-of-smooth-compactly-supported-functions-o. -/
def contMDiffCompactSupport : Submodule ℂ (M → ℂ) where
  carrier := {f | ContMDiff 𝓜 𝓘(ℝ, ℂ) ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨(contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp hf.1,
    hf.2.mono (Function.support_const_smul_subset c f)⟩

variable (Gfin : Type*) [TopologicalSpace Gfin]

/-- `C_c^∞(G(𝔸)) = C_c^∞(G(ℝ)) ⊗ C_c^∞(G(𝔸_fin))`, as functions on `G(𝔸) = G(ℝ) × G(𝔸_fin)`
(`M = G(ℝ)`): the span of `(x, y) ↦ f_∞(x) f_fin(y)` with `f_∞` smooth compactly supported and
`f_fin` locally constant compactly supported. Not claimed here: that it is a convolution algebra
inside `C_c(G(𝔸))`.
See more: arthur-intro-trace-formula, §2, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §2, unnumbered.
Catalogue: nt-def-space-cc-infty-g-a-of-smooth-compactly-supported-functions-o. -/
def adelicTensorSmoothCompactSupport : Submodule ℂ (M × Gfin → ℂ) :=
  Submodule.span ℂ (Set.image2 (fun f h p => f p.1 * h p.2)
    (contMDiffCompactSupport 𝓜 M : Set (M → ℂ)) (smoothCompactSupport Gfin : Set (Gfin → ℂ)))

end TestFunctions

namespace TraceFormula

variable {G : Type*} [Group G]

/-- The kernel `K(x,y) = Σ_{γ∈Γ} f(x⁻¹γy)` of `R(f)` on `L²(Γ\H)` (`H = G`).
See more: arthur-intro-trace-formula, §1, unnumbered; equation (1.1), p. 8.
See more: clay-harmonic-analysis-trace-formula, equation (1.1), p. 8.
See more: clay-harmonic-analysis-trace-formula, §1, p. 7-8, prose.
Catalogue: nt-def-the-operator-r-f-and-its-integral-kernel-k-x-y. -/
def automorphicKernel (Γ : Subgroup G) (f : G → ℂ) (x y : G) : ℂ :=
  ∑' γ : Γ, f (x⁻¹ * γ * y)

variable [MeasurableSpace G] (Γ : Subgroup G) (μ : Measure (Quotient (QuotientGroup.rightRel Γ)))
  (hμ : ∀ y, MeasurePreserving (Γ.rightCosetTranslate y) μ μ)

/-- `R(f)φ = ∫_H f(y) R(y)φ dy` on `L²(Γ\H)`, `R = quotientRegularRep Γ μ hμ`, `dy` a measure on
`H = G`.
See more: arthur-intro-trace-formula, §1, unnumbered; equation (1.1), p. 8.
See more: clay-harmonic-analysis-trace-formula, equation (1.1), p. 8.
See more: clay-harmonic-analysis-trace-formula, §1, p. 7-8, prose.
Catalogue: nt-def-the-operator-r-f-and-its-integral-kernel-k-x-y. -/
def integratedQuotientRegularRep (dy : Measure G) (f : G → ℂ) (φ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∫ y, f y • quotientRegularRep Γ μ hμ y φ ∂dy

variable [TopologicalSpace G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- `π` is an automorphic representation of `G = G(𝔸)` (`Γ = G(F)`): a unitary, strongly
continuous, topologically irreducible representation on the Hilbert space `V` that is weakly
contained in the right regular representation `R` on `L²(Γ\G)`: for every `v`, compact `C` and
`ε > 0` there are `w₁, …, wₙ ∈ L²(Γ\G)` with `|⟨π(g)v, v⟩ - Σᵢ ⟨R(g)wᵢ, wᵢ⟩| < ε` on `C`. Not
claimed: the non-unitary analytic continuations of the formal definition.
See more: arthur-intro-trace-formula, §2, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §2, unnumbered.
See more: milne-adt, §8, p.116 (pdf p.124), prose (The general conjecture).
Catalogue: nt-def-automorphic-representation. -/
def _root_.Representation.IsAutomorphic (π : Representation ℂ G V) : Prop :=
  (∀ g v, ‖π g v‖ = ‖v‖) ∧ (∀ v, Continuous fun g => π g v) ∧
    π.IsIrreducibleClosedSubspace ⊤ ∧
    ∀ v : V, ∀ C : Set G, IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (w : Fin n → Lp ℂ 2 μ),
      ∀ g ∈ C, ‖⟪π g v, v⟫_ℂ - ∑ i, ⟪quotientRegularRep Γ μ hμ g (w i), w i⟫_ℂ‖ < ε

end TraceFormula
