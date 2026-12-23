/-
The perfect pairing of real relative cohomology with integral relative homology.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# Real classes as homomorphisms on relative homology

The relative cycles of a pair `(X, S)` modulo boundaries and chains in `S` form the integral
relative homology.  A real class of `(X, S)` is the same as a homomorphism of this group to `ℝ`,
by evaluation.

## Main definitions

* `AlgebraicTopology.relativeTrivialCycles X S q`: the chains in `S` and the boundaries.

## Main results

* `AlgebraicTopology.relativeCohomology.existsUnique_evalChain_eq`: the pairing is perfect.
-/

open SingularSubdivision

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace AlgebraicTopology

variable (X : Type u) [TopologicalSpace X] (S : Set X) (q : ℕ)

/-- The relative cycles which are trivial in relative homology: sums of chains in `S` and
boundaries. -/
def relativeTrivialCycles : Submodule ℤ (singularChain X q) :=
  singularChainsIn X S q ⊔ LinearMap.range (singularChainBoundary X (q + 1))

variable {X S q}

/-- A boundary is a relative cycle. -/
theorem relativeTrivialCycles_le : relativeTrivialCycles X S q ≤ relativeCycles X S q := by
  refine sup_le (singularChainsIn_le_relativeCycles S q) ?_
  rintro _ ⟨w, rfl⟩
  rw [mem_relativeCycles]
  cases q with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    erw [singularChainBoundary_singularChainBoundary_succ]
    exact Submodule.zero_mem _

/-- **The pairing of real classes with relative homology is perfect**: a homomorphism on relative
cycles which vanishes on the trivial ones is the evaluation of exactly one class. -/
theorem relativeCohomology.existsUnique_evalChain_eq
    (l : relativeCycles X S q →ₗ[ℤ] ℝ)
    (hl : ∀ z : relativeCycles X S q, (z : singularChain X q) ∈ relativeTrivialCycles X S q →
      l z = 0) :
    ∃! ξ : relativeCohomology ℝ X ℝ S q,
      ∀ z : relativeCycles X S q, relativeCohomology.evalChain ℝ ℝ z.1 z.2 ξ = l z := by
  have hA : Module.Baer ℤ ℝ := Module.Baer.of_divisible ℝ
  obtain ⟨φ, hφS, hφd, hφ⟩ := exists_isVanishingOn_cocycle_eq (R := ℝ) hA l
    (fun z hz => hl z (Submodule.mem_sup_left hz))
    fun w z hz => hl z (Submodule.mem_sup_right ⟨w, hz.symm⟩)
  have hmem : φ ∈ relativeCocycles ℝ X ℝ S q :=
    mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 hφS, hφd⟩
  refine ⟨Submodule.Quotient.mk ⟨φ, hmem⟩,
    fun z => (relativeCohomology.evalChain_mk _ _ ⟨φ, hmem⟩).trans (hφ z), fun ξ hξ => ?_⟩
  obtain ⟨⟨ψ, hψ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  have hzero : ∀ z ∈ relativeCycles X S q, Finsupp.linearCombination ℤ (ψ - φ) z = 0 := by
    intro z hz
    rw [← cochainEval_apply (R := ℝ) z (ψ - φ), map_sub, cochainEval_apply, cochainEval_apply,
      hφ ⟨z, hz⟩]
    exact sub_eq_zero.2 ((relativeCohomology.evalChain_mk z hz ⟨ψ, hψ⟩).symm.trans (hξ ⟨z, hz⟩))
  rw [Submodule.Quotient.eq]
  show ψ - φ ∈ relativeCoboundaries ℝ X ℝ S q
  cases q with
  | zero => rw [eq_zero_of_forall_relativeCycles hzero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨χ, hχ, e⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) hA hzero
    exact ⟨χ, mem_relativeCochains_iff_forall.2 hχ, e⟩

/-- A class vanishes on the trivial relative cycles. -/
theorem relativeCohomology.evalChain_eq_zero_of_mem_trivial (ξ : relativeCohomology ℝ X ℝ S q)
    (z : relativeCycles X S q) (hz : (z : singularChain X q) ∈ relativeTrivialCycles X S q) :
    relativeCohomology.evalChain ℝ ℝ z.1 z.2 ξ = 0 := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨hφc, hφd⟩ := mem_relativeCocycles_iff.1 hφ
  refine (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).trans ?_
  obtain ⟨a, ha, b, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 hz
  have e₁ := linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1) (η := φ) w
  rw [show singularCoboundaryTo ℝ X ℝ (q + 1) φ = singularCoboundary ℝ X ℝ q φ from rfl,
    hφd] at e₁
  erw [← e, map_add, linearCombination_eq_zero_of_mem_relativeCochains hφc ha, ← e₁, zero_add]
  simp

end AlgebraicTopology
