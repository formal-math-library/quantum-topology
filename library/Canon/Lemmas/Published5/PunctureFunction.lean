import Canon.Lemmas.Published5.PunctureClasses
import Canon.Published5.CuspFunctionStabilizer

/-!
# Mapping classes and functions of the punctures

A mapping class preserves a function of the punctures when its permutation of the punctures does.
-/

noncomputable section

open Filter Topology Teichmuller Teichmuller.DecoratedSpace
open scoped Manifold ContDiff

namespace Published5

variable {S Sbar X : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}

/-- The extension acts on the punctures by the limits. -/
theorem punctureMap_eq_of_extends (hS : Surface.IsPuncturedSurface j g n) {φ : S ≃ₜ S}
    {φ' : Sbar ≃ₜ Sbar} (h : ∀ x, φ' (j x) = j (φ x)) (q : Puncture j) :
    punctureMap j φ q = ⟨φ' q, notMem_range_of_extends h q.2⟩ :=
  punctureMap_eq hS (((φ'.continuous.tendsto q.1).comp tendsto_comap).congr h)

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- The class of a diffeomorphism preserves a function of the punctures when its permutation of the
punctures does. -/
theorem mk_mem_cuspFunctionStabilizer_iff (hS : Surface.IsPuncturedSurface j g n)
    {lam : Puncture j → X} (φ : Surface.diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk φ : Surface.Mod o ∅) ∈ cuspFunctionStabilizer hS o lam ↔
      ∀ q : Puncture j, lam (punctureMap j (φ : S ≃ₜ S) q) = lam q := by
  constructor
  · rintro ⟨ψ, h, hφ⟩ q
    obtain ⟨ψ', hψ⟩ := exists_homeomorph_extends hS (ψ : S ≃ₜ S)
    rw [punctureMap_eq_of_mk_eq hS hφ.symm, punctureMap_eq_of_extends hS hψ]
    exact h ψ' hψ q _ rfl
  · refine fun h => ⟨φ, fun φ' hφ' P Q hQ => ?_, rfl⟩
    rw [← h P, punctureMap_eq_of_extends hS hφ']
    exact congrArg lam (Subtype.ext hQ.symm)

/-- Every mapping class preserves a constant function of the punctures. -/
theorem cuspFunctionStabilizer_eq_top (hS : Surface.IsPuncturedSurface j g n)
    {lam : Puncture j → X} (h : ∀ P Q, lam P = lam Q) : cuspFunctionStabilizer hS o lam = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
    exact (mk_mem_cuspFunctionStabilizer_iff hS φ).2 fun q => h _ q

end Published5
