/-
Functional derivatives lead out of the functionals with smooth forms and a field at every point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Inserted
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.ScaleLog

/-!
# Smooth forms with a field at every point do not admit functional derivatives

A simple operator without fields, `∫ θ δ/δ[𝔸^I]`, leaves a point of a functional without a field.
The form left by integrating the point out need not be smooth.  So on every closed manifold of
positive dimension such an operator sends a functional given by smooth forms with a field at every
point to one that is not of this kind.

## Main results

* `QuantisationTheory.BVBFV.exists_fieldDerivative_notMem_smoothSpan`: **the operator.**
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **Functional derivatives lead out of the functionals given by smooth forms with a field at every
point**, on every closed manifold of positive dimension. -/
theorem exists_fieldDerivative_notMem_smoothSpan {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    [Nonempty N] {ι : Type} [Nonempty ι] (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0)
    {aPart : Set N} (hA : IsClopen aPart) :
    ∃ (k : ℕ) (c₀ : WordKind ι) (c : Fin k → WordKind ι) (r : ℕ)
      (θ : KindForms n N aPart (c₀.inDegree r)), ∃ Φ ∈ smoothSpan oN (Fin.cons c₀ c),
        fieldDerivative θ Φ ∉ smoothSpan oN c := by
  by_contra! H
  obtain ⟨x⟩ := ‹Nonempty N›
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨b, hb⟩ : ∃ b : Bool, x ∈ bif b then aPart else aPartᶜ := by
    by_cases hx : x ∈ aPart
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  obtain ⟨γ, hγ, h⟩ := exists_isFreeForm_notMem_smoothSpan oN hn hA
    (c := fun _ => (b, ⟨[i], List.cons_ne_nil _ _⟩)) fun _ => hb
  exact h ((isConfigurationSum_iff_forall_fieldDerivative hA).1 (isConfigurationSum_placed hγ _)
    (fun _ c => smoothSpan oN c) (fun _ _ => le_rfl) H)

end QuantisationTheory.BVBFV

end
