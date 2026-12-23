/-
Regular functionals with one field at each point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct

/-!
# Terms with one field at each point

The integrals of graphs give regular functionals whose terms have a point for each field and one
form for all degrees of the fields.  Such functionals are the ones that can be contracted along a
seam.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.HasLogTerms`: such sums.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.HasLogTerms.isLogSum`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N} {c : Fin k → WordKind ι}

/-- A form on configurations of one point for each field, with a constant. -/
abbrev LogTerm (n k : ℕ) (N : Type) : Type :=
  ℂ × Σ D : ℕ, (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ

/-- The functional is a sum of terms with one field at each point, of forms with logarithmic
corners. -/
def HasLogTerms (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    (Φ : FieldFunction n N aPart c) : Prop :=
  ∃ ts : List (LogTerm n k N), (∀ t ∈ ts, IsLogForm t.2.2) ∧
    ∀ q β, Φ q β = (ts.map fun t => t.1 * (formTerm t.2.2).value oN c q β).sum

/-- Sums of such functionals. -/
theorem HasLogTerms.add {Φ Ψ : FieldFunction n N aPart c} (hΦ : HasLogTerms oN c Φ)
    (hΨ : HasLogTerms oN c Ψ) : HasLogTerms oN c fun q β => Φ q β + Ψ q β := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  obtain ⟨us, hus, hw⟩ := hΨ
  refine ⟨ts ++ us, fun t ht => ?_, fun q β => by simp [hv, hw]⟩
  rcases List.mem_append.1 ht with h | h
  exacts [hts t h, hus t h]

/-- Multiples of such functionals. -/
theorem HasLogTerms.const_mul {Φ : FieldFunction n N aPart c} (hΦ : HasLogTerms oN c Φ) (a : ℂ) :
    HasLogTerms oN c fun q β => a * Φ q β := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  refine ⟨ts.map fun t => (a * t.1, t.2), fun t ht => ?_, fun q β => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hts u hu
  · simp only [hv, ← List.sum_map_mul_left, List.map_map, Function.comp_def, mul_assoc]

/-- Finite sums of such functionals. -/
theorem hasLogTerms_finsetSum {α : Type*} (s : Finset α) {Φ : α → FieldFunction n N aPart c}
    (h : ∀ i ∈ s, HasLogTerms oN c (Φ i)) : HasLogTerms oN c fun q β => ∑ i ∈ s, Φ i q β := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Such functionals are regular.** -/
theorem HasLogTerms.isLogSum {Φ : FieldFunction n N aPart c}
    (hΦ : HasLogTerms oN c Φ) : IsLogSum oN c Φ := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  refine ⟨ts.map fun t => { formTerm t.2.2 with weight := t.1 }, fun u hu => ?_, fun q β => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    exact ⟨(hts t ht).1, (hts t ht).2,
      fun q β => isConfigurationIntegrable_integrand
        (t := { formTerm t.2.2 with weight := t.1 }) (hts t ht) _ β⟩
  · rw [hv, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, CornerTerm.value, one_mul, ← mul_assoc]
    rfl

end QuantisationTheory.BVBFV.GluedRegular

end
