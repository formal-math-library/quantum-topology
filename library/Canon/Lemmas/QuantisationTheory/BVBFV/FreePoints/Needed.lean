/-
Regular functionals need points without a field.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.ScaleLog

/-!
# Points without a field are needed

A term of a regular functional has a smooth form, and some of its points may carry no field.  With
a field at every point the terms give fewer functionals, on every closed manifold of positive
dimension: two fields on one part of it, integrated against the scale of their points times its
logarithm, are a regular functional and no sum of such terms.

## Main results

* `QuantisationTheory.BVBFV.exists_isConfigurationSum_ne_of_surjective_place`: **points without a
  field are needed.**
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- **Points without a field are needed**: a regular functional of two fields on one part of a
closed manifold of positive dimension is no sum of terms in which every point carries a field. -/
theorem exists_isConfigurationSum_ne_of_surjective_place {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    {ι : Type} (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0) {aPart : Set N}
    (hA : IsClopen aPart) {c : Fin 2 → WordKind ι} {x : N}
    (hx : ∀ a, x ∈ bif (c a).1 then aPart else aPartᶜ) :
    ∃ Φ : FieldFunction n N aPart c, IsConfigurationSum oN c Φ ∧
      ∀ ts : List (ConfigurationTerm n N 2), (∀ t ∈ ts, Surjective t.place) →
        Φ ≠ fun q β => (ts.map fun t => t.value oN c q β).sum := by
  obtain ⟨γ, hγ, hmem⟩ := exists_isFreeForm_notMem_smoothSpan oN hn hA hx
  refine ⟨placedValue oN id γ c, isConfigurationSum_placed hγ c, fun ts hts h => hmem ?_⟩
  rw [h]
  clear h
  induction ts with
  | nil => exact zero_mem _
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_mem ?_ (ih fun u hu => hts u (List.mem_cons_of_mem t hu))
    have h : t.value oN c = t.weight • placedValue (aPart := aPart) oN t.place t.kernel c :=
      funext₂ fun _ _ => mul_assoc _ _ _
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, _, t.place, t.kernel, hts t List.mem_cons_self, t.isSmooth, rfl⟩)

end QuantisationTheory.BVBFV

end
