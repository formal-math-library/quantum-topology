/-
Forms with logarithmic corners cut off outside a product of clopen sets.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Gluing
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutting off forms on configurations

A form with logarithmic corners, made zero outside the configurations whose points lie in given
clopen sets, has logarithmic corners.

## Main results

* `QuantisationTheory.BVBFV.IsLogForm.indicator`
-/

open Function Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m q D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {γ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ}

open Classical in
omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The indicator of a clopen set of a compact space embedded in a Euclidean space extends
smoothly. -/
theorem exists_contDiff_indicator {ε : N → EuclideanSpace ℝ (Fin D)} (hε : Topology.IsEmbedding ε)
    {V : Set N} (hV : IsClopen V) : ∃ g : EuclideanSpace ℝ (Fin D) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, g (ε x) = if x ∈ V then 1 else 0 := by
  obtain ⟨g, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n := ⊤)
    (hV.compl.1.isCompact.image hε.continuous).isClosed (hV.1.isCompact.image hε.continuous).isClosed
    ((disjoint_image_iff hε.injective).2 disjoint_compl_left)
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  split_ifs with hx
  exacts [h1 (mem_image_of_mem ε hx), h0 (mem_image_of_mem ε hx)]

open Classical in
/-- **A form with logarithmic corners, cut off outside a product of clopen sets.** -/
theorem IsLogForm.indicator (hγ : IsLogForm γ) {V : Fin m → Set N} (hV : ∀ a, IsClopen (V a)) :
    IsLogForm fun y => if ∀ a, y a ∈ V a then γ y else 0 := by
  have hc : (formTerm fun y => if ∀ a, y a ∈ V a then γ y else 0).HasLogarithmicCorners :=
    fun D ε h₁ h₂ h₃ => by
      obtain ⟨J, p, Θ, hΘ, he⟩ := hγ.2 D ε h₁ h₂ h₃
      choose g hg hgε using fun a => exists_contDiff_indicator h₂ (hV a)
      refine ⟨J, p, fun j z => (∏ a, g a (z.1 a)) • Θ j z, fun j => ?_, fun y hy w => ?_⟩
      · exact (contDiff_prod fun a _ => (hg a).comp
          ((contDiff_apply ℝ _ a).comp contDiff_fst)).smul (hΘ j)
      · have h : ∀ j, blowupPullback ε (fun z => (∏ a, g a (z.1 a)) • Θ j z) y w =
            (if ∀ a, y a ∈ V a then 1 else 0) * blowupPullback ε (Θ j) y w := fun j => by
          have hp : ∏ a, g a (ε (y a)) = if ∀ a, y a ∈ V a then (1 : ℝ) else 0 := by
            simp [hgε, Finset.prod_boole]
          rw [← hp]
          rfl
        simp only [h]
        split_ifs with hy'
        · simpa using he y hy w
        · simp
  exact ⟨isSmooth_of_hasLogarithmicCorners hc, hc⟩

end QuantisationTheory.BVBFV

end
