/-
Integrals for the volume of a frame along coordinates.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume

/-!
# Integrals along coordinates

Let `Φ` carry the coordinate fields of an open set of `ι → ℝ` to a frame changed by matrices of
determinant one in absolute value.  On a set on which it is injective it carries Lebesgue measure
to the volume of the frame, so integrals over the image are integrals over the set.

## Main results

* `Manifold.map_restrict_eq_frameVolume`: the measures.
* `Manifold.setIntegral_image_of_coordinateMap`: the integrals.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {Φ : (ι → ℝ) → M} {O : Set (ι → ℝ)}
  (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O)
  (hΦ : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, ι → ℝ) I Φ y) {A : M → Matrix ι ι ℝ}
  (hA : ∀ x, |(A x).det| = 1)
  (hd : ∀ y ∈ O, ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I Φ y (Pi.single i 1) = ∑ j, A (Φ y) i j • e j (Φ y))
  {S : Set (ι → ℝ)} (hS : MeasurableSet S) (hSO : S ⊆ O) (hinj : InjOn Φ S)
include he hO hΦ hA hd hS hSO hinj

/-- **The measures**: Lebesgue measure on the set goes to the volume of the frame on its image. -/
theorem map_restrict_eq_frameVolume :
    AEMeasurable Φ (volume.restrict S) ∧
      (volume.restrict S).map Φ = (frameVolume e).restrict (Φ '' S) := by
  have hcont : ContinuousOn Φ O := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  have hm : AEMeasurable Φ (volume.restrict S) := (hcont.mono hSO).aemeasurable hS
  refine ⟨hm, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply' hS,
    Measure.restrict_apply ht, inter_comm (Φ ⁻¹' t), inter_comm t, ← image_inter_preimage]
  refine (frameVolume_image_of_coordinateMap he hO hΦ hA hd ?_
    (inter_subset_left.trans hSO) (hinj.mono inter_subset_left)).symm
  rw [← Subtype.image_preimage_coe]
  exact hS.subtype_image
    ((continuousOn_iff_continuous_domRestrict.1 (hcont.mono hSO)).measurable ht)

/-- **The integrals**: over the image they are those over the set. -/
theorem setIntegral_image_of_coordinateMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → V} (hg : AEStronglyMeasurable g ((frameVolume e).restrict (Φ '' S))) :
    ∫ x in Φ '' S, g x ∂frameVolume e = ∫ y in S, g (Φ y) := by
  obtain ⟨hm, heq⟩ := map_restrict_eq_frameVolume he hO hΦ hA hd hS hSO hinj
  rw [← heq] at hg ⊢
  exact integral_map hm hg

/-- Integrability on the image is integrability on the set. -/
theorem integrableOn_image_of_coordinateMap {V : Type*} [NormedAddCommGroup V]
    {g : M → V} (hg : AEStronglyMeasurable g ((frameVolume e).restrict (Φ '' S))) :
    IntegrableOn g (Φ '' S) (frameVolume e) ↔ IntegrableOn (fun y => g (Φ y)) S := by
  obtain ⟨hm, heq⟩ := map_restrict_eq_frameVolume he hO hΦ hA hd hS hSO hinj
  rw [← heq] at hg
  rw [IntegrableOn, ← heq]
  exact integrable_map_measure hg hm

end Manifold

end
