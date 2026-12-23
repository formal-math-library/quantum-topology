/-
Smooth relative multicurves of an oriented surface are multicurves.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurveComponents
import Canon.Lemmas.SurfaceDiagram.Multicurve

/-!
# Smooth relative multicurves are multicurves

A link diagram without crossings on a smooth relative multicurve of an oriented surface is a
multicurve: its closed curves bound no smooth disc, so they are not contractible, and its arcs are
not closed curves.

## Main results

* `MixedLemmas.Skein.isMulticurve_of_isSmoothRelMulticurve`: the comparison.
-/

open scoped Manifold ContDiff
open Set Surface _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A link diagram without crossings on a smooth relative multicurve of an oriented surface is a
multicurve. -/
theorem isMulticurve_of_isSmoothRelMulticurve (o : Manifold.Orientation (𝓡∂ 2) F) {B P : Set F}
    {D : SurfaceDiagram B} (h0 : D.crossings = ∅) (hD : IsSmoothRelMulticurve P D.carrier) :
    D.IsMulticurve := by
  refine ⟨h0, fun p hp h => ?_⟩
  have h : IsContractibleCurve (connectedComponentIn D.carrier p) := h
  obtain ⟨-, ⟨h1, h2⟩ | ⟨γ, hγ, -, hinj, -, -, hK⟩⟩ := hD.connectedComponentIn hp
  · have hpK := mem_connectedComponentIn hp
    have h3 := (h1.isSmoothMulticurve h2).not_isContractibleCurve_connectedComponentIn o hpK
    rw [h1.isPreconnected.connectedComponentIn hpK] at h3
    exact h3 h
  · rw [hK] at h
    have h01 : γ 0 ≠ γ 1 := fun e =>
      zero_ne_one (hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
    refine h.isSimpleClosedCurve.not_isPreconnected_diff_pair
      (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
      (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one)) h01 ?_
    rw [← image_pair, ← hinj.image_sdiff_subset (by simp [insert_subset_iff]), Icc_sdiff_both]
    exact isPreconnected_Ioo.image _ (hγ.continuousOn.mono Ioo_subset_Icc_self)

end MixedLemmas.Skein
