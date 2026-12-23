import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Tangent cones of images under split injections
-/

open Filter Topology Set

namespace Canon.Bordism

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- A continuous linear map carries tangent cones into tangent cones. -/
theorem mapsTo_tangentConeAt (L : V →L[ℝ] W) {S : Set V} {T : Set W} (h : MapsTo L S T) (x : V) :
    MapsTo L (tangentConeAt ℝ S x) (tangentConeAt ℝ T (L x)) := fun v hv ↦ by
  obtain ⟨α, F, hF, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
  have := hF
  exact mem_tangentConeAt_of_seq F c (L ∘ d)
    (by simpa using (L.continuous.tendsto 0).comp hd)
    (hmem.mono fun a ha ↦ by simpa using h ha)
    (by simpa [Function.comp_def] using (L.continuous.tendsto v).comp hlim)

/-- Under a split injective continuous linear map, the tangent cone of the image is the image of
the tangent cone. -/
theorem tangentConeAt_image [T2Space W] (L : V →L[ℝ] W) (R : W →L[ℝ] V)
    (hR : ∀ v, R (L v) = v) (S : Set V) (x : V) :
    tangentConeAt ℝ (L '' S) (L x) = L '' tangentConeAt ℝ S x := by
  refine subset_antisymm (fun w hw ↦ ?_)
    ((mapsTo_tangentConeAt L (mapsTo_image _ _) x).image_subset)
  have hback : R w ∈ tangentConeAt ℝ S x := by
    have h : MapsTo R (L '' S) S := by
      rintro _ ⟨v, hv, rfl⟩
      rwa [hR]
    simpa [hR] using mapsTo_tangentConeAt R h (L x) hw
  refine ⟨R w, hback, ?_⟩
  obtain ⟨α, F, hF, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hw
  have := hF
  have hc : IsClosed {u : W | L (R u) = u} :=
    isClosed_eq (L.continuous.comp R.continuous) continuous_id
  refine hc.mem_of_tendsto hlim (hmem.mono fun a ha ↦ ?_)
  obtain ⟨v, -, hv⟩ := ha
  have hda : d a = L (v - x) := by rw [map_sub, hv]; abel
  show L (R (c a • d a)) = c a • d a
  simp only [map_smul, hda, hR]

end Canon.Bordism
