/-
Elementary facts on the image of a glued surface.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Extend
import Canon.StableMappingClass.Stability

/-!
# The image of a glued surface

Along an orientation-preserving closed embedding `e : S → X` of surfaces the differential is
bijective, the frontier of the image is the image of boundary points, and a map that is `f` on the
image and the identity off it is the extension of `f` by the identity.

## Main results

* `StableMappingClass.bijective_mfderiv_of_preserves`
* `StableMappingClass.frontier_range_subset`
* `StableMappingClass.eq_extendMap`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X} {e : S → X}

/-- The differential of an orientation-preserving map is bijective. -/
theorem bijective_mfderiv_of_preserves (heo : o.Preserves o' e) (x : S) :
    Bijective (mfderiv (𝓡∂ 2) I' e x) := by
  obtain ⟨A, hA, -⟩ := heo x
  have h : ⇑(mfderiv (𝓡∂ 2) I' e x) = ⇑A := funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- The frontier of the image of a glued surface is in the image of its boundary. -/
theorem frontier_range_subset (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) : frontier (range e) ⊆ e '' (𝓡∂ 2).boundary S := by
  rintro y hy
  obtain ⟨x, rfl⟩ := hcl.isClosed_range.frontier_subset hy
  by_contra hx
  have hxi : x ∈ (𝓡∂ 2).interior S := by
    rw [← compl_compl ((𝓡∂ 2).interior S), (𝓡∂ 2).compl_interior]
    exact fun hb => hx (mem_image_of_mem e hb)
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) I' ∞ e x :=
    isLocalDiffeomorphAt_of_interior hes (bijective_mfderiv_of_preserves heo) hxi
  refine hy.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset
    (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source) fun z hz => ?_))
  exact ⟨_, hloc.localInverse_right_inv hz⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] in
/-- A map agreeing with `f` on the image of `e` and with the identity off it is the extension. -/
theorem eq_extendMap (he : Injective e) {f : S → S} {f' : X → X}
    (h : ∀ p, f' (e p) = e (f p)) (h' : ∀ q ∉ range e, f' q = q) : f' = extendMap e f := by
  funext y
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [h, extendMap_apply he]
  · rw [h' y hy, extendMap_of_notMem e f hy]

end StableMappingClass
