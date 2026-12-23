/-
Contractible curves of surfaces without boundary.
-/
import Canon.Lemmas.Port.Manifold.Surface.NullhomotopicCurve
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Topology.DiscCone

/-!
# Contractible curves bound discs in surfaces without boundary

The null homotopy of the curve is a singular disc, and a surface with plane charts replaces it by
an embedded one.

## Main results

* `Surface.IsContractibleCurve.boundsDisk_of_hasPlaneCharts`
-/

open Set Metric Topology

namespace Surface

/-- In a surface without boundary, compact or not, a contractible simple closed curve bounds a
disc. -/
theorem IsContractibleCurve.boundsDisk_of_hasPlaneCharts {X : Type*} [TopologicalSpace X]
    [T2Space X] (hX : Port.HasPlaneCharts X) {C : Set X} (hC : IsContractibleCurve C) :
    BoundsDisk C := by
  classical
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hn
  let F : ℂ → X := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then g ⟨z, h⟩ else γ 1
  have hF : ∀ z : closedBall (0 : ℂ) 1, F z = g z := fun z => dif_pos z.2
  have hFs : ∀ u : Circle, F u = γ u := fun u => (hF (Circle.toClosedBall u)).trans (hg u)
  have hFi : InjOn F (sphere 0 1) := fun z hz w hw h => by
    have := hγ.injective ((hFs ⟨z, hz⟩).symm.trans (h.trans (hFs ⟨w, hw⟩)))
    exact congrArg Subtype.val this
  obtain ⟨G, hG, hGs⟩ := Port.exists_isDiscMap_of_injOn_sphere hX (F := F)
    (continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun z => (hF z).symm)) hFi
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => G z, ((continuousOn_iff_continuous_domRestrict.1
    hG.continuousOn).isClosedEmbedding fun z w h => Subtype.ext (hG.injOn z.2 w.2 h)).isEmbedding,
    ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ : G z ∈ F '' sphere 0 1 :=
      hGs ▸ mem_image_of_mem G (mem_sphere_zero_iff_norm.2 hz)
    exact ⟨⟨w, hw⟩, (hFs ⟨w, hw⟩).symm.trans hwz⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw, hwu⟩ : γ u ∈ G '' sphere 0 1 :=
      hGs ▸ ⟨u, u.2, hFs u⟩
    exact ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw, hwu⟩

end Surface
