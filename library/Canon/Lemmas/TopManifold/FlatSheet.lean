/-
Sheets in locally flat sets.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Locally flat sets have neither branches nor edges

By invariance of domain an open piece of a `k`-dimensional space that lies in a locally flat set of
dimension `k` fills the set near each of its points, and a locally flat set that embeds in a
`k`-dimensional space fills this space near each of its points.  So locally flat curves and surfaces
have neither branches nor edges.

## Main results

* `TopManifold.HasFlatChartAt.image_mem_nhdsWithin`, `TopManifold.HasFlatChartAt.image_mem_nhds`
-/

open Set Topology Module

namespace TopManifold

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ} {S : Set M}

/-- **Locally flat sets do not branch**: if a continuous injective map sends an open subset of a
`k`-dimensional vector space into a set `S` that is locally flat of dimension `k` at the image of
the point `u`, then near this image every point of `S` lies in the image of the map. -/
theorem HasFlatChartAt.image_mem_nhdsWithin {f : E → M} {U : Set E} {u : E}
    (h : HasFlatChartAt n k S (f u)) (hE : finrank ℝ E = k) (hU : IsOpen U) (hu : u ∈ U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hS : MapsTo f U S) : f '' U ∈ 𝓝[S] (f u) := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  have hplane : ∀ z ∈ S, z ∈ Φ.source → Φ z ∈ coordPlane n k := fun z hz hzs =>
    (mem_iff_of_image_source_inter_eq Φ hΦ hzs).1 hz
  have hV : IsOpen (U ∩ f ⁻¹' Φ.source) := hf.isOpen_inter_preimage hU Φ.open_source
  have hopen : IsOpen ((fun v => coordProj n k (Φ (f v))) '' (U ∩ f ⁻¹' Φ.source)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by rw [hE, finrank_euclideanSpace_fin]) hV
      ((continuous_coordProj n k).comp_continuousOn (Φ.continuousOn.comp
        (hf.mono inter_subset_left) fun v hv => hv.2))
      fun a ha b hb hab => hinj ha.1 hb.1 (Φ.injOn ha.2 hb.2 (injOn_coordProj n k
        (hplane _ (hS ha.1) ha.2) (hplane _ (hS hb.1) hb.2) hab))
  have hc : ContinuousAt (fun z => coordProj n k (Φ z)) (f u) :=
    (continuous_coordProj n k).continuousAt.comp (Φ.continuousAt hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Φ.open_source.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (hc (hopen.mem_nhds (mem_image_of_mem _ ⟨hu, hx⟩))),
    self_mem_nhdsWithin] with z hz ⟨v, hv, hvz⟩ hzS
  exact ⟨v, hv.1, Φ.injOn hv.2 hz (injOn_coordProj n k (hplane _ (hS hv.1) hv.2) (hplane _ hzS hz)
    hvz)⟩

/-- **Locally flat sets have no edges**: if a set `S` is locally flat of dimension `k` at its point
`x`, then a continuous injective map from `S` to a `k`-dimensional vector space takes all values
near its value at `x`. -/
theorem HasFlatChartAt.image_mem_nhds {x : M} (h : HasFlatChartAt n k S x) (hx : x ∈ S)
    (hk : k ≤ n) (hE : finrank ℝ E = k) {g : M → E} (hg : ContinuousOn g S) (hinj : InjOn g S) :
    g '' S ∈ 𝓝 (g x) := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  have hV : IsOpen (coordProj k n ⁻¹' Φ.target) :=
    Φ.open_target.preimage (continuous_coordProj k n)
  have hmaps : MapsTo (fun v => Φ.symm (coordProj k n v)) (coordProj k n ⁻¹' Φ.target) S :=
    fun v hv => (mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hv)).2 (by
      rw [Φ.right_inv hv]
      exact coordProj_mem_coordPlane n k v)
  have hx' : coordProj k n (coordProj n k (Φ x)) = Φ x :=
    coordProj_coordProj_of_mem hk ((mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx)
  have hopen : IsOpen ((fun v => g (Φ.symm (coordProj k n v))) '' (coordProj k n ⁻¹' Φ.target)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by rw [hE, finrank_euclideanSpace_fin]) hV
      (hg.comp (Φ.continuousOn_symm.comp (continuous_coordProj k n).continuousOn fun v hv => hv)
        hmaps)
      fun a ha b hb hab => by
        have := Φ.symm.injOn ha hb (hinj (hmaps ha) (hmaps hb) hab)
        rw [← coordProj_coordProj_of_le hk a, this, coordProj_coordProj_of_le hk b]
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨coordProj n k (Φ x), ?_, ?_⟩) ?_
  · rw [mem_preimage, hx']
    exact Φ.map_source hxs
  · dsimp only
    rw [hx', Φ.left_inv hxs]
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_image_of_mem g (hmaps hv)

end TopManifold
