/-
A balanced diagram capped off to a diagram on a closed surface with one basepoint.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.CapOff.Curves
import Canon.Lemmas.Surface.CapOff.Sewn
import Canon.Lemmas.Sutured.FloerDataExists

/-!
# A balanced diagram on a closed surface

The surface of a balanced diagram lies, around its circles and any compact set, in a compact
connected Riemann surface whose remaining part, the cap, is connected.  A point of the cap is a
basepoint: every component of the closed surface without the lower, or without the upper, circles
holds it, since on the open surface it reaches the boundary.  So the moved circles and this point
have all the properties of a pointed diagram but the count of the circles.

## Main results

* `Sutured.BalancedDiagram.exists_capping`
* `Sutured.BalancedDiagram.Capping.lower_component`, `upper_component`, `transverse`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- A closed connected surface that holds the part `K` of the surface of the diagram with all
circles, and a basepoint in its cap. -/
structure Capping (K : Set D.Surface) where
  /-- The closed surface. -/
  Closed : Type
  [topology : TopologicalSpace Closed]
  [chartedSpace : ChartedSpace ℂ Closed]
  [riemannSurface : RiemannSurface Closed]
  [compactSpace : CompactSpace Closed]
  [connectedSpace : ConnectedSpace Closed]
  /-- The part of the surface inside it. -/
  map : OpenPartialHomeomorph D.Surface Closed
  /-- The map caps off `K` and the circles. -/
  isCapOff : Surface.CapOff.IsCapOff
    (K ∪ ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))) map
  /-- The basepoint. -/
  base : Closed
  /-- The basepoint lies in the cap. -/
  base_notMem : base ∉ map.target

variable {D} in
instance {K : Set D.Surface} (C : D.Capping K) : TopologicalSpace C.Closed := C.topology

variable {D} in
instance {K : Set D.Surface} (C : D.Capping K) : ChartedSpace ℂ C.Closed := C.chartedSpace

variable {D} in
instance {K : Set D.Surface} (C : D.Capping K) : RiemannSurface C.Closed := C.riemannSurface

variable {D} in
instance {K : Set D.Surface} (C : D.Capping K) : CompactSpace C.Closed := C.compactSpace

variable {D} in
instance {K : Set D.Surface} (C : D.Capping K) : ConnectedSpace C.Closed := C.connectedSpace

theorem isCompact_iUnion_range {d : ℕ} {c : Fin d → Circle → D.Surface}
    (hc : HeegaardFloer.CurveFamily.IsCurveFamily c) : IsCompact (⋃ i, range (c i)) :=
  isCompact_iUnion fun i => isCompact_range (hc.continuous i)

/-- Every component of the surface of a balanced diagram reaches the boundary, so is not
compact. -/
theorem not_isCompact_connectedComponent (p : D.Surface) :
    ¬ IsCompact (connectedComponent p) := fun hC => by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨q, hq, hqT⟩ := (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower).exists_mem_open
    isOpen_connectedComponent ⟨p, mem_connectedComponent⟩
  have hsub : connectedComponentIn (Manifold3.circleSet D.lower)ᶜ q ⊆ connectedComponent p := by
    rw [connectedComponent_eq hqT]
    exact isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hq)
  obtain ⟨y, hy, hyb⟩ := D.lower_reaches q hq
  have hyr : y ∈ D.inclusion '' connectedComponent p :=
    closure_minimal (image_mono hsub) (hC.image D.isEmbedding.continuous).isClosed hy
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint y).1
    (D.range_inclusion.subset (image_subset_range _ _ hyr)).1 hyb

/-- **A balanced diagram can be capped off** around every compact part of its surface. -/
theorem exists_capping [Nonempty D.Surface] {K : Set D.Surface} (hK : IsCompact K) :
    Nonempty (D.Capping K) := by
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨Y, _, _, _, _, _, ι, hι⟩ := Surface.CapOff.exists_capOff
    D.not_isCompact_connectedComponent
    (hK.union ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
      (D.isCompact_iUnion_range D.isCurveFamily_upper)))
  obtain ⟨w, hw⟩ := hι.isConnected_compl.nonempty
  exact ⟨⟨Y, ι, hι, w, hw⟩⟩

namespace Capping

variable {D} {K : Set D.Surface} (C : D.Capping K)

/-- The lower circles on the closed surface. -/
def lower (i : Fin D.size) : Circle → C.Closed := C.map ∘ D.lower i

/-- The upper circles on the closed surface. -/
def upper (j : Fin D.size) : Circle → C.Closed := C.map ∘ D.upper j

theorem subset_source : K ⊆ C.map.source :=
  subset_union_left.trans C.isCapOff.subset_source

theorem lower_mem_source (i : Fin D.size) : range (D.lower i) ⊆ C.map.source := fun _ hx =>
  C.isCapOff.subset_source (Or.inr (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))

theorem upper_mem_source (j : Fin D.size) : range (D.upper j) ⊆ C.map.source := fun _ hx =>
  C.isCapOff.subset_source (Or.inr (Or.inr (mem_iUnion.2 ⟨j, hx⟩)))

theorem lower_isSmoothEmbedding (i : Fin D.size) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C.lower i) :=
  C.isCapOff.isSmoothEmbedding_comp (D.lower_isSmoothEmbedding i) (C.lower_mem_source i)

theorem upper_isSmoothEmbedding (j : Fin D.size) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C.upper j) :=
  C.isCapOff.isSmoothEmbedding_comp (D.upper_isSmoothEmbedding j) (C.upper_mem_source j)

theorem lower_disjoint :
    Pairwise fun i i' => Disjoint (range (C.lower i)) (range (C.lower i')) := by
  intro i i' hii'
  rw [lower, lower, range_comp, range_comp]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  rw [C.map.injOn (C.lower_mem_source i' hx') (C.lower_mem_source i hx) he] at hx'
  exact disjoint_left.1 (D.lower_pairwise_disjoint hii') hx hx'

theorem upper_disjoint :
    Pairwise fun j j' => Disjoint (range (C.upper j)) (range (C.upper j')) := by
  intro j j' hjj'
  rw [upper, upper, range_comp, range_comp]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  rw [C.map.injOn (C.upper_mem_source j' hx') (C.upper_mem_source j hx) he] at hx'
  exact disjoint_left.1 (D.upper_pairwise_disjoint hjj') hx hx'

theorem transverse (i j : Fin D.size) (s t : Circle) (h : C.lower i s = C.upper j t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (C.lower i) s) *
      HeegaardFloer.velocity (C.upper j) t).im ≠ 0 := by
  have hst := C.map.injOn (C.lower_mem_source i (mem_range_self s))
    (C.upper_mem_source j (mem_range_self t)) h
  exact C.isCapOff.transverse_comp (D.lower_isSmoothEmbedding i).contMDiff
    (D.upper_isSmoothEmbedding j).contMDiff (C.lower_mem_source i (mem_range_self s)) hst
    (D.transverse i j s t hst)

theorem base_notMem_circles :
    C.base ∉ (⋃ i, range (C.lower i)) ∪ ⋃ j, range (C.upper j) := by
  rintro (h | h) <;> obtain ⟨i, s, hs⟩ := mem_iUnion.1 h <;> apply C.base_notMem <;> rw [← hs]
  · exact C.map.map_source (C.lower_mem_source i (mem_range_self s))
  · exact C.map.map_source (C.upper_mem_source i (mem_range_self s))

/-- The cap is joined to everything off a family whose complement reaches the boundary. -/
theorem base_mem_connectedComponentIn {T : Set D.Surface} (hT : IsCompact T)
    (hTs : T ⊆ C.map.source)
    (hreach : ∀ p ∉ T, (closure (D.inclusion '' connectedComponentIn Tᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty) {y : C.Closed} (hy : y ∉ C.map '' T) :
    C.base ∈ connectedComponentIn (C.map '' T)ᶜ y := by
  have hcap : C.map.targetᶜ ⊆ (C.map '' T)ᶜ :=
    compl_subset_compl.2 (image_subset_iff.2 fun q hq => C.map.map_source (hTs hq))
  by_cases hyt : y ∈ C.map.target
  · set p := C.map.symm y
    have hp : p ∈ C.map.source := C.map.map_target hyt
    have hpy : C.map p = y := C.map.right_inv hyt
    have hpT : p ∉ T := fun h => hy ⟨p, h, hpy⟩
    have hR : ¬ connectedComponentIn Tᶜ p ⊆ C.map.source := fun hsub => by
      obtain ⟨z, hz, hzb⟩ := hreach p hpT
      have hzr : z ∈ D.inclusion '' closure C.map.source :=
        closure_minimal (image_mono (hsub.trans subset_closure))
          (C.isCapOff.isCompact_closure.image D.isEmbedding.continuous).isClosed hz
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).1
        (D.range_inclusion.subset (image_subset_range _ _ hzr)).1 hzb
    rw [← hpy]
    exact C.isCapOff.subset_connectedComponentIn hT hTs hp hpT hR C.base_notMem
  · exact C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn hyt hcap
      C.base_notMem

theorem lower_component {y : C.Closed} (hy : y ∉ ⋃ i, range (C.lower i)) :
    C.base ∈ connectedComponentIn (⋃ i, range (C.lower i))ᶜ y := by
  have h : ⋃ i, range (C.lower i) = C.map '' ⋃ i, range (D.lower i) := by
    simp [lower, range_comp, image_iUnion]
  rw [h] at hy ⊢
  exact C.base_mem_connectedComponentIn (D.isCompact_iUnion_range D.isCurveFamily_lower)
    (iUnion_subset C.lower_mem_source) D.lower_reaches hy

theorem upper_component {y : C.Closed} (hy : y ∉ ⋃ j, range (C.upper j)) :
    C.base ∈ connectedComponentIn (⋃ j, range (C.upper j))ᶜ y := by
  have h : ⋃ j, range (C.upper j) = C.map '' ⋃ j, range (D.upper j) := by
    simp [upper, range_comp, image_iUnion]
  rw [h] at hy ⊢
  exact C.base_mem_connectedComponentIn (D.isCompact_iUnion_range D.isCurveFamily_upper)
    (iUnion_subset C.upper_mem_source) D.upper_reaches hy

/-- The closed surface has a genus. -/
theorem exists_isOfType : ∃ g, _root_.Surface.IsOfType C.Closed g 0 0 :=
  StableMappingClass.Moduli.exists_isOfType C.Closed

end Capping

end Sutured.BalancedDiagram
