/-
Planes through the points of a simple polyhedron.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Topology.ThreeManifold.Shadow.Basic

/-!
# Planes through the points of a simple polyhedron

By invariance of domain an injective image of a plane is a neighbourhood of each of its points that
is a surface point, and it contains no boundary point of a surface.

## Main results

* `SimplePolyhedron.mem_pointsOf_of_mem_source`: local homeomorphisms keep the kind of a point.
* `SimplePolyhedron.image_mem_nhds_of_mem_plane`, `notMem_boundaryPlane`: planes at surface points
  and at boundary points.
-/

open Set Topology Filter

namespace SimplePolyhedron

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Local homeomorphisms reflect the kind of a point. -/
theorem mem_pointsOf_of_mem_source (φ : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ φ.source)
    {m : LocalModel} (h : φ x ∈ pointsOf Y m) : x ∈ pointsOf X m := by
  obtain ⟨e, he, h0⟩ := h
  refine ⟨φ.trans e, ?_, h0⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, he⟩

/-- Local homeomorphisms keep the kind of a point. -/
theorem mem_pointsOf_iff_of_mem_source (φ : OpenPartialHomeomorph X Y) {x : X}
    (hx : x ∈ φ.source) {m : LocalModel} : φ x ∈ pointsOf Y m ↔ x ∈ pointsOf X m := by
  refine ⟨mem_pointsOf_of_mem_source φ hx, fun h => ?_⟩
  refine mem_pointsOf_of_mem_source φ.symm (φ.map_source hx) ?_
  rwa [φ.left_inv hx]

/-- The first two coordinates. -/
def flatCoords (y : Fin 3 → ℝ) : ℝ × ℝ := (y 0, y 1)

theorem continuous_flatCoords : Continuous flatCoords := by
  unfold flatCoords
  fun_prop

/-- The two coordinates determine a point of the plane model. -/
theorem injOn_flatCoords_plane : InjOn flatCoords LocalModel.plane.carrier := by
  have h2 : ∀ y ∈ LocalModel.plane.carrier, y 2 = 0 := by
    rintro y (⟨t, -, s, -, rfl⟩ | ⟨t, -, s, -, rfl⟩) <;> simp [wing]
  intro y hy z hz h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  funext i
  fin_cases i
  exacts [h0, h1, (h2 y hy).trans (h2 z hz).symm]

/-- The two coordinates determine a point of the half-plane model. -/
theorem injOn_flatCoords_boundaryPlane : InjOn flatCoords LocalModel.boundaryPlane.carrier :=
  injOn_flatCoords_plane.mono fun _ h => Or.inl h

variable {x : X} {U : Set (ℝ × ℝ)} {j : ℝ × ℝ → X} {u : ℝ × ℝ}

/-- Read in a chart with two coordinates, an injective image of an open set of the plane is open. -/
theorem isOpen_flatCoords_image {m : LocalModel} (hm : InjOn flatCoords m.carrier)
    (e : OpenPartialHomeomorph X m.carrier) (hU : IsOpen U) (hj : ContinuousOn j U)
    (hi : InjOn j U) :
    IsOpen ((fun z => flatCoords (e (j z))) '' (U ∩ j ⁻¹' e.source)) := by
  refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hj.isOpen_inter_preimage hU e.open_source)
    ?_ ?_
  · refine continuous_flatCoords.comp_continuousOn (continuous_subtype_val.comp_continuousOn ?_)
    exact e.continuousOn.comp (hj.mono inter_subset_left) fun z hz => hz.2
  · intro z hz w hw h
    exact hi hz.1 hw.1 (e.injOn hz.2 hw.2 (Subtype.ext (hm (e (j z)).2 (e (j w)).2 h)))

/-- **A plane through a surface point is a neighbourhood of it.** -/
theorem image_mem_nhds_of_mem_plane (hU : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hu : u ∈ U) (hx : j u ∈ pointsOf X .plane) : j '' U ∈ 𝓝 (j u) := by
  obtain ⟨e, he, -⟩ := hx
  have ho := isOpen_flatCoords_image injOn_flatCoords_plane e hU hj hi
  have hc : ContinuousAt (fun z => flatCoords (e z)) (j u) :=
    continuous_flatCoords.continuousAt.comp (continuous_subtype_val.continuousAt.comp
      (e.continuousAt he))
  filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds ⟨u, ⟨hu, he⟩, rfl⟩), e.open_source.mem_nhds he]
    with z hz hzs
  obtain ⟨w, hw, h⟩ := hz
  exact ⟨w, hw.1, e.injOn hw.2 hzs (Subtype.ext (injOn_flatCoords_plane (e (j w)).2 (e z).2 h))⟩

/-- **No plane passes through a boundary point of a surface.** -/
theorem notMem_boundaryPlane (hU : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U)
    (hu : u ∈ U) : j u ∉ pointsOf X .boundaryPlane := by
  rintro ⟨e, he, h0⟩
  have ho := isOpen_flatCoords_image injOn_flatCoords_boundaryPlane e hU hj hi
  have hmem : (fun z => flatCoords (e (j z))) '' (U ∩ j ⁻¹' e.source) ∈ 𝓝 ((0, 0) : ℝ × ℝ) := by
    refine ho.mem_nhds ⟨u, ⟨hu, he⟩, ?_⟩
    simp only [h0, flatCoords, Pi.zero_apply]
  have hc : Tendsto (fun s : ℝ => ((0, -s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have : Continuous fun s : ℝ => ((0, -s) : ℝ × ℝ) := by fun_prop
    exact (this.tendsto' 0 _ (by simp)).mono_left inf_le_left
  obtain ⟨s, ⟨w, hw, h⟩, hs⟩ := ((hc.eventually hmem).and self_mem_nhdsWithin).exists
  obtain ⟨t, -, r, hr, hy⟩ := (e (j w)).2
  have h1 := congrArg Prod.snd h
  simp only [flatCoords, hy] at h1
  simp [wing] at h1
  have : (0 : ℝ) < s := hs
  linarith

end SimplePolyhedron
