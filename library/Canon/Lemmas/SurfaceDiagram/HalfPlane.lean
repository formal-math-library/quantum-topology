/-
Plane charts of the closed half-plane, for link diagrams on it.
-/
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Local models of diagrams in the closed half-plane

The closed half-plane `EuclideanHalfSpace 2` is the simplest surface with boundary, and the home
of explicit examples of link diagrams.  A subset of the half-plane is shown to be locally an arc
or a crossing by means of a smooth change of coordinates of the plane: this file turns a local
diffeomorphism `ψ` of the plane whose domain lies in the open half-plane into a smooth chart of
the half-plane with values in the plane.

## Main results

* `Skein.SurfaceDiagram.isSmoothChart_halfPlaneChart`: the chart of the half-plane given by
  `ψ`, from the file `PlaneChart`, is a system of smooth local coordinates.
* `Skein.SurfaceDiagram.isArcAt_of_plane_chart`: the local model of an arc read in the plane.
* `Skein.SurfaceDiagram.isArcAt_of_plane_homeomorph`,
  `Skein.SurfaceDiagram.isCrossingAt_of_plane_homeomorph`: the same for a diffeomorphism of the
  whole plane, read on the open half-plane.
* `Skein.SurfaceDiagram.isPreconnected_boundary_halfSpace`: the boundary of the half-plane, the
  line on which the first coordinate vanishes, is connected.
* `Skein.SurfaceDiagram.boundaryChart`: the chart of the half-plane, with values in the
  half-plane, given by a local diffeomorphism of the plane that keeps the first coordinate.
* `Skein.SurfaceDiagram.isEndAt_of_boundary_chart`: the end of an arc read in the plane.
* `Skein.SurfaceDiagram.ofArcs`: a compact set that is an arc near each of its points, as a link
  diagram without crossings; `Skein.SurfaceDiagram.isArcAt_union_left`: arc points of a union.
* `Skein.SurfaceDiagram.slide`: the isotopy sliding the half-plane along its boundary.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

section Arcs

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A compact subset of a surface that is an arc near each of its points, as a link diagram
without crossings: nothing is marked. -/
noncomputable def ofArcs [IsManifold (𝓡∂ 2) ∞ F]
    (B : Set F) (K : Set F) (hK : IsCompact K) (h : ∀ p ∈ K, IsArcAt K p) :
    SurfaceDiagram B where
  carrier := K
  mark p := ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := hK
  local_model p hp := Or.inl (h p hp)
  mark_eq _ _ := rfl
  end_mem p hp hb := absurd hb
    (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt (h p hp)))

/-- The curves of the diagram carried by a set of arc points are that set. -/
@[simp]
theorem ofArcs_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (B : Set F) (K : Set F) (hK : IsCompact K) (h : ∀ p ∈ K, IsArcAt K p) :
    (ofArcs B K hK h).carrier = K :=
  rfl

/-- The diagram carried by a set of arc points marks nothing. -/
@[simp]
theorem ofArcs_mark [IsManifold (𝓡∂ 2) ∞ F]
    (B : Set F) (K : Set F) (hK : IsCompact K) (h : ∀ p ∈ K, IsArcAt K p)
    (p : F) :
    (ofArcs B K hK h).mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
  rfl

/-- A diagram made of arcs only has no crossings. -/
theorem crossings_ofArcs [IsManifold (𝓡∂ 2) ∞ F]
    (B : Set F) (K : Set F) (hK : IsCompact K) (h : ∀ p ∈ K, IsArcAt K p) :
    (ofArcs B K hK h).crossings = ∅ := by
  ext p
  simp [mem_crossings_iff]

/-- A continuous map carries a diagram without marks to a diagram without marks as soon as it
carries the curves of the first onto the curves of the second. -/
theorem isImage_of_mark_eq_false [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {φ : F → F} (hφ : Continuous φ)
    {D D' : SurfaceDiagram B}
    (hD : ∀ p, D.mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop))
    (hD' : ∀ p, D'.mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop))
    (h : φ '' D.carrier = D'.carrier) : IsImage φ D D' := by
  refine ⟨h, fun p N hN => ?_⟩
  rw [hD' (φ p), germ_eq_iff] at hN
  rw [hD p, germ_eq_iff]
  exact (hφ.tendsto p).eventually hN

/-- Adding a closed set away from a point does not change whether a set is an arc near that
point. -/
theorem isArcAt_union_left {K L : Set F} (hL : IsClosed L) {p : F} (hpL : p ∉ L)
    (h : IsArcAt K p) : IsArcAt (K ∪ L) p := by
  refine (isArcAt_congr hL.isOpen_compl hpL ?_).1 h
  rw [union_inter_distrib_right, inter_compl_self, union_empty]

/-- Adding a closed set away from a point does not change whether a set is an arc near that
point. -/
theorem isArcAt_union_right {K L : Set F} (hK : IsClosed K) {p : F} (hpK : p ∉ K)
    (h : IsArcAt L p) : IsArcAt (K ∪ L) p := by
  rw [union_comm]
  exact isArcAt_union_left hK hpK h

end Arcs

section Plane

variable (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))

variable (hψ : ψ.source ⊆ {x | 0 < x 0})

/-- The chart of the half-plane given by a local diffeomorphism of the plane is a system of
smooth local coordinates. -/
theorem isSmoothChart_halfPlaneChart (h1 : ContDiffOn ℝ ∞ ψ ψ.source)
    (h2 : ContDiffOn ℝ ∞ ψ.symm ψ.target) : IsSmoothChart (𝓡 2) (halfPlaneChart ψ hψ) :=
  ⟨contMDiffOn_halfPlaneChart ψ hψ h1, contMDiffOn_halfPlaneChart_symm ψ hψ h2⟩

variable {ψ}

/-- A subset `K` of the closed half-plane is an arc near its point `p` as soon as a local
diffeomorphism `ψ` of the plane, defined near `p` inside the open half-plane and sending `p` to
the origin, carries `K` to the first coordinate axis. -/
theorem isArcAt_of_plane_chart {K : Set (EuclideanHalfSpace 2)} {p : EuclideanHalfSpace 2}
    (hψ : ψ.source ⊆ {x | 0 < x 0}) (h1 : ContDiffOn ℝ ∞ ψ ψ.source)
    (h2 : ContDiffOn ℝ ∞ ψ.symm ψ.target) (hp : p.1 ∈ ψ.source) (hp0 : ψ p.1 = 0)
    (hK : ψ '' (Subtype.val '' K ∩ ψ.source) = {y | y 1 = 0} ∩ ψ.target) : IsArcAt K p :=
  ⟨halfPlaneChart ψ hψ, isSmoothChart_halfPlaneChart ψ hψ h1 h2, hp, hp0,
    (halfPlaneChart_image ψ hψ K).trans hK⟩

/-- A subset `K` of the closed half-plane is an arc near its point `p` as soon as, in an open
subset `U` of the open half-plane containing `p`, it is the graph `x (1 - c) = g (x c)` of a
smooth function `g` over the coordinate of index `c`. -/
theorem isArcAt_of_graph {K : Set (EuclideanHalfSpace 2)} {p : EuclideanHalfSpace 2} (c : Fin 2)
    (g : ℝ → ℝ) {W : Set ℝ} (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hU0 : U ⊆ {x | 0 < x 0})
    (hUW : ∀ x ∈ U, x c ∈ W) (hp : p.1 ∈ U)
    (hK : ∀ x : EuclideanHalfSpace 2, x.1 ∈ U → (x ∈ K ↔ x.1 (1 - c) = g (x.1 c)))
    (hpK : p ∈ K) : IsArcAt K p := by
  refine isArcAt_of_plane_chart (ψ := graphChart c g (p.1 c) hW hg hU hUW) hU0
    (contDiffOn_graphChart c g _ hW hg hU hUW) (contDiffOn_graphChart_symm c g _ hW hg hU hUW)
    hp ?_ ?_
  · have h := (hK p hp).1 hpK
    ext i
    fin_cases i
    · simp
    · simp [h]
  · rw [← graphChart_image_graph, graphChart_source]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hxU⟩
      exact ⟨(hK q hxU).1 hq, hxU⟩
    · rintro ⟨hx, hxU⟩
      have h0 : 0 < x 0 := hU0 hxU
      exact ⟨⟨⟨x, h0.le⟩, (hK ⟨x, h0.le⟩ hxU).2 hx, rfl⟩, hxU⟩

end Plane

section PlaneHomeomorph

variable {Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}

/-- A subset `K` of the closed half-plane is an arc near its point `p` of the open half-plane as
soon as a diffeomorphism `Ψ` of the plane sending `p` to the origin carries the part of `K` in
the open half-plane into the first coordinate axis, and no other point of the open half-plane. -/
theorem isArcAt_of_plane_homeomorph {K : Set (EuclideanHalfSpace 2)} {p : EuclideanHalfSpace 2}
    (h1 : ContDiff ℝ ∞ Ψ) (h2 : ContDiff ℝ ∞ Ψ.symm) (hp : 0 < p.1 0) (hp0 : Ψ p.1 = 0)
    (hK : ∀ x : EuclideanHalfSpace 2, 0 < x.1 0 → (x ∈ K ↔ Ψ x.1 1 = 0)) : IsArcAt K p :=
  isArcAt_iff.2 ⟨halfPlaneChart
      (Ψ.toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl) fun _ hx => hx,
    isSmoothChart_halfPlaneChart _ _ h1.contDiffOn h2.contDiffOn, hp, hp0, fun q hq => hK q hq⟩

/-- A subset `K` of the closed half-plane is a crossing near its point `p` of the open
half-plane as soon as a diffeomorphism `Ψ` of the plane sending `p` to the origin carries the
part of `K` in the open half-plane into the union of the two coordinate axes, and no other point
of the open half-plane; the marked pair of corners is the one that `Ψ` sends to the first and the
third quadrant. -/
theorem isCrossingAt_of_plane_homeomorph {K : Set (EuclideanHalfSpace 2)}
    {p : EuclideanHalfSpace 2} (h1 : ContDiff ℝ ∞ Ψ) (h2 : ContDiff ℝ ∞ Ψ.symm) (hp : 0 < p.1 0)
    (hp0 : Ψ p.1 = 0)
    (hK : ∀ x : EuclideanHalfSpace 2, 0 < x.1 0 → (x ∈ K ↔ Ψ x.1 0 = 0 ∨ Ψ x.1 1 = 0)) :
    IsCrossingAt K p ((fun q : EuclideanHalfSpace 2 => 0 < Ψ q.1 0 * Ψ q.1 1 :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) :=
  isCrossingAt_iff.2 ⟨halfPlaneChart
      (Ψ.toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl) fun _ hx => hx,
    isSmoothChart_halfPlaneChart _ _ h1.contDiffOn h2.contDiffOn, hp, hp0, fun q hq => hK q hq,
    rfl⟩

end PlaneHomeomorph

section Boundary

/-- The boundary of the closed half-plane is connected: it is a line. -/
theorem isPreconnected_boundary_halfSpace :
    IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  have hcont : Continuous fun t : ℝ => (𝓡∂ 2).symm (!₂[0, t] : EuclideanSpace ℝ (Fin 2)) :=
    (𝓡∂ 2).continuous_symm.comp (by fun_prop)
  have hval : ∀ t : ℝ, ((𝓡∂ 2).symm (!₂[0, t] : EuclideanSpace ℝ (Fin 2))).1 = !₂[0, t] :=
    fun t => coe_symm_of_nonneg (le_refl (0 : ℝ))
  have hrange : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) =
      Set.range fun t : ℝ => (𝓡∂ 2).symm (!₂[0, t] : EuclideanSpace ℝ (Fin 2)) := by
    ext x
    constructor
    · intro hx
      have hx0 : x.1 0 = 0 := (isBoundaryPoint_halfSpace_iff x).1 hx
      refine ⟨x.1 1, ?_⟩
      apply Subtype.ext
      rw [hval]
      ext i
      fin_cases i
      · exact hx0.symm
      · rfl
    · rintro ⟨t, rfl⟩
      refine (isBoundaryPoint_halfSpace_iff _).2 ?_
      rw [hval]
      rfl
  rw [hrange]
  exact isPreconnected_range hcont

/-- Any two boundary points of the closed half-plane lie in the same component of its
boundary. -/
theorem mem_connectedComponentIn_boundary_halfSpace {p q : EuclideanHalfSpace 2}
    (hp : (𝓡∂ 2).IsBoundaryPoint p) (hq : (𝓡∂ 2).IsBoundaryPoint q) :
    q ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p :=
  isPreconnected_boundary_halfSpace.subset_connectedComponentIn hp (subset_refl _) hq

variable (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))

/-- A local homeomorphism of the plane that keeps the first coordinate keeps it on the way
back. -/
theorem symm_apply_zero_eq (h0 : ∀ y ∈ g.source, g y 0 = y 0) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ g.target) : g.symm z 0 = z 0 := by
  have h := h0 (g.symm z) (g.map_target hz)
  rw [g.right_inv hz] at h
  exact h.symm

/-- The chart of the closed half-plane, with values in the closed half-plane, given by a local
homeomorphism `g` of the plane that keeps the first coordinate: a point `x` of the half-plane in
the domain of `g` is sent to `g x`.  Unlike `halfPlaneChart`, its domain may meet the boundary. -/
noncomputable def boundaryChart (h0 : ∀ y ∈ g.source, g y 0 = y 0) :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) where
  toFun x := (𝓡∂ 2).symm (g x.1)
  invFun z := (𝓡∂ 2).symm (g.symm z.1)
  source := Subtype.val ⁻¹' g.source
  target := Subtype.val ⁻¹' g.target
  map_source' x hx := by
    have h1 : (0 : ℝ) ≤ g x.1 0 := by rw [h0 _ hx]; exact x.2
    change ((𝓡∂ 2).symm (g x.1)).1 ∈ g.target
    rw [coe_symm_of_nonneg h1]
    exact g.map_source hx
  map_target' z hz := by
    have h1 : (0 : ℝ) ≤ g.symm z.1 0 := by rw [symm_apply_zero_eq g h0 hz]; exact z.2
    change ((𝓡∂ 2).symm (g.symm z.1)).1 ∈ g.source
    rw [coe_symm_of_nonneg h1]
    exact g.map_target hz
  left_inv' x hx := by
    have h1 : (0 : ℝ) ≤ g x.1 0 := by rw [h0 _ hx]; exact x.2
    change (𝓡∂ 2).symm (g.symm ((𝓡∂ 2).symm (g x.1)).1) = x
    rw [coe_symm_of_nonneg h1, g.left_inv hx]
    exact (𝓡∂ 2).left_inv x
  right_inv' z hz := by
    have h1 : (0 : ℝ) ≤ g.symm z.1 0 := by rw [symm_apply_zero_eq g h0 hz]; exact z.2
    change (𝓡∂ 2).symm (g ((𝓡∂ 2).symm (g.symm z.1)).1) = z
    rw [coe_symm_of_nonneg h1, g.right_inv hz]
    exact (𝓡∂ 2).left_inv z
  open_source := g.open_source.preimage continuous_subtype_val
  open_target := g.open_target.preimage continuous_subtype_val
  continuousOn_toFun :=
    (𝓡∂ 2).continuous_symm.comp_continuousOn
      (g.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun :=
    (𝓡∂ 2).continuous_symm.comp_continuousOn
      (g.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ hz => hz)

variable (h0 : ∀ y ∈ g.source, g y 0 = y 0)

@[simp]
theorem boundaryChart_source : (boundaryChart g h0).source = Subtype.val ⁻¹' g.source :=
  rfl

@[simp]
theorem boundaryChart_target : (boundaryChart g h0).target = Subtype.val ⁻¹' g.target :=
  rfl

/-- On its domain, the chart of the closed half-plane given by `g` is `x ↦ g x`. -/
theorem coe_boundaryChart_apply {x : EuclideanHalfSpace 2} (hx : x.1 ∈ g.source) :
    (boundaryChart g h0 x).1 = g x.1 := by
  have h1 : (0 : ℝ) ≤ g x.1 0 := by rw [h0 _ hx]; exact x.2
  exact coe_symm_of_nonneg h1

/-- The chart of the closed half-plane given by a local diffeomorphism of the plane that keeps
the first coordinate is a system of smooth local coordinates. -/
theorem isSmoothChart_boundaryChart (h1 : ContDiffOn ℝ ∞ g g.source)
    (h2 : ContDiffOn ℝ ∞ g.symm g.target) : IsSmoothChart (𝓡∂ 2) (boundaryChart g h0) := by
  constructor
  · refine (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp
      (h1.contMDiffOn.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).contMDiffOn fun _ hx => hx)
      fun x hx => ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    change (0 : ℝ) ≤ g x.1 0
    rw [h0 _ hx]
    exact x.2
  · refine (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp
      (h2.contMDiffOn.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).contMDiffOn fun _ hz => hz)
      fun z hz => ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    change (0 : ℝ) ≤ g.symm z.1 0
    rw [symm_apply_zero_eq g h0 hz]
    exact z.2

variable {g}

/-- A subset `K` of the closed half-plane is the end of an arc at its point `p` as soon as a
local diffeomorphism `g` of the plane that keeps the first coordinate, defined near `p` and
sending `p` to the origin, carries `K` to the ray of the closed half-plane on which the
second coordinate vanishes. -/
theorem isEndAt_of_boundary_chart {K : Set (EuclideanHalfSpace 2)} {p : EuclideanHalfSpace 2}
    (h0 : ∀ y ∈ g.source, g y 0 = y 0) (h1 : ContDiffOn ℝ ∞ g g.source)
    (h2 : ContDiffOn ℝ ∞ g.symm g.target) (hp : p.1 ∈ g.source) (hp0 : g p.1 = 0)
    (hK : ∀ x : EuclideanHalfSpace 2, x.1 ∈ g.source → (x ∈ K ↔ g x.1 1 = 0)) : IsEndAt K p := by
  refine isEndAt_iff.2 ⟨boundaryChart g h0, isSmoothChart_boundaryChart g h0 h1 h2, hp, ?_,
    fun x hx => ?_⟩
  · change (𝓡∂ 2).symm (g p.1) = 0
    rw [hp0]
    exact (𝓡∂ 2).left_inv 0
  · rw [coe_boundaryChart_apply g h0 hx]
    exact hK x hx

end Boundary

section Slide

/-- The map of `ℝ × EuclideanHalfSpace 2` that at time `t` translates the half-plane by `t • v`,
for a vector `v` parallel to the boundary. -/
noncomputable def slideMap (v : EuclideanSpace ℝ (Fin 2)) (hv : v 0 = 0) (q : ℝ × EuclideanHalfSpace 2) :
    ℝ × EuclideanHalfSpace 2 :=
  (q.1, ⟨q.2.1 + q.1 • v, by simpa [hv] using q.2.2⟩)

/-- Sliding the half-plane along its boundary is smooth in time and position together. -/
theorem contMDiff_slideMap (v : EuclideanSpace ℝ (Fin 2)) (hv : v 0 = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (slideMap v hv) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2)))) :=
    contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 2) => r.2 + r.1 • v) := by fun_prop
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => q.2.1 + q.1 • v) := h2.contMDiff.comp h1
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (slideMap v hv q).2) := by
    refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h3 fun q => ?_).congr
      fun q => ?_
    · exact ⟨(slideMap v hv q).2, rfl⟩
    · exact ((𝓡∂ 2).left_inv (slideMap v hv q).2).symm
  exact contMDiff_fst.prodMk h4

/-- The isotopy of the closed half-plane that slides it along its boundary: the diffeomorphism
of `ℝ × EuclideanHalfSpace 2` that at time `t` translates the half-plane by `t • v`. -/
noncomputable def slide (v : EuclideanSpace ℝ (Fin 2)) (hv : v 0 = 0) :
    (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × EuclideanHalfSpace 2) where
  toFun := slideMap v hv
  invFun := slideMap (-v) (by simp [hv])
  left_inv q := Prod.ext rfl (Subtype.ext (by simp [slideMap]))
  right_inv q := Prod.ext rfl (Subtype.ext (by simp [slideMap]))
  contMDiff_toFun := contMDiff_slideMap v hv
  contMDiff_invFun := contMDiff_slideMap (-v) (by simp [hv])

/-- The value of the sliding isotopy at a time and a point. -/
theorem slide_apply (v : EuclideanSpace ℝ (Fin 2)) (hv : v 0 = 0)
    (q : ℝ × EuclideanHalfSpace 2) : slide v hv q = slideMap v hv q :=
  rfl

end Slide

section Shear

/-- The map of `ℝ × EuclideanHalfSpace 2` that at time `t` shears the half-plane along its
boundary: the point `(x₀, x₁)` goes to `(x₀, x₁ + t a x₀)`.  The points of the boundary do not
move. -/
noncomputable def shearMap (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) : ℝ × EuclideanHalfSpace 2 :=
  (q.1, ⟨!₂[q.2.1 0, q.2.1 1 + q.1 * a * q.2.1 0], by simpa using q.2.2⟩)

/-- Shearing the half-plane along its boundary is smooth in time and position together. -/
theorem contMDiff_shearMap (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (shearMap a) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2)))) :=
    contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (!₂[r.2 0, r.2 1 + r.1 * a * r.2 0] : EuclideanSpace ℝ (Fin 2))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => r.2 0
      fun_prop
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => r.2 1 + r.1 * a * r.2 0
      fun_prop
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 =>
        (!₂[q.2.1 0, q.2.1 1 + q.1 * a * q.2.1 0] : EuclideanSpace ℝ (Fin 2))) :=
    h2.contMDiff.comp h1
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (shearMap a q).2) := by
    refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h3 fun q => ?_).congr
      fun q => ?_
    · exact ⟨(shearMap a q).2, rfl⟩
    · exact ((𝓡∂ 2).left_inv (shearMap a q).2).symm
  exact contMDiff_fst.prodMk h4

/-- The isotopy of the closed half-plane that shears it along its boundary: the diffeomorphism of
`ℝ × EuclideanHalfSpace 2` that at time `t` sends `(x₀, x₁)` to `(x₀, x₁ + t a x₀)`.  It fixes
every point of the boundary at all times. -/
noncomputable def shear (a : ℝ) :
    (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × EuclideanHalfSpace 2) where
  toFun := shearMap a
  invFun := shearMap (-a)
  left_inv q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    fin_cases i
    · simp [shearMap]
    · simp [shearMap]
  right_inv q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    fin_cases i
    · simp [shearMap]
    · simp [shearMap]
  contMDiff_toFun := contMDiff_shearMap a
  contMDiff_invFun := contMDiff_shearMap (-a)

/-- The value of the shearing isotopy at a time and a point. -/
theorem shear_apply (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) : shear a q = shearMap a q :=
  rfl

/-- The shearing isotopy fixes the points of the boundary of the half-plane at all times. -/
theorem shear_apply_of_apply_zero (a t : ℝ) {b : EuclideanHalfSpace 2} (hb : b.1 0 = 0) :
    shear a (t, b) = (t, b) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  ext i
  fin_cases i
  · simp [shear_apply, shearMap]
  · simp [shear_apply, shearMap, hb]

end Shear

end SurfaceDiagram

end Skein
