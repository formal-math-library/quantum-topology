/-
The atlas of a subset of a normed space that is flattened onto a half-plane by charts of the space.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The atlas of a surface with boundary in a normed space

Let `F` be a subset of a normed space `V`, and let the plane sit in a second normed space `W`
through a linear inclusion `ι` with a linear retraction `π`.  A *flattening chart* of `F` at a
point is a diffeomorphism between open subsets of `V` and of `W` that carries the part of `F` in
its domain onto the part of the closed half-plane `{ι u | u₀ ≥ 0}` in its range.  If every point
of `F` has a flattening chart, then `F` is a smooth surface with boundary: this file builds the
atlas, made of the charts `x ↦ π (Φ x)` with values in the half-plane.

## Main definitions

* `Manifold.HalfPlaneChart ι π F p`: a flattening chart of `F` at its point `p`.
* `Manifold.HalfPlaneChart.chart`: the chart `x ↦ π (Φ x)` of `F` with values in the half-plane.
* `Manifold.halfPlaneChartedSpace`: the atlas of these charts.

## Main results

* `Manifold.exists_chartedSpace_of_halfPlaneChart`: the atlas makes `F` a smooth surface with
  boundary, realised as a smooth domain of `V` by the inclusion, which has injective
  differential; the boundary consists of the points that a flattening chart sends to the edge of
  the half-plane.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A chart of the normed space `V` that flattens the set `F` onto a half-plane near its point
`p`: a diffeomorphism `Φ` from an open subset of `V` onto an open subset of `W`, defined at `p`,
that carries the part of `F` in its domain onto the part of the closed half-plane
`{ι u | u₀ ≥ 0}` in its range.  Here `ι` includes the plane into `W` linearly and `π` is a linear
retraction of `W` onto the plane. -/
structure HalfPlaneChart (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] W)
    (π : W →L[ℝ] EuclideanSpace ℝ (Fin 2)) (F : Set V) (p : F) where
  /-- The diffeomorphism `Φ`. -/
  toFlat : OpenPartialHomeomorph V W
  /-- The point `p` lies in the domain. -/
  mem_source : (p : V) ∈ toFlat.source
  /-- The map `Φ` is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ toFlat toFlat.source
  /-- The inverse of `Φ` is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ toFlat.symm toFlat.target
  /-- The map `π` is a retraction onto the plane included by `ι`. -/
  proj_incl : ∀ u, π (ι u) = u
  /-- The map `Φ` carries `F` onto the closed half-plane. -/
  image_eq : toFlat '' (toFlat.source ∩ F) = toFlat.target ∩ {y : W | ι (π y) = y ∧ 0 ≤ π y 0}

/-- The topology of the half-plane is induced from the plane. -/
theorem isInducing_euclideanHalfSpace_val :
    Topology.IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
  Topology.IsInducing.subtypeVal

namespace HalfPlaneChart

variable {ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] W} {π : W →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {F : Set V} {p : F}

/-- A flattening chart carries the points of `F` into the closed half-plane. -/
theorem apply_mem (d : HalfPlaneChart ι π F p) {x : V} (hx : x ∈ F)
    (hs : x ∈ d.toFlat.source) : ι (π (d.toFlat x)) = d.toFlat x ∧ 0 ≤ π (d.toFlat x) 0 := by
  have h : d.toFlat x ∈ d.toFlat '' (d.toFlat.source ∩ F) := ⟨x, ⟨hs, hx⟩, rfl⟩
  rw [d.image_eq] at h
  exact h.2

/-- The inverse of a flattening chart carries the closed half-plane into `F`. -/
theorem symm_mem (d : HalfPlaneChart ι π F p) {y : W}
    (hy : y ∈ d.toFlat.target) (h0 : ι (π y) = y) (h1 : 0 ≤ π y 0) : d.toFlat.symm y ∈ F := by
  have h : y ∈ d.toFlat '' (d.toFlat.source ∩ F) := by
    rw [d.image_eq]
    exact ⟨hy, h0, h1⟩
  obtain ⟨x, ⟨hs, hx⟩, rfl⟩ := h
  rwa [d.toFlat.left_inv hs]

open Classical in
/-- The inverse of the chart of `F` given by a flattening chart: `y ↦ Φ⁻¹ (ι y)` where this is
defined, and the point `p` elsewhere. -/
def chartInv (d : HalfPlaneChart ι π F p) (y : EuclideanHalfSpace 2) : F :=
  if hy : ι y.1 ∈ d.toFlat.target then
    ⟨d.toFlat.symm (ι y.1), d.symm_mem hy (by rw [d.proj_incl])
      (by rw [d.proj_incl]; exact y.2)⟩ else p

/-- The inverse of the chart is `y ↦ Φ⁻¹ (ι y)`. -/
theorem chartInv_val (d : HalfPlaneChart ι π F p) {y : EuclideanHalfSpace 2}
    (hy : ι y.1 ∈ d.toFlat.target) : (d.chartInv y : V) = d.toFlat.symm (ι y.1) := by
  rw [chartInv, dif_pos hy]

/-- The map of `F` to the half-plane given by a flattening chart: `x ↦ π (Φ x)`, the first
coordinate being cut off at `0` outside the domain of the chart. -/
def toHalf (d : HalfPlaneChart ι π F p) (x : F) : EuclideanHalfSpace 2 :=
  ⟨!₂[max (π (d.toFlat x) 0) 0, π (d.toFlat x) 1], le_max_right _ _⟩

/-- On the domain of the flattening chart, the map to the half-plane is `x ↦ π (Φ x)`. -/
theorem toHalf_val (d : HalfPlaneChart ι π F p) {x : F} (hx : (x : V) ∈ d.toFlat.source) :
    (d.toHalf x).1 = π (d.toFlat x) := by
  ext i
  fin_cases i
  · exact max_eq_left (d.apply_mem x.2 hx).2
  · rfl

/-- The chart of `F` given by a flattening chart `Φ`: `x ↦ π (Φ x)`, with values in the
half-plane and inverse `y ↦ Φ⁻¹ (ι y)`. -/
def chart (d : HalfPlaneChart ι π F p) : OpenPartialHomeomorph F (EuclideanHalfSpace 2) where
  toFun := d.toHalf
  invFun := d.chartInv
  source := {x | (x : V) ∈ d.toFlat.source}
  target := {y | ι y.1 ∈ d.toFlat.target}
  map_source' x hx := by
    show ι (d.toHalf x).1 ∈ d.toFlat.target
    rw [d.toHalf_val hx, (d.apply_mem x.2 hx).1]
    exact d.toFlat.map_source hx
  map_target' y hy := by
    show (d.chartInv y : V) ∈ d.toFlat.source
    rw [d.chartInv_val hy]
    exact d.toFlat.map_target hy
  left_inv' x hx := by
    have h1 : ι (d.toHalf x).1 = d.toFlat x := by
      rw [d.toHalf_val hx, (d.apply_mem x.2 hx).1]
    have h2 : ι (d.toHalf x).1 ∈ d.toFlat.target := by
      rw [h1]
      exact d.toFlat.map_source hx
    apply Subtype.ext
    rw [d.chartInv_val h2, h1]
    exact d.toFlat.left_inv hx
  right_inv' y hy := by
    have h1 : (d.chartInv y : V) ∈ d.toFlat.source := by
      rw [d.chartInv_val hy]
      exact d.toFlat.map_target hy
    apply Subtype.ext
    rw [d.toHalf_val h1, d.chartInv_val hy, d.toFlat.right_inv hy, d.proj_incl]
  open_source := d.toFlat.open_source.preimage continuous_subtype_val
  open_target := d.toFlat.open_target.preimage (ι.continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    rw [isInducing_euclideanHalfSpace_val.continuousOn_iff]
    have h1 : ContinuousOn (fun x : F => π (d.toFlat x)) {x | (x : V) ∈ d.toFlat.source} :=
      π.continuous.comp_continuousOn
        (d.toFlat.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx)
    exact h1.congr fun x hx => d.toHalf_val hx
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun y : EuclideanHalfSpace 2 => d.toFlat.symm (ι y.1))
        {y | ι y.1 ∈ d.toFlat.target} :=
      d.toFlat.continuousOn_symm.comp
        (ι.continuous.comp continuous_subtype_val).continuousOn fun y hy => hy
    exact h1.congr fun y hy => d.chartInv_val hy

/-- The point `p` lies in the domain of the chart at `p`. -/
theorem mem_chart_source (d : HalfPlaneChart ι π F p) : p ∈ d.chart.source := d.mem_source

/-- On its domain, the chart is `x ↦ π (Φ x)`. -/
theorem chart_apply_val (d : HalfPlaneChart ι π F p) {x : F} (hx : x ∈ d.chart.source) :
    (d.chart x).1 = π (d.toFlat x) :=
  d.toHalf_val hx

/-- The inverse of the chart is `y ↦ Φ⁻¹ (ι y)`. -/
theorem chart_symm_val (d : HalfPlaneChart ι π F p) {y : EuclideanHalfSpace 2}
    (hy : y ∈ d.chart.target) : ((d.chart.symm y : F) : V) = d.toFlat.symm (ι y.1) :=
  d.chartInv_val hy

end HalfPlaneChart

/-! ### The atlas -/

section Atlas

variable {ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] W} {π : W →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {F : Set V}

/-- A point of the plane with nonnegative first coordinate is the value of the model of the
half-plane at the corresponding point of the half-plane. -/
theorem euclideanHalfSpace_symm_val {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ range (𝓡∂ 2)) :
    ((𝓡∂ 2).symm z).1 = z :=
  (𝓡∂ 2).right_inv hz

/-- The inverse of the chart given by a flattening chart, read in the plane, is
`z ↦ Φ⁻¹ (ι z)`. -/
theorem HalfPlaneChart.chart_symm_model {p : F} (d : HalfPlaneChart ι π F p)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ range (𝓡∂ 2)) (hz' : ι z ∈ d.toFlat.target) :
    ((d.chart.symm ((𝓡∂ 2).symm z) : F) : V) = d.toFlat.symm (ι z) := by
  have h : (𝓡∂ 2).symm z ∈ d.chart.target := by
    show ι ((𝓡∂ 2).symm z).1 ∈ d.toFlat.target
    rwa [euclideanHalfSpace_symm_val hz]
  rw [d.chart_symm_val h, euclideanHalfSpace_symm_val hz]

/-- The map `z ↦ Φ⁻¹ (ι z)` is smooth on an open subset of the plane. -/
theorem HalfPlaneChart.contDiffOn_symm_incl {p : F} (d : HalfPlaneChart ι π F p) :
    ContDiffOn ℝ ∞ (fun z => d.toFlat.symm (ι z))
      {z : EuclideanSpace ℝ (Fin 2) | ι z ∈ d.toFlat.target} :=
  d.contDiffOn_symm.comp ι.contDiff.contDiffOn fun _ hz => hz

/-- The map `q ↦ π (Φ q)` is smooth on the domain of the flattening chart `Φ`. -/
theorem HalfPlaneChart.contDiffOn_proj {p : F} (d : HalfPlaneChart ι π F p) :
    ContDiffOn ℝ ∞ (fun q => π (d.toFlat q)) d.toFlat.source :=
  π.contDiff.comp_contDiffOn d.contDiffOn

/-- The transition between the charts given by two flattening charts, read in the plane, is
smooth on an open subset of the plane. -/
theorem HalfPlaneChart.contDiffOn_transition {p p' : F} (d : HalfPlaneChart ι π F p)
    (d' : HalfPlaneChart ι π F p') :
    ContDiffOn ℝ ∞ (fun z => π (d'.toFlat (d.toFlat.symm (ι z))))
      {z : EuclideanSpace ℝ (Fin 2) | ι z ∈ d.toFlat.target ∧
        d.toFlat.symm (ι z) ∈ d'.toFlat.source} :=
  d'.contDiffOn_proj.comp (d.contDiffOn_symm_incl.mono fun _ hz => hz.1) fun _ hz => hz.2

/-- The atlas on `F` of the charts given by all flattening charts onto a half-plane, the chart
at each point being the one given by a chosen flattening chart there. -/
@[reducible]
def halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart ι π F x) :
    ChartedSpace (EuclideanHalfSpace 2) F where
  atlas := {c | ∃ (p : F) (d : HalfPlaneChart ι π F p), c = d.chart}
  chartAt p := (D p).chart
  mem_chart_source p := (D p).mem_chart_source
  chart_mem_atlas p := ⟨p, D p, rfl⟩

/-- The atlas of the charts given by flattening charts onto a half-plane is smooth. -/
theorem isManifold_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart ι π F x) :
    letI := halfPlaneChartedSpace D
    IsManifold (𝓡∂ 2) ∞ F := by
  let _ := halfPlaneChartedSpace D
  refine isManifold_of_contDiffOn (𝓡∂ 2) ∞ F ?_
  rintro e e' ⟨p, d, rfl⟩ ⟨p', d', rfl⟩
  have key : ∀ z ∈ (𝓡∂ 2).symm ⁻¹' (d.chart.symm.trans d'.chart).source ∩ range (𝓡∂ 2),
      ι z ∈ d.toFlat.target ∧ d.toFlat.symm (ι z) ∈ d'.toFlat.source := by
    rintro z ⟨⟨hz1, hz2⟩, hzr⟩
    have h1 : ι z ∈ d.toFlat.target := by
      have h : ι ((𝓡∂ 2).symm z).1 ∈ d.toFlat.target := hz1
      rwa [euclideanHalfSpace_symm_val hzr] at h
    refine ⟨h1, ?_⟩
    have h : ((d.chart.symm ((𝓡∂ 2).symm z) : F) : V) ∈ d'.toFlat.source := hz2
    rwa [d.chart_symm_model hzr h1] at h
  refine ((d.contDiffOn_transition d').mono key).congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := key z hz
  have h3 : d.chart.symm ((𝓡∂ 2).symm z) ∈ d'.chart.source := by
    show ((d.chart.symm ((𝓡∂ 2).symm z) : F) : V) ∈ d'.toFlat.source
    rwa [d.chart_symm_model hz.2 h1]
  show (d'.chart (d.chart.symm ((𝓡∂ 2).symm z))).1 = _
  rw [d'.chart_apply_val h3, d.chart_symm_model hz.2 h1]

/-- The inclusion of `F` into the space is smooth for the atlas of the charts given by
flattening charts. -/
theorem contMDiff_val_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart ι π F x) :
    letI := halfPlaneChartedSpace D
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ (Subtype.val : F → V) := by
  let _ := halfPlaneChartedSpace D
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hx : ι ((D x).chart x).1 ∈ (D x).toFlat.target :=
    (D x).chart.map_source (D x).mem_chart_source
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | ι z ∈ (D x).toFlat.target} :=
    (D x).toFlat.open_target.preimage ι.continuous
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => (D x).toFlat.symm (ι z))
      (range (𝓡∂ 2)) ((D x).chart x).1 :=
    ((D x).contDiffOn_symm_incl.contDiffAt (hopen.mem_nhds hx)).contDiffWithinAt
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx), self_mem_nhdsWithin]
      with z hz hzr
    exact (D x).chart_symm_model hzr hz
  · exact (D x).chart_symm_model ⟨(D x).chart x, rfl⟩ hx

/-- A map into `F` is smooth at a point, for the atlas of the charts given by flattening charts,
as soon as it is smooth there as a map into the space. -/
theorem contMDiffAt_of_comp_val_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart ι π F x)
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    (J : ModelWithCorners ℝ E' H') {X : Type} [TopologicalSpace X] [ChartedSpace H' X]
    (f : X → F) (x : X)
    (hf : ContMDiffAt J 𝓘(ℝ, V) ∞ ((Subtype.val : F → V) ∘ f) x) :
    letI := halfPlaneChartedSpace D
    ContMDiffAt J (𝓡∂ 2) ∞ f x := by
  let _ := halfPlaneChartedSpace D
  rw [contMDiffAt_iff_target]
  have hc : ContinuousAt f x := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt
  refine ⟨hc, ?_⟩
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ (D (f x)).chart.source :=
    hc.eventually ((D (f x)).chart.open_source.mem_nhds (D (f x)).mem_chart_source)
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q => π ((D (f x)).toFlat q)) (f x : V) :=
    ((D (f x)).contDiffOn_proj.contDiffAt
      ((D (f x)).toFlat.open_source.mem_nhds (D (f x)).mem_source)).contMDiffAt
  have h1 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      ((fun q => π ((D (f x)).toFlat q)) ∘ ((Subtype.val : F → V) ∘ f)) x :=
    ContMDiffAt.comp x h2 hf
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact (D (f x)).chart_apply_val hy

/-- The differential of the inclusion of `F` into the space is injective at every point. -/
theorem injective_mfderiv_val_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart ι π F x)
    (x : F) :
    letI := halfPlaneChartedSpace D
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (Subtype.val : F → V) x) := by
  let _ := halfPlaneChartedSpace D
  have hm : IsManifold (𝓡∂ 2) ∞ F := isManifold_halfPlaneChartedSpace D
  have hm1 : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) (Subtype.val : F → V) x :=
    ((contMDiff_val_halfPlaneChartedSpace D) x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun q => π ((D x).toFlat q)) (x : V) :=
    ((((D x).contDiffOn_proj.contDiffAt
      ((D x).toFlat.open_source.mem_nhds (D x).mem_source)).differentiableAt
        (by simp)).mdifferentiableAt)
  have heq : (extChartAt (𝓡∂ 2) x : F → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x]
      (fun q => π ((D x).toFlat q)) ∘ (Subtype.val : F → V) := by
    filter_upwards [(D x).chart.open_source.mem_nhds (D x).mem_chart_source] with y hy
    exact (D x).chart_apply_val hy
  have hcomp : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun q => π ((D x).toFlat q)) (x : V)).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (Subtype.val : F → V) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hG hval]
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source x)
  intro v w hvw
  apply A.injective
  have h3 : ∀ u, A u = mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x u :=
    fun u => by rw [← hA]; rfl
  rw [h3, h3, hcomp]
  show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun q => π ((D x).toFlat q)) (x : V)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (Subtype.val : F → V) x v) = _
  rw [hvw]
  rfl

/-- The boundary of `F`, for the atlas of the charts given by flattening charts, consists of the
points that the chosen flattening chart sends to the edge of the half-plane. -/
theorem boundary_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart ι π F x) {C : Set V}
    (hD : ∀ x : F, π ((D x).toFlat x) 0 = 0 ↔ (x : V) ∈ C) :
    letI := halfPlaneChartedSpace D
    (𝓡∂ 2).boundary F = Subtype.val ⁻¹' C := by
  let _ := halfPlaneChartedSpace D
  ext x
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_preimage, ← hD x]
  show 0 = ((D x).chart x).1 0 ↔ _
  rw [(D x).chart_apply_val (D x).mem_chart_source]
  exact eq_comm

end Atlas

/-- A subset `F` of a normed space `V` every point of which has a chart of `V` that flattens `F`
onto a half-plane carries an atlas modelled on the half-plane for which it is a smooth surface
with boundary, the inclusion into `V` realises it as a smooth domain and has injective
differential at every point, and the boundary is the set `C` of the points that the flattening
charts send to the edge of the half-plane. -/
theorem exists_chartedSpace_of_halfPlaneChart {ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] W}
    {π : W →L[ℝ] EuclideanSpace ℝ (Fin 2)} {F C : Set V}
    (h : ∀ x : F, ∃ d : HalfPlaneChart ι π F x, (π (d.toFlat x) 0 = 0 ↔ (x : V) ∈ C)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) F,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ F ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → V) ∧
      (∀ x : F, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (Subtype.val : F → V) x)) ∧
      (𝓡∂ 2).boundary F = Subtype.val ⁻¹' C := by
  choose D hD using h
  let _ := halfPlaneChartedSpace D
  exact ⟨halfPlaneChartedSpace D, isManifold_halfPlaneChartedSpace D,
    ⟨Subtype.val_injective, contMDiff_val_halfPlaneChartedSpace D,
      fun J => contMDiffAt_of_comp_val_halfPlaneChartedSpace D J⟩,
    injective_mfderiv_val_halfPlaneChartedSpace D, boundary_halfPlaneChartedSpace D hD⟩

end Manifold
