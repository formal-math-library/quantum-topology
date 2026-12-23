/-
Riemann surfaces with boundary cut out of a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Canon.Lemmas.RiemannSurface.HalfPlaneCharts
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# Subdomains of a Riemann surface

A subset `A` of a Riemann surface is a Riemann surface with boundary as soon as each of its points
lies in a holomorphic chart which carries `A` onto the closed upper half-plane.  This is
`Manifold.SubdomainChart` with holomorphic charts.

## Main definitions

* `RiemannSurface.SubdomainChart A`: a holomorphic chart which flattens `A`.
* `RiemannSurface.SubdomainChart.chartedSpace h`: the atlas on `A` that such charts give.

## Main results

* `RiemannSurface.SubdomainChart.borderedRiemannSurface`: the structure.
* `RiemannSurface.SubdomainChart.mem_boundary_iff`: the boundary.
* `RiemannSurface.SubdomainChart.contMDiff_val`, `RiemannSurface.SubdomainChart.mfderiv_val`: the
  inclusion.
-/

open Canon.Models.CayleyDisc (planeCoord planeCoord_apply)
open EuclideanHalfSpace Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RiemannSurface

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- A holomorphic chart in which the set `A` is the closed upper half-plane. -/
structure SubdomainChart (A : Set D) where
  /-- The chart. -/
  toFlat : OpenPartialHomeomorph D ℂ
  mem_maximalAtlas : toFlat ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D
  mem_iff : ∀ x ∈ toFlat.source, x ∈ A ↔ 0 ≤ (toFlat x).im

namespace SubdomainChart

variable {A : Set D}

open Classical in
/-- The chart of `A` given by a flattening chart, with a point of `A` as default value. -/
def chart (c : SubdomainChart A) (p : A) : OpenPartialHomeomorph A (EuclideanHalfSpace 2) where
  toFun x := ofComplex (c.toFlat x)
  invFun y := if hy : toComplex y ∈ c.toFlat.target then
    ⟨c.toFlat.symm (toComplex y), (c.mem_iff _ (c.toFlat.map_target hy)).2
      (by rw [c.toFlat.right_inv hy]; exact y.2)⟩ else p
  source := {x | (x : D) ∈ c.toFlat.source}
  target := {y | toComplex y ∈ c.toFlat.target}
  map_source' x hx := by
    rw [mem_ofPred_eq, toComplex_ofComplex ((c.mem_iff x hx).1 x.2)]
    exact c.toFlat.map_source hx
  map_target' y hy := by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [dif_pos hy]
    exact c.toFlat.map_target hy
  left_inv' x hx := by
    have e := toComplex_ofComplex ((c.mem_iff x hx).1 x.2)
    rw [dif_pos (show toComplex (ofComplex (c.toFlat x)) ∈ c.toFlat.target by
      rw [e]; exact c.toFlat.map_source hx)]
    exact Subtype.ext ((congrArg c.toFlat.symm e).trans (c.toFlat.left_inv hx))
  right_inv' y hy := by
    simp only [mem_ofPred_eq] at hy
    rw [dif_pos hy]
    show ofComplex (c.toFlat (c.toFlat.symm (toComplex y))) = y
    rw [c.toFlat.right_inv hy, ofComplex_toComplex]
  open_source := c.toFlat.open_source.preimage continuous_subtype_val
  open_target := c.toFlat.open_target.preimage continuous_toComplex
  continuousOn_toFun := continuous_ofComplex.comp_continuousOn
    (c.toFlat.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (c.toFlat.continuousOn_symm.comp continuous_toComplex.continuousOn
      fun _ hy => hy).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (show toComplex y ∈ c.toFlat.target from hy)]

/-- In the complex coordinate the chart is the flattening chart. -/
theorem toComplex_chart (c : SubdomainChart A) (p : A) {x : A} (hx : (x : D) ∈ c.toFlat.source) :
    toComplex (c.chart p x) = c.toFlat x :=
  toComplex_ofComplex ((c.mem_iff x hx).1 x.2)

/-- The inverse of the chart is the inverse of the flattening chart. -/
theorem chart_symm_val (c : SubdomainChart A) (p : A) {y : EuclideanHalfSpace 2}
    (hy : toComplex y ∈ c.toFlat.target) :
    ((c.chart p).symm y : D) = c.toFlat.symm (toComplex y) := by
  simp [chart, hy]

/-- The domain of a change of charts, in the complex coordinate. -/
private def change (c c' : SubdomainChart A) : Set ℂ :=
  c.toFlat.target ∩ c.toFlat.symm ⁻¹' c'.toFlat.source

private theorem mem_change {c c' : SubdomainChart A} {p p' : A} {v : EuclideanHalfSpace 2}
    (hv : v ∈ ((c.chart p).symm ≫ₕ c'.chart p').source) :
    toComplex v ∈ change c c' ∧ c'.chart p' ((c.chart p).symm v) =
      ofComplex (c'.toFlat (c.toFlat.symm (toComplex v))) := by
  have h1 : toComplex v ∈ c.toFlat.target := hv.1
  have h2 : ((c.chart p).symm v : D) ∈ c'.toFlat.source := hv.2
  rw [c.chart_symm_val p h1] at h2
  exact ⟨⟨h1, h2⟩, by rw [← c.chart_symm_val p h1]; rfl⟩

private theorem isOpen_change (c c' : SubdomainChart A) : IsOpen (change c c') :=
  c.toFlat.isOpen_inter_preimage_symm c'.toFlat.open_source

private theorem contDiffOn_symm_comp {e e' : OpenPartialHomeomorph D ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D) :
    ContDiffOn ℂ ω (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas he').comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) fun _ hz => hz.2)

private theorem contDiffOn_change (c c' : SubdomainChart A) :
    ContDiffOn ℂ ω (c'.toFlat ∘ c.toFlat.symm) (change c c') :=
  contDiffOn_symm_comp c.mem_maximalAtlas c'.mem_maximalAtlas

variable (h : ∀ x : A, ∃ c : SubdomainChart A, (x : D) ∈ c.toFlat.source)

/-- The atlas on `A` of the flattening charts. -/
@[reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) A where
  atlas := {e | ∃ (c : SubdomainChart A) (p : A), e = c.chart p}
  chartAt x := (h x).choose.chart x
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨(h x).choose, x, rfl⟩

/-- The charts belong to the atlas. -/
theorem chart_mem_atlas (c : SubdomainChart A) (p : A) :
    letI := chartedSpace h
    c.chart p ∈ atlas (EuclideanHalfSpace 2) A :=
  ⟨c, p, rfl⟩

/-- The atlas of the flattening charts is smooth. -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold (𝓡∂ 2) ∞ A := by
  let _ := chartedSpace h
  refine isManifold_of_contDiffOn (𝓡∂ 2) ∞ A ?_
  rintro e e' ⟨c, p, rfl⟩ ⟨c', p', rfl⟩
  refine ((contDiffOn_ofComplex_comp (((contDiffOn_change c c').restrict_scalars ℝ).of_le le_top)
    fun z hz h0 => ?_).mono fun v hv => ⟨(mem_change hv.1).1, hv.2⟩).congr fun v hv => ?_
  · rw [comp_apply, ← c'.mem_iff _ hz.2, c.mem_iff _ (c.toFlat.map_target hz.1),
      c.toFlat.right_inv hz.1]
    exact h0
  · exact congrArg (𝓡∂ 2) (mem_change hv.1).2

/-- **A subset with flattening holomorphic charts is a Riemann surface with boundary.** -/
theorem borderedRiemannSurface [RiemannSurface D] :
    letI := chartedSpace h
    BorderedRiemannSurface A := by
  let _ := chartedSpace h
  have : IsManifold (𝓡∂ 2) ∞ A := isManifold h
  refine ⟨?_⟩
  rintro e ⟨c, p, rfl⟩ e' ⟨c', p', rfl⟩
  have key : ∀ z : ℂ, 0 < z.im → ofComplex z ∈ ((c.chart p).symm ≫ₕ c'.chart p').source →
      z ∈ change c c' ∧ toComplex (c'.chart p' ((c.chart p).symm (ofComplex z))) =
        c'.toFlat (c.toFlat.symm z) := fun z hz hs => by
    have h1 := mem_change hs
    rw [toComplex_ofComplex hz.le] at h1
    refine ⟨h1.1, ?_⟩
    rw [h1.2, toComplex_ofComplex ((c'.mem_iff _ h1.1.2).1 ((c.mem_iff _
      (c.toFlat.map_target h1.1.1)).2 (by rw [c.toFlat.right_inv h1.1.1]; exact hz.le)))]
  exact (((contDiffOn_change c c').differentiableOn (by simp)).mono
    fun z hz => (key z hz.1 hz.2).1).congr fun z hz => (key z hz.1 hz.2).2

/-- The boundary points are those on the real line. -/
theorem mem_boundary_iff (c : SubdomainChart A) (x : A) (hx : (x : D) ∈ c.toFlat.source) :
    letI := chartedSpace h
    x ∈ (𝓡∂ 2).boundary A ↔ (c.toFlat x).im = 0 := by
  let _ := chartedSpace h
  have : IsManifold (𝓡∂ 2) ∞ A := isManifold h
  have h1 := BorderedRiemannSurface.isInteriorPoint_iff (chart_mem_atlas h c x) hx
  rw [c.toComplex_chart x hx] at h1
  rw [ModelWithCorners.boundary, mem_ofPred_eq,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h1, not_lt]
  exact ⟨fun h2 => le_antisymm h2 ((c.mem_iff x hx).1 x.2), fun h2 => h2.le⟩

variable [IsManifold 𝓘(ℂ) ω D]

/-- The inclusion in charts. -/
private theorem exists_written (x : A) :
    letI := chartedSpace h
    ∃ G : ℂ → ℂ, ContDiffAt ℂ ω G (planeCoord (extChartAt (𝓡∂ 2) x x)) ∧
      deriv G (planeCoord (extChartAt (𝓡∂ 2) x x)) ≠ 0 ∧
      extChartAt 𝓘(ℝ, ℂ) (x : D) ∘ Subtype.val ∘ (extChartAt (𝓡∂ 2) x).symm
        =ᶠ[𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x x)] G ∘ planeCoord := by
  let _ := chartedSpace h
  set c := (h x).choose
  have hx : (x : D) ∈ c.toFlat.source := (h x).choose_spec
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (x : D)
  have hval : planeCoord (extChartAt (𝓡∂ 2) x x) = c.toFlat x := by
    rw [planeCoord_apply]
    exact c.toComplex_chart x hx
  have hmem : c.toFlat x ∈ c.toFlat.target ∩ c.toFlat.symm ⁻¹' (chartAt ℂ (x : D)).source :=
    ⟨c.toFlat.map_source hx, by
      rw [mem_preimage, c.toFlat.left_inv hx]; exact mem_chart_source ℂ (x : D)⟩
  refine ⟨chartAt ℂ (x : D) ∘ c.toFlat.symm, ?_, ?_, ?_⟩
  · rw [hval]
    exact (contDiffOn_symm_comp c.mem_maximalAtlas hφ).contDiffAt
      ((c.toFlat.isOpen_inter_preimage_symm (chartAt ℂ (x : D)).open_source).mem_nhds hmem)
  · rw [hval]
    exact (SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      c.mem_maximalAtlas hφ hx (mem_chart_source ℂ (x : D))).2
  · have h1 : ∀ᶠ u in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x x), planeCoord u ∈ c.toFlat.target :=
      nhdsWithin_le_nhds (planeCoord.continuous.continuousAt.preimage_mem_nhds
        (c.toFlat.open_target.mem_nhds (by rw [hval]; exact hmem.1)))
    filter_upwards [h1, self_mem_nhdsWithin] with u hu hur
    have h2 : toComplex ((𝓡∂ 2).symm u) = planeCoord u := by
      rw [planeCoord_apply]
      have h3 : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hur
      rw [toComplex, h3]
    have h4 : ((c.chart x).symm ((𝓡∂ 2).symm u) : D) = c.toFlat.symm (planeCoord u) := by
      rw [c.chart_symm_val x (h2.symm ▸ hu), h2]
    exact congrArg (chartAt ℂ (x : D)) h4

/-- The inclusion is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : A → D) := by
  let _ := chartedSpace h
  intro x
  obtain ⟨G, hG, -, he⟩ := exists_written h x
  refine contMDiffAt_iff.2 ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h1 : ContDiffAt ℝ ∞ (G ∘ planeCoord) (extChartAt (𝓡∂ 2) x x) :=
    ((hG.restrict_scalars ℝ).of_le le_top).comp _ planeCoord.contDiff.contDiffAt
  exact h1.contDiffWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_range_self _))

/-- The derivative of the inclusion is complex linear and not zero. -/
theorem exists_mfderiv_val (x : A) :
    letI := chartedSpace h
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : EuclideanSpace ℝ (Fin 2),
      (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : A → D) x v) = a * planeCoord v := by
  let _ := chartedSpace h
  obtain ⟨G, hG, ha, he⟩ := exists_written h x
  refine ⟨_, ha, fun v => ?_⟩
  have h1 : HasFDerivAt (G ∘ planeCoord) _ (extChartAt (𝓡∂ 2) x x) :=
    ((hG.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp _
      planeCoord.hasFDerivAt
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : A → D) x _ :=
    ⟨continuous_subtype_val.continuousAt, h1.hasFDerivWithinAt.congr_of_eventuallyEq he
      (he.self_of_nhdsWithin (mem_range_self _))⟩
  rw [h2.mfderiv]
  exact (mul_comm _ _)

/-- A holomorphic chart followed by an affine map is a holomorphic chart. -/
theorem exists_mem_maximalAtlas_affine {e : OpenPartialHomeomorph D ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ∃ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D, e'.source = e.source ∧ ∀ x, e' x = a * e x + b := by
  refine ⟨e.transHomeomorph ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)), ?_, rfl,
    fun _ => rfl⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas he)
  · refine (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (contDiff_const.mul (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun _ hz => hz

/-- Near an interior point there is a flattening chart with values above the real line. -/
theorem exists_of_mem_interior {x : D} (hx : x ∈ interior A) :
    ∃ c : SubdomainChart A, x ∈ c.toFlat.source ∧ 0 < (c.toFlat x).im := by
  obtain ⟨e, he, hes, hex⟩ := exists_mem_maximalAtlas_affine
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x) one_ne_zero
      (Complex.I - chartAt ℂ x x)
  have hxe : x ∈ e.source := hes ▸ mem_chart_source ℂ x
  have him : e x = Complex.I := by rw [hex]; ring
  set U : Set D := interior A ∩ (e.source ∩ e ⁻¹' {z | 0 < z.im})
  have hU : IsOpen U := isOpen_interior.inter
    (e.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im))
  refine ⟨⟨e.restr U, restr_mem_maximalAtlas _ he hU, fun y hy => ?_⟩, ?_, ?_⟩
  · rw [e.restr_source' U hU] at hy
    exact ⟨fun _ => le_of_lt hy.2.2.2, fun _ => interior_subset hy.2.1⟩
  · rw [e.restr_source' U hU]
    exact ⟨hxe, hx, hxe, by simp [him]⟩
  · show 0 < (e x).im
    simp [him]

end SubdomainChart

end RiemannSurface
