/-
The closed unit ball of Euclidean space as a smooth manifold with boundary.
-/
import Canon.Lemmas.Geometry.InversionBall
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The closed ball as a manifold with boundary

`Manifold.ClosedBall n` is the closed unit ball of `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`, with a
smooth structure modelled on the half-space `EuclideanHalfSpace n`.

The charts come from the inversion of radius `√2` about the point `pole n = -e₀` of the unit
sphere, which maps the closed ball minus the pole onto the closed half-space `{y | 0 ≤ y 0}`.
For every linear isometry `U` of the Euclidean space, `ClosedBall.chart U` is this inversion
precomposed with `U`; it is defined away from the point which `U` sends to the pole.  The atlas
consists of the two charts for `U = id` and `U = -id`.

## Main results

* `Manifold.ClosedBall.instIsManifold`: the closed ball is a smooth manifold with boundary.
* `Manifold.ClosedBall.chart_mem_maximalAtlas`: all the charts `chart U` are smooth charts.
-/

open scoped Manifold Topology ContDiff RealInnerProductSpace
open Set Function EuclideanGeometry

noncomputable section

namespace Manifold

/-- The closed unit ball of `EuclideanSpace ℝ (Fin n)`, as a type. -/
def ClosedBall (n : ℕ) : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

namespace ClosedBall

variable {n : ℕ}

instance : TopologicalSpace (ClosedBall n) :=
  inferInstanceAs (TopologicalSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

instance : T2Space (ClosedBall n) :=
  inferInstanceAs (T2Space (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

instance : SecondCountableTopology (ClosedBall n) :=
  inferInstanceAs (SecondCountableTopology (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

instance : CompactSpace (ClosedBall n) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

instance : PathConnectedSpace (ClosedBall n) :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPathConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

/-- The point of Euclidean space underlying a point of the closed ball. -/
def val (x : ClosedBall n) : EuclideanSpace ℝ (Fin n) := Subtype.val x

theorem continuous_val : Continuous (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) :=
  continuous_subtype_val

theorem isEmbedding_val : Topology.IsEmbedding (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) :=
  Topology.IsEmbedding.subtypeVal

theorem norm_val_le (x : ClosedBall n) : ‖x.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2

@[ext]
theorem ext {x y : ClosedBall n} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The point of the closed ball given by a vector of norm at most one. -/
def mk (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) : ClosedBall n := ⟨v, by simpa using hv⟩

@[simp]
theorem val_mk (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) : (mk v hv).val = v := rfl

variable [NeZero n]

variable (n) in
/-- The point `-e₀` of the unit sphere, the centre of the inversion defining the charts. -/
def pole : EuclideanSpace ℝ (Fin n) := -EuclideanSpace.single 0 1

theorem norm_pole : ‖pole n‖ = 1 := by
  simp [pole]

theorem inner_pole (y : EuclideanSpace ℝ (Fin n)) : ⟪y, pole n⟫ = -y 0 := by
  simp [pole, EuclideanSpace.inner_single_right]

theorem sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by positivity

/-- The retraction of Euclidean space onto the half-space fixes the points of the half-space. -/
theorem model_symm_val (y : EuclideanHalfSpace n) : (𝓡∂ n).symm y.1 = y :=
  (𝓡∂ n).left_inv y

/-- A vector with nonnegative coordinate `0` is not the pole. -/
theorem ne_pole_of_nonneg {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) : y ≠ pole n :=
  ne_of_inner_nonpos norm_pole (by rw [inner_pole]; linarith)

/-- The inversion maps the closed ball minus the pole into the half-space. -/
theorem inversion_apply_zero_nonneg {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ pole n)
    (hx' : ‖x‖ ≤ 1) : 0 ≤ inversion (pole n) (Real.sqrt 2) x 0 := by
  have := (inner_inversion_nonpos_iff norm_pole hx).2 hx'
  rw [inner_pole] at this
  linarith

/-- The inversion maps the half-space into the closed ball. -/
theorem norm_inversion_le {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    ‖inversion (pole n) (Real.sqrt 2) y‖ ≤ 1 := by
  have hne : inversion (pole n) (Real.sqrt 2) y ≠ pole n := by
    rw [Ne, inversion_eq_center sqrt_two_ne_zero]
    exact ne_pole_of_nonneg hy
  refine (inner_inversion_nonpos_iff norm_pole hne).1 ?_
  rw [inversion_inversion _ sqrt_two_ne_zero, inner_pole]
  linarith

/-- The chart of the closed ball attached to a linear isometry `U`: apply `U`, then the inversion
about the pole.  Its source is the set of points which `U` does not send to the pole, and its
target is the whole half-space. -/
def chart (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace n) where
  toFun x := (𝓡∂ n).symm (inversion (pole n) (Real.sqrt 2) (U x.val))
  invFun y := mk (U.symm (inversion (pole n) (Real.sqrt 2) y.1)) (by
    rw [LinearIsometryEquiv.norm_map]; exact norm_inversion_le y.2)
  source := {x | U x.val ≠ pole n}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    simp only [mem_ofPred_eq, val_mk, LinearIsometryEquiv.apply_symm_apply, ne_eq,
      inversion_eq_center sqrt_two_ne_zero]
    exact ne_pole_of_nonneg y.2
  left_inv' x hx := by
    have h0 : inversion (pole n) (Real.sqrt 2) (U x.val) ∈ range (𝓡∂ n) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact inversion_apply_zero_nonneg hx (by rw [LinearIsometryEquiv.norm_map]; exact x.norm_val_le)
    ext1
    have h1 : ((𝓡∂ n).symm (inversion (pole n) (Real.sqrt 2) (U x.val))).1 =
        inversion (pole n) (Real.sqrt 2) (U x.val) := (𝓡∂ n).right_inv h0
    simp only [val_mk, h1, inversion_inversion _ sqrt_two_ne_zero,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv' y _ := by
    simp only [val_mk, LinearIsometryEquiv.apply_symm_apply,
      inversion_inversion _ sqrt_two_ne_zero]
    exact (𝓡∂ n).left_inv y
  open_source := isOpen_ne_fun (U.continuous.comp continuous_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (𝓡∂ n).continuous_symm.comp_continuousOn ?_
    exact ContinuousOn.inversion continuousOn_const continuousOn_const
      (U.continuous.comp continuous_val).continuousOn (fun x hx => hx)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine U.symm.continuous.comp ?_
    exact Continuous.inversion continuous_const continuous_const continuous_subtype_val
      (fun y => ne_pole_of_nonneg y.2)

@[simp]
theorem chart_source (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (chart U).source = {x | U x.val ≠ pole n} := rfl

@[simp]
theorem chart_target (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (chart U).target = univ := rfl

theorem chart_apply (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : ClosedBall n) :
    chart U x = (𝓡∂ n).symm (inversion (pole n) (Real.sqrt 2) (U x.val)) := rfl

/-- On its source, the chart is the inversion of the image under `U`. -/
theorem val_chart_apply (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : ClosedBall n} (hx : x ∈ (chart U).source) :
    (chart U x).1 = inversion (pole n) (Real.sqrt 2) (U x.val) := by
  refine (𝓡∂ n).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact inversion_apply_zero_nonneg hx (by rw [LinearIsometryEquiv.norm_map]; exact x.norm_val_le)

theorem val_chart_symm_apply (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanHalfSpace n) :
    ((chart U).symm y).val = U.symm (inversion (pole n) (Real.sqrt 2) y.1) := rfl

/-- The transition map between two of the charts is smooth. -/
theorem contDiffOn_chart_transition
    (U U' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞ ((𝓡∂ n) ∘ ((chart U).symm ≫ₕ chart U') ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' ((chart U).symm ≫ₕ chart U').source ∩ range (𝓡∂ n)) := by
  have hS : ∀ z ∈ (𝓡∂ n).symm ⁻¹' ((chart U).symm ≫ₕ chart U').source ∩ range (𝓡∂ n),
      0 ≤ z 0 ∧ U' (U.symm (inversion (pole n) (Real.sqrt 2) z)) ≠ pole n := by
    rintro z ⟨hz, hz'⟩
    have hz0 : 0 ≤ z 0 := by
      rwa [range_modelWithCornersEuclideanHalfSpace] at hz'
    have hI : ((𝓡∂ n).symm z).1 = z := (𝓡∂ n).right_inv hz'
    refine ⟨hz0, ?_⟩
    simp only [mfld_simps, chart_source, chart_target] at hz
    simpa [val_chart_symm_apply, hI] using hz
  have hsmooth : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) =>
      inversion (pole n) (Real.sqrt 2) (U' (U.symm (inversion (pole n) (Real.sqrt 2) z))))
      ((𝓡∂ n).symm ⁻¹' ((chart U).symm ≫ₕ chart U').source ∩ range (𝓡∂ n)) := by
    refine ContDiffOn.inversion contDiffOn_const contDiffOn_const ?_ (fun z hz => (hS z hz).2)
    refine (U'.contDiff.comp U.symm.contDiff).comp_contDiffOn ?_
    exact ContDiffOn.inversion contDiffOn_const contDiffOn_const contDiffOn_id
      (fun z hz => ne_pole_of_nonneg (hS z hz).1)
  refine hsmooth.congr fun z hz => ?_
  obtain ⟨hz0, hne⟩ := hS z hz
  have hI : ((𝓡∂ n).symm z).1 = z :=
    (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz0)
  have hsrc : (chart U).symm ((𝓡∂ n).symm z) ∈ (chart U').source := by
    simpa [val_chart_symm_apply, hI] using hne
  simp only [comp_apply, OpenPartialHomeomorph.coe_trans, modelWithCornersEuclideanHalfSpace_toFun]
  rw [val_chart_apply U' hsrc, val_chart_symm_apply, hI]

theorem pole_apply_zero : pole n 0 = -1 := by
  simp [pole]

theorem neg_pole_ne_pole : -pole n ≠ pole n := by
  intro h
  have h0 : (-pole n) 0 = pole n 0 := by rw [h]
  simp only [PiLp.neg_apply, pole_apply_zero] at h0
  norm_num at h0

/-- The transition map between two of the charts belongs to the groupoid of smooth
transformations of the half-space. -/
theorem chart_symm_trans_chart_mem_contDiffGroupoid
    (U U' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (chart U).symm ≫ₕ chart U' ∈ contDiffGroupoid ∞ (𝓡∂ n) := by
  refine ⟨contDiffOn_chart_transition U U', ?_⟩
  change ContDiffOn ℝ ∞ ((𝓡∂ n) ∘ ((chart U).symm ≫ₕ chart U').symm ∘ (𝓡∂ n).symm)
    ((𝓡∂ n).symm ⁻¹' ((chart U).symm ≫ₕ chart U').symm.source ∩ range (𝓡∂ n))
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  exact contDiffOn_chart_transition U' U

/-- The closed ball is a charted space over the half-space, with the two charts attached to the
identity and to the antipodal map. -/
instance instChartedSpace : ChartedSpace (EuclideanHalfSpace n) (ClosedBall n) where
  atlas := {chart (LinearIsometryEquiv.refl ℝ _), chart (LinearIsometryEquiv.neg ℝ)}
  chartAt x := if x.val = pole n then chart (LinearIsometryEquiv.neg ℝ)
    else chart (LinearIsometryEquiv.refl ℝ _)
  mem_chart_source x := by
    split_ifs with h
    · simpa [h] using neg_pole_ne_pole
    · simpa using h
  chart_mem_atlas x := by
    split_ifs <;> simp

theorem atlas_eq : atlas (EuclideanHalfSpace n) (ClosedBall n) =
    {chart (LinearIsometryEquiv.refl ℝ _), chart (LinearIsometryEquiv.neg ℝ)} := rfl

theorem chartAt_eq (x : ClosedBall n) : chartAt (EuclideanHalfSpace n) x =
    if x.val = pole n then chart (LinearIsometryEquiv.neg ℝ)
      else chart (LinearIsometryEquiv.refl ℝ _) := rfl

/-- The closed unit ball is a smooth manifold with boundary. -/
instance instIsManifold : IsManifold (𝓡∂ n) ∞ (ClosedBall n) where
  compatible := by
    rintro e e' he he'
    rw [atlas_eq] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      exact chart_symm_trans_chart_mem_contDiffGroupoid _ _

/-- Every chart `chart U` is a smooth chart of the closed ball. -/
theorem chart_mem_maximalAtlas (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    chart U ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ (ClosedBall n) := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  rw [atlas_eq] at he'
  rcases he' with rfl | rfl <;>
    exact ⟨chart_symm_trans_chart_mem_contDiffGroupoid _ _,
      chart_symm_trans_chart_mem_contDiffGroupoid _ _⟩

/-- In a chart, the coordinate `0` vanishes exactly at the points of norm one. -/
theorem chart_apply_zero_eq_zero_iff
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {x : ClosedBall n}
    (hx : x ∈ (chart U).source) : (chart U x).1 0 = 0 ↔ ‖x.val‖ = 1 := by
  rw [val_chart_apply U hx, ← U.norm_map x.val, ← inner_inversion_eq_zero_iff norm_pole hx,
    inner_pole, neg_eq_zero]

/-- In a chart, the coordinate `0` is positive exactly at the points of norm less than one. -/
theorem chart_apply_zero_pos_iff
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {x : ClosedBall n}
    (hx : x ∈ (chart U).source) : 0 < (chart U x).1 0 ↔ ‖x.val‖ < 1 := by
  rw [val_chart_apply U hx, ← U.norm_map x.val, ← inner_inversion_neg_iff norm_pole hx,
    inner_pole, neg_lt_zero]

/-- The boundary points of the closed ball are the points of norm one. -/
theorem isBoundaryPoint_iff (x : ClosedBall n) : (𝓡∂ n).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    extChartAt_coe, comp_apply, modelWithCornersEuclideanHalfSpace_toFun, mem_ofPred_eq, eq_comm,
    chartAt_eq]
  split_ifs with h
  · exact chart_apply_zero_eq_zero_iff _ (by simpa [h] using neg_pole_ne_pole)
  · exact chart_apply_zero_eq_zero_iff _ (by simpa using h)

/-- The interior points of the closed ball are the points of norm less than one. -/
theorem isInteriorPoint_iff (x : ClosedBall n) : (𝓡∂ n).IsInteriorPoint x ↔ ‖x.val‖ < 1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_iff]
  exact ⟨fun h => lt_of_le_of_ne x.norm_val_le h, fun h => ne_of_lt h⟩

/-- The boundary of the closed unit ball is the unit sphere. -/
theorem boundary_eq : (𝓡∂ n).boundary (ClosedBall n) = {x | ‖x.val‖ = 1} := by
  ext x
  exact isBoundaryPoint_iff x

/-- The interior of the closed unit ball is the open unit ball. -/
theorem interior_eq : (𝓡∂ n).interior (ClosedBall n) = {x | ‖x.val‖ < 1} := by
  ext x
  exact isInteriorPoint_iff x

/-- The inclusion of the closed ball into Euclidean space is smooth on the source of each
chart. -/
theorem contMDiffOn_val_chart_source
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) (chart U).source := by
  rw [contMDiffOn_iff_of_mem_maximalAtlas' (chart_mem_maximalAtlas U)
    ((contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).id_mem_maximalAtlas)
    subset_rfl (mapsTo_univ _ _)]
  have hsmooth : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) =>
      U.symm (inversion (pole n) (Real.sqrt 2) z)) (range (𝓡∂ n)) := by
    refine U.symm.contDiff.comp_contDiffOn ?_
    refine ContDiffOn.inversion contDiffOn_const contDiffOn_const contDiffOn_id (fun z hz => ?_)
    rw [range_modelWithCornersEuclideanHalfSpace] at hz
    exact ne_pole_of_nonneg hz
  refine (hsmooth.mono ?_).congr ?_
  · rintro _ ⟨x, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨x, -, rfl⟩
    simp [val_chart_symm_apply, model_symm_val]

/-- The inclusion of the closed ball into Euclidean space is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) := by
  intro x
  by_cases h : x.val = pole n
  · exact (contMDiffOn_val_chart_source (LinearIsometryEquiv.neg ℝ)).contMDiffAt
      ((chart (LinearIsometryEquiv.neg ℝ)).open_source.mem_nhds
        (by simpa [h] using neg_pole_ne_pole))
  · exact (contMDiffOn_val_chart_source (LinearIsometryEquiv.refl ℝ _)).contMDiffAt
      ((chart (LinearIsometryEquiv.refl ℝ _)).open_source.mem_nhds (by simpa using h))

/-- Away from coordinate `0`, the inversion about the pole rescales the coordinates by a
positive factor. -/
theorem inversion_pole_apply_of_ne_zero {i : Fin n} (hi : i ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    inversion (pole n) (Real.sqrt 2) v i = (Real.sqrt 2 / dist v (pole n)) ^ 2 * v i := by
  simp [inversion, pole, hi]

/-- Away from coordinate `0`, a chart rescales the coordinates of the image under `U` by a
positive factor; in particular it carries the slice `{x | U x i = 0}` of the ball to the slice
`{y | y i = 0}` of the half-space. -/
theorem chart_apply_eq_zero_iff
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {x : ClosedBall n}
    (hx : x ∈ (chart U).source) {i : Fin n} (hi : i ≠ 0) :
    (chart U x).1 i = 0 ↔ U x.val i = 0 := by
  rw [val_chart_apply U hx, inversion_pole_apply_of_ne_zero hi, mul_eq_zero]
  have hpos : (Real.sqrt 2 / dist (U x.val) (pole n)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero sqrt_two_ne_zero (dist_ne_zero.2 hx))
  exact ⟨fun h => h.resolve_left hpos, Or.inr⟩

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A `C^m` map into Euclidean space which takes its values in the closed unit ball is `C^m` as
a map into the closed ball. -/
theorem contMDiff_mk {f : M → EuclideanSpace ℝ (Fin n)} {m : ℕ∞}
    (hf : ContMDiff I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m f) (hf' : ∀ p, ‖f p‖ ≤ 1) :
    ContMDiff I' (𝓡∂ n) m (fun p => mk (f p) (hf' p)) := by
  intro p
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (f p) ≠ pole n := by
    by_cases h : f p = pole n
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hmax : chart U ∈ IsManifold.maximalAtlas (𝓡∂ n) m (ClosedBall n) :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast le_top) (chart_mem_maximalAtlas U)
  have hsrc : mk (f p) (hf' p) ∈ (chart U).source := hU
  rw [ContMDiffAt, contMDiffWithinAt_iff_target_of_mem_maximalAtlas hmax hsrc]
  refine ⟨(Continuous.subtype_mk hf.continuous _).continuousAt.continuousWithinAt, ?_⟩
  have h1 : ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
      ((fun v : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U v)) ∘ f) p :=
    (ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt
      hU).comp_contMDiffAt (hf p)
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hopen : IsOpen {z : M | U (f z) ≠ pole n} :=
    isOpen_ne_fun (U.continuous.comp hf.continuous) continuous_const
  filter_upwards [hopen.mem_nhds hU] with z hz
  simp only [comp_apply, OpenPartialHomeomorph.extend_coe,
    modelWithCornersEuclideanHalfSpace_toFun]
  exact val_chart_apply U (x := mk (f z) (hf' z)) hz

end Maps

end ClosedBall

end Manifold
