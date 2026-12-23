import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle-valued maps on a compact oriented surface with boundary

No smooth map from a compact oriented surface with boundary to the circle is injective on a
non-empty boundary. If it were, squashing the circle about one value would make the closed form
`a db - b da` integrate to `± 2π` along the boundary, against Green's formula in the charts.
-/

noncomputable section

open Module Set Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace Port.SurfaceBoundary


/-- The model space of a surface with boundary. -/
abbrev HalfPlane : Type := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

/-- The model vector space of a surface with boundary. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

/-- The coordinates of the model vector space. -/
def planeEquiv : Plane ≃L[ℝ] ℝ × ℝ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).prodCongr
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))

theorem planeEquiv_snd (v : Plane) : (planeEquiv v).2 = v.2 0 := rfl

theorem range_model : range (((𝓡 1).prod
    (𝓡∂ 1)) : HalfPlane → Plane) = planeEquiv ⁻¹' {p | 0 ≤ p.2} := by
  rw [modelWithCorners_prod_coe]
  show range (Prod.map (𝓡 1) (𝓡∂ 1)) = _
  rw [range_prodMap, (𝓡 1).range_eq_univ, range_modelWithCornersEuclideanHalfSpace]
  ext v
  simp [planeEquiv_snd]

theorem interior_range_model :
    interior (range (((𝓡 1).prod (𝓡∂ 1)) : HalfPlane → Plane)) = planeEquiv ⁻¹' {p | 0 < p.2} := by
  have h : interior {p : ℝ × ℝ | 0 ≤ p.2} = {p | 0 < p.2} := by
    rw [show {p : ℝ × ℝ | 0 ≤ p.2} = Prod.snd ⁻¹' Ici 0 from rfl,
      ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Ici]
    rfl
  rw [range_model, ← h]
  exact (planeEquiv.toHomeomorph.preimage_interior _).symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HalfPlane F]

/-- The coordinates of a point in the chart at `x`. -/
def coord (x z : F) : ℝ × ℝ := planeEquiv (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x z)

/-- The point with given coordinates in the chart at `x`. -/
def param (x : F) (p : ℝ × ℝ) : F := (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).symm (planeEquiv.symm p)

/-- The range of the coordinates in the chart at `x`. -/
def target (x : F) : Set (ℝ × ℝ) := planeEquiv.symm ⁻¹' (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).target

theorem coord_mem_target {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    coord x z ∈ target x := by
  show planeEquiv.symm (planeEquiv (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x z)) ∈ (extChartAt ((𝓡 1).prod
      (𝓡∂ 1)) x).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).map_source (by rwa [extChartAt_source])

theorem param_coord {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    param x (coord x z) = z := by
  show (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).symm (planeEquiv.symm (planeEquiv _)) = z
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).left_inv (by rwa [extChartAt_source])

theorem param_mem_source {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) :
    param x p ∈ (chartAt HalfPlane x).source := by
  rw [← extChartAt_source ((𝓡 1).prod (𝓡∂ 1))]
  exact (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).map_target hp

theorem coord_param {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) : coord x (param x p) = p := by
  show planeEquiv (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x ((extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).symm _)) = p
  rw [(extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).right_inv hp, ContinuousLinearEquiv.apply_symm_apply]

theorem snd_nonneg {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) : 0 ≤ p.2 := by
  have h := extChartAt_target_subset_range x hp
  rw [range_model] at h
  simpa using h

theorem target_mem_nhdsWithin {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) :
    target x ∈ 𝓝[{q | 0 ≤ q.2}] p := by
  have ht : Tendsto planeEquiv.symm (𝓝[{q : ℝ × ℝ | 0 ≤ q.2}] p)
      (𝓝[range (((𝓡 1).prod (𝓡∂ 1)) : HalfPlane → Plane)] planeEquiv.symm p) :=
    planeEquiv.symm.continuous.continuousWithinAt.tendsto_nhdsWithin fun q hq => by
      rw [range_model]
      simpa using hq
  exact ht (extChartAt_target_mem_nhdsWithin_of_mem hp)

theorem continuousOn_param (x : F) : ContinuousOn (param x) (target x) :=
  (continuousOn_extChartAt_symm x).comp planeEquiv.symm.continuous.continuousOn fun _ h => h

theorem continuousOn_coord (x : F) :
    ContinuousOn (coord x) (chartAt HalfPlane x).source := by
  rw [← extChartAt_source ((𝓡 1).prod (𝓡∂ 1))]
  exact planeEquiv.continuous.comp_continuousOn (continuousOn_extChartAt x)

theorem isOpen_source_inter_coord (x : F) {s : Set (ℝ × ℝ)} (hs : IsOpen s) :
    IsOpen ((chartAt HalfPlane x).source ∩ coord x ⁻¹' s) :=
  isOpen_extChartAt_preimage (I := ((𝓡 1).prod (𝓡∂ 1))) x (hs.preimage planeEquiv.continuous)

variable [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F]

/-- A point is interior exactly if its height in some, hence any, chart is positive. -/
theorem isInteriorPoint_iff {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    (((𝓡 1).prod (𝓡∂ 1))).IsInteriorPoint z ↔ 0 < (coord x z).2 := by
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := ((𝓡 1).prod (𝓡∂ 1))) (n := ∞)
      (by simp)
    (chart_mem_atlas HalfPlane x) hz]
  constructor
  · intro h
    have h' := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h
    rw [interior_range_model] at h'
    exact h'
  · intro h
    refine OpenPartialHomeomorph.mem_interior_extend_target (chartAt HalfPlane x)
      ((chartAt HalfPlane x).map_source hz) ?_
    rw [interior_range_model]
    exact h

theorem mem_boundary_iff {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    z ∈ ModelWithCorners.boundary (I := ((𝓡 1).prod (𝓡∂ 1))) F ↔ (coord x z).2 = 0 := by
  show (((𝓡 1).prod (𝓡∂ 1))).IsBoundaryPoint z ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff hz, not_lt]
  exact ⟨fun h => h.antisymm (snd_nonneg (coord_mem_target hz)), fun h => h.le⟩

theorem finrank_plane : finrank ℝ Plane = 2 := by simp

/-- The standard frame of the model vector space. -/
def frame : Basis (Fin (finrank ℝ Plane)) ℝ Plane :=
  ((Basis.finTwoProd ℝ).map planeEquiv.symm.toLinearEquiv).reindex (finCongr finrank_plane.symm)

variable (o : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F)

variable [CompactSpace F]

/-- The height of a point of the circle, squashed to an angle. -/
def squashAngle (δ s : ℝ) : ℝ := Real.pi * (2 * Real.smoothTransition ((s + δ) / (2 * δ)) - 1)

open Classical in
/-- The circle with everything outside a short arc about `1` squashed to `-1`. -/
def squash (δ : ℝ) (u : ℂ) : ℂ :=
  if 0 < u.re then Complex.exp ((squashAngle δ u.im : ℝ) * Complex.I) else -1

theorem norm_squash (δ : ℝ) (u : ℂ) : ‖squash δ u‖ = 1 := by
  unfold squash
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I _
  · simp

end Port.SurfaceBoundary
