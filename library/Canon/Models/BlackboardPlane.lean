import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.Group.Basic

open Set Bundle Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace BlackboardPlaneModel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The blackboard framing of the plane: the standard trivialization `Tℝ² = ℝ² × ℝ²`. -/
def blackboardFraming :
    Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : ℝ² → Type) where
  toTrivialization := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) (0 : ℝ²)
  baseSet_eq_univ := OpenPartialHomeomorph.refl_source _
  isLinear := inferInstance

/-- The blackboard framing reads a tangent vector of the plane as itself. -/
theorem blackboardFraming_apply (x : ℝ²) (v : TangentSpace (𝓡 2) x) :
    (blackboardFraming.toTrivialization ⟨x, v⟩).2 = v := by
  change (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) (0 : ℝ²) ⟨x, v⟩).2 = v
  rw [trivializationAt_model_space_apply]

/-- The `x`-axis `{p | p 1 = 0}` of the plane. -/
def axis : Set ℝ² := {p | p 1 = 0}

/-- The axis is closed in the plane. -/
theorem isClosed_axis : IsClosed axis :=
  isClosed_singleton.preimage (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous

/-- `ℝ¹ ≃ ℝ`, `u ↦ u 0`. -/
def lineEquiv : ℝ¹ ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- `ℝ¹ × ℝ¹ ≃ ℝ²`, `(u, v) ↦ (u 0, v 0)`. -/
def planeEquiv : (ℝ¹ × ℝ¹) ≃L[ℝ] ℝ² :=
  (lineEquiv.prodCongr lineEquiv).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- The first coordinate of `planeEquiv (u, v)` is `u 0`. -/
theorem planeEquiv_apply_zero (u v : ℝ¹) : planeEquiv (u, v) 0 = u 0 := rfl

/-- The second coordinate of `planeEquiv (u, v)` is `v 0`. -/
theorem planeEquiv_apply_one (u v : ℝ¹) : planeEquiv (u, v) 1 = v 0 := rfl

/-- A point `(u, 0)` lies on the axis. -/
theorem planeEquiv_mem_axis (u : ℝ¹) : planeEquiv (u, 0) ∈ axis := by
  show planeEquiv (u, 0) 1 = 0
  rw [planeEquiv_apply_one]
  rfl

/-- The axis is homeomorphic to `ℝ¹` by the first coordinate. -/
def axisHomeomorph : axis ≃ₜ ℝ¹ where
  toFun w := WithLp.toLp 2 fun _ => (w : ℝ²) 0
  invFun u := ⟨planeEquiv (u, 0), planeEquiv_mem_axis u⟩
  left_inv w := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact planeEquiv_apply_zero _ _
    · exact (planeEquiv_apply_one _ _).trans (show (w : ℝ²) 1 = 0 from w.2).symm
  right_inv u := by
    ext i
    fin_cases i
    exact planeEquiv_apply_zero _ _
  continuous_toFun :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ =>
      (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  continuous_invFun :=
    (planeEquiv.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The chart of the axis. -/
def axisChart : OpenPartialHomeomorph axis ℝ¹ := axisHomeomorph.toOpenPartialHomeomorph

/-- The chart of the axis is defined everywhere. -/
theorem axisChart_source : axisChart.source = univ :=
  Homeomorph.toOpenPartialHomeomorph_source _

/-- The axis as a charted space over `ℝ¹`, with the single chart `axisChart`. -/
@[instance_reducible]
def axisChartedSpace : ChartedSpace ℝ¹ axis := axisChart.singletonChartedSpace axisChart_source

/-- The axis is an embedded `1`-dimensional submanifold of the plane. -/
theorem axis_mem : axis ∈ embeddedSubmanifolds (𝓡 2) ℝ² 1 := by
  let _ : ChartedSpace ℝ¹ axis := axisChartedSpace
  have : IsManifold (𝓡 1) ∞ axis := axisChart.isManifold_singleton axisChart_source
  refine ⟨isClosed_axis, ?_, inferInstance, inferInstance, ?_, IsEmbedding.subtypeVal⟩
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  · refine ⟨ℝ¹, inferInstance, inferInstance, fun x => ?_⟩
    refine IsImmersionAtOfComplement.mk_of_charts planeEquiv axisChart
      (OpenPartialHomeomorph.refl ℝ²) (by rw [axisChart_source]; exact mem_univ _)
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.subset_maximalAtlas (by simp))
      (by rw [axisChart_source, OpenPartialHomeomorph.refl_source]; exact fun _ _ => mem_univ _)
      (fun u _ => rfl)

/-- The origin lies on the axis. -/
theorem zero_mem_axis : (0 : ℝ²) ∈ axis := rfl

/-- The point `e₀ = (1, 0)` of the plane. -/
def unitPoint : ℝ² := EuclideanSpace.single 0 1

/-- The second coordinate of `e₀` is `0`. -/
theorem unitPoint_one : unitPoint 1 = 0 := by
  simp [unitPoint]

/-- The point `e₀` lies on the axis. -/
theorem unitPoint_mem_axis : unitPoint ∈ axis := unitPoint_one

/-- The translation `x ↦ x + e₀` of the plane along the axis. -/
def shift (x : ℝ²) : ℝ² := x + unitPoint

/-- The translation keeps the second coordinate. -/
theorem shift_apply_one (x : ℝ²) : shift x 1 = x 1 := by
  simp [shift, unitPoint_one]

/-- The translation is injective. -/
theorem shift_injective : Function.Injective shift := add_left_injective unitPoint

/-- The translation is onto the plane. -/
theorem image_shift_univ : shift '' univ = univ := by
  rw [image_univ]
  exact (Equiv.addRight unitPoint).surjective.range_eq

/-- The image of the translation is open. -/
theorem isOpen_image_shift : IsOpen (shift '' univ) := by
  rw [image_shift_univ]
  exact isOpen_univ

/-- The translation is smooth. -/
theorem contMDiff_shift : ContMDiff (𝓡 2) (𝓡 2) ∞ shift :=
  (contDiff_id.add contDiff_const).contMDiff

/-- The translation maps the axis onto itself. -/
theorem image_shift_axis : shift '' (axis ∩ univ) = axis ∩ shift '' univ := by
  rw [image_shift_univ, inter_univ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show shift x 1 = 0
    rw [shift_apply_one]
    exact hx
  · intro hy
    refine ⟨y - unitPoint, ?_, sub_add_cancel y unitPoint⟩
    show (y - unitPoint) 1 = 0
    simp only [PiLp.sub_apply, unitPoint_one, sub_zero]
    exact hy

/-- The translation has the identity as its derivative. -/
theorem mfderiv_shift (x : ℝ²) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) (𝓡 2) shift x v = v := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : ℝ² => y + unitPoint) x v = v
  rw [fderiv_add_const, fderiv_fun_id]
  rfl

/-- The closed arc `[0, 1] × {0}` on the axis. -/
def arc : Set ℝ² := (fun t : ℝ => planeEquiv (WithLp.toLp 2 fun _ => t, 0)) '' Icc 0 1

/-- The arc lies on the axis. -/
theorem arc_subset_axis : arc ⊆ axis := by
  rintro _ ⟨t, -, rfl⟩
  exact planeEquiv_mem_axis _

/-- The arc is compact. -/
theorem isCompact_arc : IsCompact arc :=
  isCompact_Icc.image (planeEquiv.continuous.comp (((PiLp.continuous_toLp (p := 2)
    (β := fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)).prodMk
    continuous_const))

/-- The arc has infinitely many points: it is the injective image of `[0, 1]`. -/
theorem not_finite_arc : ¬ arc.Finite := fun h =>
  (Set.Icc_infinite (zero_lt_one' ℝ)) (Set.Finite.of_finite_image h fun _ _ _ _ hst =>
    (planeEquiv_apply_zero _ _).symm.trans ((congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ))
      hst) 0).trans (planeEquiv_apply_zero _ _)))

/-- The axis as a copy of `ℝ`. -/
def axisReal : axis ≃ₜ ℝ := axisHomeomorph.trans lineEquiv.toHomeomorph

/-- The copy of `ℝ` reads the first coordinate. -/
theorem axisReal_apply (w : axis) : axisReal w = (w : ℝ²) 0 := rfl

/-- In the axis, the arc is the interval `[0, 1]` of the first coordinate. -/
theorem preimage_arc : ((↑) ⁻¹' arc : Set axis) = axisReal ⁻¹' Icc 0 1 := by
  ext w
  constructor
  · rintro ⟨t, ht, hw⟩
    have h0 : (w : ℝ²) 0 = t := by
      rw [← hw]
      exact planeEquiv_apply_zero _ _
    show axisReal w ∈ Icc 0 1
    rw [axisReal_apply, h0]
    exact ht
  · intro hw
    refine ⟨(w : ℝ²) 0, hw, ?_⟩
    ext i
    fin_cases i
    · exact planeEquiv_apply_zero _ _
    · exact (planeEquiv_apply_one _ _).trans (show (w : ℝ²) 1 = 0 from w.2).symm

/-- The arc has finitely many frontier points in the axis, its ends. -/
theorem finite_frontier_arc : (frontier ((↑) ⁻¹' arc : Set axis)).Finite := by
  rw [preimage_arc, ← axisReal.preimage_frontier, frontier_Icc zero_le_one]
  exact ((Set.finite_singleton (1 : ℝ)).insert 0).preimage axisReal.injective.injOn

/-- In the axis, the arc is the closure of its interior. -/
theorem regularClosed_arc :
    closure (interior ((↑) ⁻¹' arc : Set axis)) = (↑) ⁻¹' arc := by
  rw [preimage_arc, ← axisReal.preimage_interior, ← axisReal.preimage_closure, interior_Icc,
    closure_Ioo zero_ne_one]

/-- A one-point set in the plane has finitely many frontier points in the axis. -/
theorem finite_frontier_singleton (p : ℝ²) :
    (frontier ((↑) ⁻¹' ({p} : Set ℝ²) : Set axis)).Finite :=
  ((Set.finite_singleton p).preimage Subtype.val_injective.injOn).subset
    (isClosed_singleton.preimage continuous_subtype_val).frontier_subset

end BlackboardPlaneModel
