/-
The standard orientation of a closed real interval.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The standard orientation of a segment

Mathlib makes a closed interval `Set.Icc x y`, `x < y`, into a manifold with boundary modelled on
the half line, through two charts: the left chart `s ↦ s - x`, which is the preferred chart at
every point except `y`, and the right chart `s ↦ y - s`, the preferred chart at `y`.  The tangent
space at each point is `EuclideanSpace ℝ (Fin 1)`, read in the preferred chart.

The standard orientation of the interval is the one for which the direction of increasing
parameter is positive.  Read in the preferred charts it is the orientation of the basis vector
of `EuclideanSpace ℝ (Fin 1)` at the points `s < y`, and the opposite one at `y`, where the
preferred chart reverses the parameter.  Products with this oriented interval give the
orientation of a thickened manifold `M × [0, 1]` and of cylinders.

## Main definitions

* `Manifold.Orientation.line`: the orientation of `EuclideanSpace ℝ (Fin 1)` given by its
  basis vector.
* `Manifold.Orientation.icc x y`: the standard orientation of `Set.Icc x y`; the unit interval
  `unitInterval` is the case `Manifold.Orientation.icc 0 1`.

## Main results

* `Manifold.tangentCoordChange_Icc_of_lt`, `Manifold.tangentCoordChange_Icc_of_lt_of_top`: the
  change of coordinates between the preferred charts at two points of the segment.
* `Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt`, `Manifold.hasMFDerivAt_subtypeVal_Icc_of_le`: the
  differential of the inclusion of the segment into the real line, read in the preferred charts.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

/-- The orientation of the line `EuclideanSpace ℝ (Fin 1)` given by its standard basis
vector. -/
def Orientation.line :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :=
  ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation

variable (x y : ℝ) [h : Fact (x < y)]

/-- Between two points of a segment other than its right end point the preferred charts agree,
so the change of coordinates of the tangent bundle is the identity. -/
theorem tangentCoordChange_Icc_of_lt {z w : Icc x y} (hz : (z : ℝ) < y) (hw : (w : ℝ) < y)
    (v : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡∂ 1) z w z v = v := by
  have h1 : achart (EuclideanHalfSpace 1) z = achart (EuclideanHalfSpace 1) w := by
    apply Subtype.ext
    simp only [coe_achart]
    rw [Icc_chartedSpaceChartAt_of_le_top hz, Icc_chartedSpaceChartAt_of_le_top hw]
  have h2 : tangentCoordChange (𝓡∂ 1) z w z = tangentCoordChange (𝓡∂ 1) z z z := by
    unfold tangentCoordChange
    rw [h1]
  rw [h2]
  exact tangentCoordChange_self (mem_extChartAt_source z)

/-- The change of coordinates from the left chart of a segment to its right chart has
differential `-1` at every interior point. -/
theorem tangentCoordChange_Icc_of_lt_of_top {z w : Icc x y} (hz : (z : ℝ) < y) (hz' : x < (z : ℝ))
    (hw : y ≤ (w : ℝ)) (v : EuclideanSpace ℝ (Fin 1)) :
    tangentCoordChange (𝓡∂ 1) z w z v = -v := by
  rw [tangentCoordChange_def]
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) z z) :=
    (𝓡∂ 1).uniqueDiffOn _ (mem_range_self _)
  set u₀ : EuclideanSpace ℝ (Fin 1) := extChartAt (𝓡∂ 1) z z with hu₀
  have hu₀0 : u₀ 0 = (z : ℝ) - x := by
    rw [hu₀]
    simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top hz, IccLeftChart]
  -- the affine model
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun u => (WithLp.toLp 2 fun _ : Fin 1 => y - x) - u
  have hφ : HasFDerivAt φ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u₀ := by
    exact (hasFDerivAt_id u₀).const_sub _
  have heq : (extChartAt (𝓡∂ 1) w) ∘ (extChartAt (𝓡∂ 1) z).symm =ᶠ[𝓝 u₀] φ := by
    have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | 0 < u 0 ∧ u 0 < y - x} := by
      apply IsOpen.inter
      · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      · exact isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
    have hmem : u₀ ∈ {u : EuclideanSpace ℝ (Fin 1) | 0 < u 0 ∧ u 0 < y - x} := by
      simp only [mem_ofPred_eq, hu₀0]
      constructor <;> linarith
    filter_upwards [hopen.mem_nhds hmem] with u hu
    obtain ⟨hu1, hu2⟩ := hu
    simp only [Function.comp_apply, extChartAt, Icc_chartedSpaceChartAt_of_le_top hz,
      Icc_chartedSpaceChartAt_of_top_le hw, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      OpenPartialHomeomorph.toFun_eq_coe, ModelWithCorners.toPartialEquiv_coe,
      ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, φ]
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [IccRightChart, IccLeftChart, modelWithCornersEuclideanHalfSpace, hu1.le]
    rw [min_eq_left (by linarith)]
    ring
  have h3 : HasFDerivWithinAt ((extChartAt (𝓡∂ 1) w) ∘ (extChartAt (𝓡∂ 1) z).symm)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (range (𝓡∂ 1)) u₀ :=
    (hφ.congr_of_eventuallyEq heq).hasFDerivWithinAt
  rw [h3.fderivWithin hu]
  rfl

/-- The inclusion of a segment into the real line, read in the preferred chart at a point other
than the right end point, has the coordinate of the line as its differential. -/
theorem hasMFDerivAt_subtypeVal_Icc_of_lt {z : Icc x y} (hz : (z : ℝ) < y) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc x y → ℝ) z
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  set u₀ : EuclideanSpace ℝ (Fin 1) := extChartAt (𝓡∂ 1) z z with hu₀
  have hu₀0 : u₀ 0 = (z : ℝ) - x := by
    rw [hu₀]
    simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top hz, IccLeftChart]
  have hφ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) => u 0 + x)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) u₀ :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).add_const x
  have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | u 0 < y - x} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  have hmem : u₀ ∈ {u : EuclideanSpace ℝ (Fin 1) | u 0 < y - x} := by
    simp only [mem_ofPred_eq, hu₀0]
    linarith
  have key : ∀ u ∈ range (𝓡∂ 1), u 0 < y - x →
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) z (Subtype.val : Icc x y → ℝ) u = u 0 + x := by
    intro u hu hlt
    obtain ⟨p, rfl⟩ := hu
    have hlt' : p.1 0 < y - x := hlt
    simp only [writtenInExtChartAt, extChartAt, Icc_chartedSpaceChartAt_of_le_top hz,
      OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, ModelWithCorners.toPartialEquiv_coe_symm,
      Function.comp_apply, ModelWithCorners.left_inv]
    simp only [IccLeftChart, modelWithCornersEuclideanHalfSpace, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, id_eq, OpenPartialHomeomorph.coe_mk_symm,
      PartialEquiv.coe_symm_mk, ModelWithCorners.mk_coe, PartialEquiv.coe_trans,
      OpenPartialHomeomorph.toFun_eq_coe, Function.comp_apply,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_coe]
    rw [min_eq_left (by linarith)]
  refine hφ.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem_nhdsWithin _ (hopen.mem_nhds hmem)] with u hu
    exact key u hu.1 hu.2
  · exact key u₀ ⟨chartAt (EuclideanHalfSpace 1) z z, rfl⟩ hmem

/-- The inclusion of a segment into the real line, read in the preferred chart at the right end
point, has minus the coordinate of the line as its differential: that chart reverses the
parameter. -/
theorem hasMFDerivAt_subtypeVal_Icc_of_le {z : Icc x y} (hz : y ≤ (z : ℝ)) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc x y → ℝ) z
      (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  set u₀ : EuclideanSpace ℝ (Fin 1) := extChartAt (𝓡∂ 1) z z with hu₀
  have hu₀0 : u₀ 0 = y - (z : ℝ) := by
    rw [hu₀]
    simp [extChartAt, Icc_chartedSpaceChartAt_of_top_le hz, IccRightChart]
  have hφ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) => y - u 0)
      (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) u₀ :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).const_sub y
  have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | u 0 < y - x} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  have hmem : u₀ ∈ {u : EuclideanSpace ℝ (Fin 1) | u 0 < y - x} := by
    simp only [mem_ofPred_eq, hu₀0]
    linarith [h.out]
  have key : ∀ u ∈ range (𝓡∂ 1), u 0 < y - x →
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) z (Subtype.val : Icc x y → ℝ) u = y - u 0 := by
    intro u hu hlt
    obtain ⟨p, rfl⟩ := hu
    have hlt' : p.1 0 < y - x := hlt
    simp only [writtenInExtChartAt, extChartAt, Icc_chartedSpaceChartAt_of_top_le hz,
      OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, ModelWithCorners.toPartialEquiv_coe_symm,
      Function.comp_apply, ModelWithCorners.left_inv]
    simp only [IccRightChart, modelWithCornersEuclideanHalfSpace, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, id_eq, OpenPartialHomeomorph.coe_mk_symm,
      PartialEquiv.coe_symm_mk, ModelWithCorners.mk_coe, PartialEquiv.coe_trans,
      OpenPartialHomeomorph.toFun_eq_coe, Function.comp_apply,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_coe]
    rw [max_eq_left (by linarith)]
  refine hφ.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem_nhdsWithin _ (hopen.mem_nhds hmem)] with u hu
    exact key u hu.1 hu.2
  · exact key u₀ ⟨chartAt (EuclideanHalfSpace 1) z z, rfl⟩ hmem

/-- The map `v ↦ -v` of the line reverses its orientation. -/
theorem Orientation.map_neg_line :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
      (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      Orientation.line = -Orientation.line := by
  rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
  have : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [this, LinearMap.det_smul]
  simp

/-- The standard orientation of the segment `Set.Icc x y`, `x < y`, a manifold with boundary
modelled on the half line: the direction of increasing parameter is positive.  In Mathlib's
preferred charts this is the orientation `Manifold.Orientation.line` of the basis vector of
`EuclideanSpace ℝ (Fin 1)` at every point `s < y`, and its opposite at the right end point `y`,
where the preferred chart is `s ↦ y - s`.

See more: standard textbooks
Convention: the positive direction is that of increasing parameter, so that the inclusion of the segment into the real line preserves orientation. -/
def Orientation.icc : Orientation (𝓡∂ 1) (Icc x y) where
  toFun z := if (z : ℝ) < y then Orientation.line else -Orientation.line
  locally_const x₀ := by
    by_cases hx₀ : (x₀ : ℝ) < y
    · have hopen : IsOpen {z : Icc x y | (z : ℝ) < y} :=
        isOpen_lt continuous_subtype_val continuous_const
      filter_upwards [hopen.mem_nhds hx₀] with z hz
      have hz' : (z : ℝ) < y := hz
      refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)), fun v => ?_, ?_⟩
      · exact (tangentCoordChange_Icc_of_lt x y hz' hx₀ v).symm
      · show _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))
          (if (z : ℝ) < y then Orientation.line else -Orientation.line) =
            if (x₀ : ℝ) < y then Orientation.line else -Orientation.line
        rw [if_pos hz', if_pos hx₀, _root_.Orientation.map_refl]
        rfl
    · have hopen : IsOpen {z : Icc x y | x < (z : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have hx₀' : x < (x₀ : ℝ) := lt_of_lt_of_le h.out (not_lt.1 hx₀)
      filter_upwards [hopen.mem_nhds hx₀'] with z hz
      have hz' : x < (z : ℝ) := hz
      by_cases hzy : (z : ℝ) < y
      · refine ⟨(LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
          fun v => ?_, ?_⟩
        · exact (tangentCoordChange_Icc_of_lt_of_top x y hzy hz' (not_lt.1 hx₀) v).symm
        · show _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
            (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
            (if (z : ℝ) < y then Orientation.line else -Orientation.line) =
              if (x₀ : ℝ) < y then Orientation.line else -Orientation.line
          rw [if_pos hzy, if_neg hx₀]
          exact Orientation.map_neg_line
      · have hzx : z = x₀ := by
          apply Subtype.ext
          exact le_antisymm (z.2.2.trans (not_lt.1 hx₀)) (x₀.2.2.trans (not_lt.1 hzy))
        subst hzx
        refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)), fun v => ?_, ?_⟩
        · exact (tangentCoordChange_self (I := 𝓡∂ 1) (mem_extChartAt_source z)).symm
        · show _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
            (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))
            (if (z : ℝ) < y then Orientation.line else -Orientation.line) =
              if (z : ℝ) < y then Orientation.line else -Orientation.line
          rw [_root_.Orientation.map_refl]
          rfl

end Manifold
