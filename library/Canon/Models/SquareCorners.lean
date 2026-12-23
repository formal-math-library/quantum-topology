import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Canon.Lemmas.Bordism.UnitSquare

/-!
# The unit square as an oriented surface with corners

The square `[0, 1]²`, charted on the quadrant by products of the two charts of `[0, 1]`, with the
orientation of the plane: a compact surface with four corners. The chart of `[0, 1]` that the
preferred chart uses at the end point `1` reverses the interval, so the orientation sign is `-1`
at the points with exactly one coordinate equal to `1`.
-/

open Set Topology Filter
open scoped ContDiff Manifold

noncomputable section

namespace Canon.Models.SquareCorners

open SquareTwoBordism

/-- The plane `ℝ²`, the model vector space of the quadrant. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The model with corners of the quadrant. -/
abbrev quadrantModel : ModelWithCorners ℝ Plane (EuclideanQuadrant 2) :=
  modelWithCornersEuclideanQuadrant 2

/-- The direction of the preferred chart of `[0, 1]` at `u`: `-1` at `1`, else `1`. -/
def slope (u : unitInterval) : ℝ := if (u : ℝ) < 1 then 1 else -1

/-- The chart of `[0, 1]` at `u` is affine of slope `slope u`. -/
theorem chartAt_unitInterval_apply (u v : unitInterval) :
    (chartAt (EuclideanHalfSpace 1) u v).1 0 = slope u * v + (1 - slope u) / 2 := by
  unfold slope
  by_cases h : (u : ℝ) < 1
  · rw [Icc_chartedSpaceChartAt_of_le_top h, IccLeftChart_apply, if_pos h]
    show (v : ℝ) - 0 = _
    ring
  · rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h), IccRightChart_apply, if_neg h]
    show 1 - (v : ℝ) = _
    ring

/-- The inverse of the chart of `[0, 1]` at `u` is affine on `[0, 1]`. -/
theorem chartAt_unitInterval_symm_apply (u : unitInterval) (z : EuclideanHalfSpace 1)
    (hz : z.1 0 ≤ 1) :
    (((chartAt (EuclideanHalfSpace 1) u).symm z : unitInterval) : ℝ) =
      slope u * z.1 0 + (1 - slope u) / 2 := by
  unfold slope
  by_cases h : (u : ℝ) < 1
  · rw [Icc_chartedSpaceChartAt_of_le_top h, if_pos h]
    show min (z.1 0 + 0) 1 = _
    rw [add_zero, min_eq_left hz]
    ring
  · rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h), if_neg h]
    show max (1 - z.1 0) 0 = _
    rw [max_eq_left (by linarith)]
    ring

/-- A point of `[0, 1]` has coordinate less than `1` in its own chart. -/
theorem chartAt_unitInterval_self_lt (u : unitInterval) :
    (chartAt (EuclideanHalfSpace 1) u u).1 0 < 1 := by
  rw [chartAt_unitInterval_apply]
  unfold slope
  by_cases h : (u : ℝ) < 1
  · rw [if_pos h]; linarith
  · rw [if_neg h]; have := u.2.2; linarith

/-- The diagonal map `(u, v) ↦ (α u, β v)` of the plane. -/
def diag (α β : ℝ) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) α) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) β)

/-- The sign of the chart at `p`, the product of the two slopes. -/
def chartSign (p : Sq) : SignType := SignType.sign (slope (sc p) * slope (tc p))

/-- The Jacobian sign of the chart at `q`, read in the chart at `y`. -/
theorem cornerJacobianSign_chart (q : Sq) {y : Sq} (hy : y ∈ (chart q).source) :
    cornerJacobianSign (chart q) y = chartSign q * chartSign y := by
  set a := slope (sc q) * slope (sc y) with ha
  set b := slope (tc q) * slope (tc y) with hb
  set z : Plane := (chart y y).1 with hz
  have hd : HasMFDerivAt quadrantModel quadrantModel (chart q) y (diag a b) := by
    refine ⟨(chart q).continuousAt hy, ?_⟩
    change HasFDerivWithinAt _ (diag a b) (range quadrantModel) z
    refine (((diag a b).hasFDerivAt (x := z)).add_const
      ((WithLp.toLp 2 ![slope (sc q) * ((1 - slope (sc y)) / 2) + (1 - slope (sc q)) / 2,
        slope (tc q) * ((1 - slope (tc y)) / 2) + (1 - slope (tc q)) / 2] : Plane)))
      |>.hasFDerivWithinAt.congr_of_eventuallyEq ?h ?hx
    case hx => exact Filter.EventuallyEq.eq_of_nhdsWithin ?h (mem_range_self (chart y y))
    have hnhds : ∀ᶠ w : Plane in 𝓝 z, w 0 < 1 ∧ w 1 < 1 :=
      ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)).mem_nhds
        ⟨chartAt_unitInterval_self_lt (sc y), chartAt_unitInterval_self_lt (tc y)⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with w hwr hw
    have hsymm : (quadrantModel.symm w).1 = w := quadrantModel.right_inv hwr
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    change ((chart q) ((chart y).symm (quadrantModel.symm w))).1 = _
    ext i
    fin_cases i
    · change (chartAt (EuclideanHalfSpace 1) (sc q)
          (sc ((chart y).symm (quadrantModel.symm w)))).1 0 = _
      rw [chartAt_unitInterval_apply]
      change slope (sc q) * (((chartAt (EuclideanHalfSpace 1) (sc y)).symm
        (⟨WithLp.toLp 2 fun _ => (quadrantModel.symm w).1 0, (quadrantModel.symm w).2 0⟩ : EuclideanHalfSpace 1) :
          unitInterval) : ℝ) + _ = _
      rw [chartAt_unitInterval_symm_apply _ _ (by simpa [hsymm] using hw.1.le)]
      simp [hsymm, diag, ha]
      ring
    · change (chartAt (EuclideanHalfSpace 1) (tc q)
          (tc ((chart y).symm (quadrantModel.symm w)))).1 0 = _
      rw [chartAt_unitInterval_apply]
      change slope (tc q) * (((chartAt (EuclideanHalfSpace 1) (tc y)).symm
        (⟨WithLp.toLp 2 fun _ => (quadrantModel.symm w).1 1, (quadrantModel.symm w).2 1⟩ : EuclideanHalfSpace 1) :
          unitInterval) : ℝ) + _ = _
      rw [chartAt_unitInterval_symm_apply _ _ (by simpa [hsymm] using hw.2.le)]
      simp [hsymm, diag, hb]
      ring
  have hdet : (diag a b).det = a * b := by
    change LinearMap.det (diag a b : Plane →ₗ[ℝ] Plane) = a * b
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, diag]
  unfold cornerJacobianSign chartSign
  rw [hd.mfderiv]
  refine (congrArg SignType.sign hdet).trans ?_
  rw [← sign_mul, ha, hb]
  congr 1
  ring

/-- The square as an oriented surface with corners, with the orientation of the plane. -/
def square : OrientedMfldCorners where
  carrier := Sq
  sign := chartSign
  sign_ne_zero p := by
    unfold chartSign slope
    split_ifs <;> norm_num
  eventually_eq e he x hx := by
    obtain ⟨q, rfl⟩ := he
    have h : ∀ y : Sq, chartSign y * chartSign y = 1 := fun y => by
      unfold chartSign slope
      split_ifs <;> norm_num
    filter_upwards [(chart q).open_source.mem_nhds hx] with y hy
    rw [cornerJacobianSign_chart q hy, cornerJacobianSign_chart q hx, mul_left_comm, h,
      mul_left_comm (chartSign x), h]

end Canon.Models.SquareCorners
