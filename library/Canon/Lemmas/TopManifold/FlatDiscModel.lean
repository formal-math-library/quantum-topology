/-
The standard flat disc in the half-space of dimension four.
-/
import Canon.Lemmas.Manifold.HalfSpaceDiscModel

/-!
# The standard flat disc in the half-space

The thickened standard disc of `Canon.Lemmas.Manifold.HalfSpaceDiscModel` gives coordinates on
the open set where the scale is positive, the points over the circle going to the boundary: a
flat disc.

## Main definitions and results

* `TopManifold.FlatDiscModel.flatDisc`: the flat disc.
* `TopManifold.FlatDiscModel.isOpenEmbedding_flatDisc`,
  `TopManifold.FlatDiscModel.flatDisc_mem_boundary_iff`: what it is.
* `TopManifold.FlatDiscModel.edge`, `TopManifold.FlatDiscModel.twist`: the circle in the disc,
  and a twist of the fibre along it.
-/

open Set Metric Filter Manifold.HalfSpace Manifold.HalfSpace.DiscModel
open scoped Manifold Topology ContDiff

noncomputable section

namespace TopManifold.FlatDiscModel

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : Plane) 1

/-- The unit circle. -/
abbrev UnitCircle : Type := sphere (0 : Plane) 1

/-- The scale of a point with coordinates `(u, v)` is `exp v₀`. -/
theorem scale_thickCoord (p : Plane × Plane) : scale (thickCoord p) = Real.exp (p.2 0) := by
  have hk : thickCoord p 0 ^ 2 + 4 * (thickCoord p 1 ^ 2 + thickCoord p 2 ^ 2) =
      (Real.exp (p.2 0) * (1 + (p.1 0 ^ 2 + p.1 1 ^ 2))) ^ 2 := by
    simp only [thickCoord_zero, thickCoord_one, thickCoord_two]
    ring
  rw [scale, hk, Real.sqrt_sq (by positivity), thickCoord_zero]
  ring

/-- The scale is continuous. -/
theorem continuous_scale : Continuous scale := by
  unfold scale
  fun_prop

/-- The points of positive scale form an open set. -/
theorem isOpen_scale_pos : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < scale y} :=
  isOpen_lt continuous_const continuous_scale

/-- Where the scale is positive the inverse is a right inverse. -/
theorem thickCoord_thickInv {y : EuclideanSpace ℝ (Fin 4)} (hy : 0 < scale y) :
    thickCoord (thickInv y) = y := by
  have hd : 0 ≤ y 0 ^ 2 + 4 * (y 1 ^ 2 + y 2 ^ 2) := by positivity
  have hs := Real.sq_sqrt hd
  have key : scale y ^ 2 - y 0 * scale y = y 1 ^ 2 + y 2 ^ 2 := by
    unfold scale
    linear_combination hs / 4
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show Real.exp (Real.log (scale y)) * (1 - ((y 1 / scale y) ^ 2 + (y 2 / scale y) ^ 2)) = y 0
    rw [Real.exp_log hy]
    field_simp
    linear_combination key
  · show Real.exp (Real.log (scale y)) * (y 1 / scale y) = y 1
    rw [Real.exp_log hy, mul_div_cancel₀ _ hy.ne']
  · show Real.exp (Real.log (scale y)) * (y 2 / scale y) = y 2
    rw [Real.exp_log hy, mul_div_cancel₀ _ hy.ne']
  · rfl

/-- At a point of the half-space of positive scale the inverse is smooth. -/
theorem contDiffAt_thickInv_of_pos {y : EuclideanSpace ℝ (Fin 4)} (h0 : 0 ≤ y 0)
    (hy : 0 < scale y) : ContDiffAt ℝ ∞ thickInv y := by
  refine contDiffAt_thickInv h0 (lt_of_le_of_ne (by positivity) fun h => hy.ne' ?_)
  have h1 : y 0 ^ 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  rw [scale, ← h, Real.sqrt_zero, pow_eq_zero_iff two_ne_zero |>.1 h1]
  simp

/-- The circle as the edge of the disc. -/
def edge (s : UnitCircle) : Disc := ⟨s, sphere_subset_closedBall s.2⟩

/-- The map of the circle into the disc is continuous. -/
theorem continuous_edge : Continuous edge := continuous_subtype_val.subtype_mk _

/-- The fibre twisted once along the circle: multiplication by the point of the circle. -/
def twist (s : UnitCircle) (v : Plane) : Plane :=
  !₂[(s : Plane) 0 * v 0 - (s : Plane) 1 * v 1, (s : Plane) 1 * v 0 + (s : Plane) 0 * v 1]

/-- The twist is continuous. -/
theorem continuous_twist : Continuous fun p : UnitCircle × Plane => twist p.1 p.2 := by
  unfold twist
  fun_prop

/-- The twist keeps norms. -/
theorem norm_twist (s : UnitCircle) (v : Plane) : ‖twist s v‖ = ‖v‖ := by
  have hs : (s : Plane) 0 ^ 2 + (s : Plane) 1 ^ 2 = 1 := by
    rw [← norm_sq_eq, mem_sphere_zero_iff_norm.1 s.2, one_pow]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq]
  show ((s : Plane) 0 * v 0 - (s : Plane) 1 * v 1) ^ 2 +
    ((s : Plane) 1 * v 0 + (s : Plane) 0 * v 1) ^ 2 = _
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hs

/-- The flat disc. -/
def flatDisc (p : Disc × Plane) : EuclideanHalfSpace 4 :=
  ⟨thickCoord (p.1, p.2), thickCoord_zero_nonneg (mem_closedBall_zero_iff.1 p.1.2)⟩

/-- Exactly the points over the circle go to the boundary. -/
theorem flatDisc_mem_boundary_iff (p : Disc × Plane) :
    flatDisc p ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) ↔ ‖(p.1 : Plane)‖ = 1 :=
  mem_boundary_iff.trans thickCoord_zero_eq_zero_iff

/-- Over the disc the thickened disc is the flat disc. -/
theorem thick_eq_flatDisc (x : Disc) (v : Plane) : thick ((x : Plane), v) = flatDisc (x, v) :=
  Subtype.ext (val_thick (p := ((x : Plane), v)) (mem_closedBall_zero_iff.1 x.2))

/-- The flat disc is an open embedding. -/
theorem isOpenEmbedding_flatDisc : Topology.IsOpenEmbedding flatDisc := by
  let U : Set (EuclideanHalfSpace 4) := {z | 0 < scale z.1}
  have hmem : ∀ z : U, (thickInv z.1.1).1 ∈ closedBall (0 : Plane) 1 := fun z => by
    have h : (0 : ℝ) ≤ thickCoord (thickInv z.1.1) 0 := by
      rw [thickCoord_thickInv z.2]
      exact z.1.2
    rw [thickCoord_zero, ← DiscModel.norm_sq_eq, mul_nonneg_iff_of_pos_left (Real.exp_pos _),
      sub_nonneg, pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
    exact mem_closedBall_zero_iff.2 h
  have hc : Continuous fun z : U => thickInv z.1.1 := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z : U => z.1.1) (contDiffAt_thickInv_of_pos z.1.2 z.2).continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  let e : Disc × Plane ≃ₜ U :=
    { toFun := fun p => ⟨flatDisc p, show 0 < scale (thickCoord _) by
        rw [scale_thickCoord]; exact Real.exp_pos _⟩
      invFun := fun z => (⟨(thickInv z.1.1).1, hmem z⟩, (thickInv z.1.1).2)
      left_inv := fun p => by
        have h := thickInv_thickCoord (p.1.1, p.2)
        exact Prod.ext (Subtype.ext (congrArg (fun q : Plane × Plane => q.1) h))
          (congrArg (fun q : Plane × Plane => q.2) h)
      right_inv := fun z => Subtype.ext (Subtype.ext (thickCoord_thickInv z.2))
      continuous_toFun := ((contDiff_thickCoord.continuous.comp
        (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd)).subtype_mk
          _).subtype_mk _
      continuous_invFun := (hc.fst.subtype_mk _).prodMk hc.snd }
  exact (isOpen_scale_pos.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding

/-- The circle shrunk by `r`, a number taken into `[0, 1]`. -/
def shrink (r : ℝ) (s : UnitCircle) : Disc :=
  ⟨(1 - (projIcc 0 1 zero_le_one r : ℝ)) • (s : Plane), by
    have h := (projIcc 0 1 zero_le_one r).2
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 s.2,
      Real.norm_of_nonneg (sub_nonneg.2 h.2)]
    linarith [h.1]⟩

/-- Not shrunk at all, the circle is the edge. -/
theorem shrink_zero (s : UnitCircle) : shrink 0 s = edge s :=
  Subtype.ext (by simp [shrink, edge])

/-- Pushoffs of slightly shrunk circles are continuous in all variables. -/
theorem continuous_flatDisc_shrink :
    Continuous fun p : (ℝ × Plane) × UnitCircle => flatDisc (shrink p.1.1 p.2, p.1.2) :=
  isOpenEmbedding_flatDisc.continuous.comp <| Continuous.prodMk
    (Continuous.subtype_mk (f := fun p : (ℝ × Plane) × UnitCircle =>
      (1 - (projIcc 0 1 zero_le_one p.1.1 : ℝ)) • (p.2 : Plane))
      (by fun_prop) _) (by fun_prop)

/-- A neighbourhood of the boundary circle contains all small pushoffs of slightly shrunk
circles. -/
theorem exists_pos_forall_mem {U : Set (EuclideanHalfSpace 4)} (hU : IsOpen U)
    (hK : ∀ s : UnitCircle, flatDisc (edge s, 0) ∈ U) :
    ∃ ε > 0, ∀ (r : ℝ) (w : Plane), |r| < ε → ‖w‖ < ε → ∀ s, flatDisc (shrink r s, w) ∈ U := by
  refine (Metric.eventually_nhds_iff.1
    ((isCompact_univ (X := UnitCircle)).eventually_forall_of_forall_eventually
      (x₀ := ((0 : ℝ), (0 : Plane))) (P := fun q s => flatDisc (shrink q.1 s, q.2) ∈ U) fun s _ =>
        continuous_flatDisc_shrink.continuousAt.eventually_mem (hU.mem_nhds ?_))).imp
    fun ε h => ⟨h.1, fun r w hr hw s => h.2 (y := (r, w)) ?_ s (mem_univ s)⟩
  · rw [shrink_zero]
    exact hK s
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, dist_zero_right]
    exact ⟨hr, hw⟩

end TopManifold.FlatDiscModel

end
