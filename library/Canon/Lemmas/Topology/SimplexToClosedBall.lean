import Canon.Topology.SimplexBall

/-!
# Properties of the radial map from the simplex to the ball

The radial map `stdSimplex.toClosedBall n` from the standard `n`-simplex to the closed unit ball
of `ℝ^n` sends the boundary of the simplex, the points with a vanishing coordinate, into the
unit sphere. For `n = 1` it sends the vertices `0` and `1` to the end points `-1` and `1` of the
interval.
-/

open Set Metric

namespace stdSimplex

/-- The point of `ℝ^n` underlying a value of the radial map. -/
theorem coe_toClosedBall (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    (toClosedBall n x : Fin n → ℝ) =
      gaugeRescale (chartRegion n) (closedBall (0 : Fin n → ℝ) 1) (barycentricChart n x) :=
  rfl

/-- The norm of the image of a point under the radial map is the gauge of its chart image with
respect to the image simplex. -/
theorem norm_toClosedBall (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    ‖(toClosedBall n x : Fin n → ℝ)‖ = gauge (chartRegion n) (barycentricChart n x) := by
  have h := gauge_gaugeRescale (chartRegion n) (t := closedBall (0 : Fin n → ℝ) 1)
    (absorbent_nhds_zero (closedBall_mem_nhds 0 one_pos))
    (NormedSpace.isVonNBounded_closedBall ℝ _ 1) (barycentricChart n x)
  rw [gauge_closedBall zero_le_one, div_one] at h
  exact h

/-- The sum of the coordinates of the chart image of a point `x` is `1 / (n + 1) - x 0`. -/
theorem sum_barycentricChart (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    ∑ i, barycentricChart n x i = ((n : ℝ) + 1)⁻¹ - x.1 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := x.2.2
  rw [Fin.sum_univ_succ] at h1
  unfold barycentricChart
  rw [Finset.sum_sub_distrib]
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination h1 - h2

/-- On the boundary of the simplex, where some coordinate vanishes, the gauge of the chart
image with respect to the image simplex is `1`. -/
theorem gauge_barycentricChart_of_apply_eq_zero (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : x.1 i = 0) :
    gauge (chartRegion n) (barycentricChart n x) = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn
  refine le_antisymm (gauge_le_one_of_mem (barycentricChart_mem n x)) (not_lt.mp fun hlt => ?_)
  obtain ⟨b, hb0, hb1, k, hk, hkx⟩ :=
    exists_lt_of_gauge_lt (absorbent_nhds_zero (chartRegion_mem_nhds n)) hlt
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have h1 := sum_barycentricChart n x
    rw [hi, sub_zero, ← hkx] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
    have h2 := hk.2
    nlinarith
  · have h1 : barycentricChart n x j = -((n : ℝ) + 1)⁻¹ := by
      unfold barycentricChart
      rw [hi, zero_sub]
    rw [← hkx] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 := hk.1 j
    nlinarith

/-- The radial map sends the boundary of the simplex, where some coordinate vanishes, into the
unit sphere. -/
theorem toClosedBall_mem_sphere (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1))
    (hi : x.1 i = 0) : (toClosedBall n x : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_toClosedBall,
    gauge_barycentricChart_of_apply_eq_zero n x i hi]

/-- The chart image of the vertex `1` of the standard `1`-simplex. -/
theorem barycentricChart_one_vertex_one :
    barycentricChart 1 (vertex (S := ℝ) (1 : Fin 2)) = fun _ => (2 : ℝ)⁻¹ := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  unfold barycentricChart
  have h1 : (vertex (S := ℝ) (1 : Fin 2)).1 (Fin.succ (0 : Fin 1)) = 1 := by
    simp
  rw [h1]
  norm_num

/-- The chart image of the vertex `0` of the standard `1`-simplex. -/
theorem barycentricChart_one_vertex_zero :
    barycentricChart 1 (vertex (S := ℝ) (0 : Fin 2)) = fun _ => -(2 : ℝ)⁻¹ := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  unfold barycentricChart
  have h1 : (vertex (S := ℝ) (0 : Fin 2)).1 (Fin.succ (0 : Fin 1)) = 0 := by
    simp
  rw [h1]
  norm_num

/-- The radial map of the standard `1`-simplex sends the vertex `1` to the point `1` of the
interval `[-1, 1]`. -/
theorem coe_toClosedBall_one_vertex_one :
    (toClosedBall 1 (vertex (S := ℝ) (1 : Fin 2)) : Fin 1 → ℝ) = fun _ => 1 := by
  have hg := gauge_barycentricChart_of_apply_eq_zero 1 (vertex (S := ℝ) (1 : Fin 2)) 0
    (by simp)
  rw [coe_toClosedBall, gaugeRescale_def, hg, gauge_closedBall zero_le_one, div_one,
    barycentricChart_one_vertex_one]
  have hnorm : ‖(fun _ : Fin 1 => (2 : ℝ)⁻¹)‖ = 2⁻¹ := by
    rw [pi_norm_const, Real.norm_of_nonneg (by norm_num)]
  rw [hnorm]
  funext i
  simp

/-- The radial map of the standard `1`-simplex sends the vertex `0` to the point `-1` of the
interval `[-1, 1]`. -/
theorem coe_toClosedBall_one_vertex_zero :
    (toClosedBall 1 (vertex (S := ℝ) (0 : Fin 2)) : Fin 1 → ℝ) = fun _ => -1 := by
  have hg := gauge_barycentricChart_of_apply_eq_zero 1 (vertex (S := ℝ) (0 : Fin 2)) 1
    (by simp)
  rw [coe_toClosedBall, gaugeRescale_def, hg, gauge_closedBall zero_le_one, div_one,
    barycentricChart_one_vertex_zero]
  have hnorm : ‖(fun _ : Fin 1 => -(2 : ℝ)⁻¹)‖ = 2⁻¹ := by
    rw [pi_norm_const, norm_neg, Real.norm_of_nonneg (by norm_num)]
  rw [hnorm]
  funext i
  simp

end stdSimplex
