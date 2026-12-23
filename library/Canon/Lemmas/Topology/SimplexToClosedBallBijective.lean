import Canon.Lemmas.Topology.SimplexToClosedBall
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The radial map from the simplex to the ball is a homeomorphism of pairs

The radial map `stdSimplex.toClosedBall n` from the standard `n`-simplex to the closed unit ball
of `ℝ^n` (for the supremum norm) is injective and surjective, hence a closed embedding and a
homeomorphism, and a point is sent to the unit sphere exactly when one of its coordinates
vanishes: the map is a homeomorphism of the pair (simplex, boundary) onto the pair
(ball, sphere).

## Main results

* `stdSimplex.toClosedBall_injective`, `stdSimplex.toClosedBall_surjective`: the radial map is a
  bijection.
* `stdSimplex.norm_toClosedBall_eq_one_iff`: the image of a point has norm one exactly when one
  of the coordinates of the point vanishes.
* `stdSimplex.isEmbedding_toClosedBall`: the radial map is a topological embedding.
* `stdSimplex.toClosedBallHomeomorph`: the radial map as a homeomorphism.
-/

open Set Metric

namespace stdSimplex

/-- Every coordinate of a point of `chartRegion n` is at most one. -/
theorem apply_le_one_of_mem_chartRegion (n : ℕ) {y : Fin n → ℝ} (hy : y ∈ chartRegion n)
    (i : Fin n) : y i ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  have h3 : ∑ j ∈ Finset.univ.erase i, -((n : ℝ) + 1)⁻¹ ≤ ∑ j ∈ Finset.univ.erase i, y j :=
    Finset.sum_le_sum fun j _ => hy.1 j
  have h4 : ∑ j ∈ Finset.univ.erase i, y j + y i = ∑ j, y j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have h5 := hy.2
  have h6 : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => by
      subst h
      exact i.elim0)
    push_cast [Nat.cast_sub h1]
    ring
  rw [Finset.sum_const, nsmul_eq_mul, h6] at h3
  nlinarith

/-- The region `chartRegion n` lies in the closed unit ball. -/
theorem chartRegion_subset_closedBall (n : ℕ) :
    chartRegion n ⊆ closedBall (0 : Fin n → ℝ) 1 := by
  intro y hy
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hy.1 i], apply_le_one_of_mem_chartRegion n hy i⟩

/-- The region `chartRegion n` is bounded. -/
theorem isVonNBounded_chartRegion (n : ℕ) : Bornology.IsVonNBounded ℝ (chartRegion n) :=
  (NormedSpace.isVonNBounded_closedBall ℝ _ 1).subset (chartRegion_subset_closedBall n)

/-- The region `chartRegion n` is closed. -/
theorem isClosed_chartRegion (n : ℕ) : IsClosed (chartRegion n) := by
  have h : chartRegion n =
      (⋂ i, {y : Fin n → ℝ | -((n : ℝ) + 1)⁻¹ ≤ y i}) ∩ {y | ∑ i, y i ≤ ((n : ℝ) + 1)⁻¹} := by
    ext y
    simp [chartRegion]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The points of `ℝ^n` all of whose coordinates exceed `-1 / (n + 1)` and whose coordinate sum
is less than `1 / (n + 1)` form an open set. -/
theorem isOpen_setOf_lt_sum_lt (n : ℕ) :
    IsOpen {y : Fin n → ℝ | (∀ i, -((n : ℝ) + 1)⁻¹ < y i) ∧ ∑ i, y i < ((n : ℝ) + 1)⁻¹} := by
  have h : {y : Fin n → ℝ | (∀ i, -((n : ℝ) + 1)⁻¹ < y i) ∧ ∑ i, y i < ((n : ℝ) + 1)⁻¹} =
      (⋂ i, {y : Fin n → ℝ | -((n : ℝ) + 1)⁻¹ < y i}) ∩ {y | ∑ i, y i < ((n : ℝ) + 1)⁻¹} := by
    ext y
    simp
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The barycentric chart is injective: the coordinate of index `0` is recovered from the
others, the coordinates of a point of the simplex having sum one. -/
theorem barycentricChart_injective (n : ℕ) : Function.Injective (barycentricChart n) := by
  intro x y hxy
  have hs : ∀ i : Fin n, x.1 i.succ = y.1 i.succ := fun i => by
    have h := congrFun hxy i
    unfold barycentricChart at h
    linarith
  have h0 : x.1 0 = y.1 0 := by
    have hx := x.2.2
    have hy := y.2.2
    rw [Fin.sum_univ_succ] at hx hy
    have h1 : ∑ i : Fin n, x.1 i.succ = ∑ i : Fin n, y.1 i.succ :=
      Finset.sum_congr rfl fun i _ => hs i
    linarith
  refine Subtype.ext (funext fun i => ?_)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact h0
  · exact hs j

/-- Every point of `chartRegion n` is the chart image of a point of the simplex. -/
theorem exists_barycentricChart_eq (n : ℕ) {y : Fin n → ℝ} (hy : y ∈ chartRegion n) :
    ∃ x : stdSimplex ℝ (Fin (n + 1)), barycentricChart n x = y := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  refine ⟨⟨Fin.cons (((n : ℝ) + 1)⁻¹ - ∑ i, y i) fun i => y i + ((n : ℝ) + 1)⁻¹, ?_, ?_⟩, ?_⟩
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [Fin.cons_zero]
      linarith [hy.2]
    · rw [Fin.cons_succ]
      linarith [hy.1 j]
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  · funext i
    unfold barycentricChart
    simp only [Fin.cons_succ]
    ring

/-- The image of the barycentric chart is exactly `chartRegion n`. -/
theorem range_barycentricChart (n : ℕ) : range (barycentricChart n) = chartRegion n := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact barycentricChart_mem n x
  · exact fun hy => exists_barycentricChart_eq n hy

/-- The radial rescaling of `ℝ^n` that takes `chartRegion n` to the closed unit ball is
injective. -/
theorem gaugeRescale_chartRegion_injective (n : ℕ) :
    Function.Injective (gaugeRescale (chartRegion n) (closedBall (0 : Fin n → ℝ) 1)) :=
  (gaugeRescaleEquiv (chartRegion n) (closedBall (0 : Fin n → ℝ) 1)
    (absorbent_nhds_zero (chartRegion_mem_nhds n)) (isVonNBounded_chartRegion n)
    (absorbent_nhds_zero (closedBall_mem_nhds 0 one_pos))
    (NormedSpace.isVonNBounded_closedBall ℝ _ 1)).injective

/-- The radial map from the simplex to the closed unit ball is injective. -/
theorem toClosedBall_injective (n : ℕ) : Function.Injective (toClosedBall n) := by
  intro x y hxy
  have h : (toClosedBall n x : Fin n → ℝ) = toClosedBall n y := congrArg Subtype.val hxy
  rw [coe_toClosedBall, coe_toClosedBall] at h
  exact barycentricChart_injective n (gaugeRescale_chartRegion_injective n h)

/-- The radial map from the simplex to the closed unit ball is surjective. -/
theorem toClosedBall_surjective (n : ℕ) : Function.Surjective (toClosedBall n) := by
  rintro ⟨z, hz⟩
  have hCa : Absorbent ℝ (chartRegion n) := absorbent_nhds_zero (chartRegion_mem_nhds n)
  have hCb : Bornology.IsVonNBounded ℝ (chartRegion n) := isVonNBounded_chartRegion n
  have hBa : Absorbent ℝ (closedBall (0 : Fin n → ℝ) 1) :=
    absorbent_nhds_zero (closedBall_mem_nhds 0 one_pos)
  have hBb : Bornology.IsVonNBounded ℝ (closedBall (0 : Fin n → ℝ) 1) :=
    NormedSpace.isVonNBounded_closedBall ℝ _ 1
  have hg : gauge (chartRegion n)
      (gaugeRescale (closedBall (0 : Fin n → ℝ) 1) (chartRegion n) z) ≤ 1 := by
    rw [gauge_gaugeRescale _ hCa hCb, gauge_closedBall zero_le_one, div_one]
    exact mem_closedBall_zero_iff.mp hz
  have hmem : gaugeRescale (closedBall (0 : Fin n → ℝ) 1) (chartRegion n) z ∈ chartRegion n := by
    have h := (gauge_le_one_iff_mem_closure (convex_chartRegion n) (chartRegion_mem_nhds n)).mp hg
    rwa [(isClosed_chartRegion n).closure_eq] at h
  obtain ⟨x, hx⟩ := exists_barycentricChart_eq n hmem
  refine ⟨x, Subtype.ext ?_⟩
  rw [coe_toClosedBall, hx, gaugeRescale_gaugeRescale hCa hCb, gaugeRescale_self_apply hBa hBb]

/-- The radial map from the simplex to the closed unit ball is a bijection. -/
theorem toClosedBall_bijective (n : ℕ) : Function.Bijective (toClosedBall n) :=
  ⟨toClosedBall_injective n, toClosedBall_surjective n⟩

/-- At a point of the simplex all of whose coordinates are positive, the gauge of the chart
image with respect to the image simplex is less than one. -/
theorem gauge_barycentricChart_lt_one (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1)))
    (hx : ∀ i, 0 < x.1 i) : gauge (chartRegion n) (barycentricChart n x) < 1 := by
  have hU : barycentricChart n x ∈
      {y : Fin n → ℝ | (∀ i, -((n : ℝ) + 1)⁻¹ < y i) ∧ ∑ i, y i < ((n : ℝ) + 1)⁻¹} := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hx i.succ
      unfold barycentricChart
      linarith
    · rw [sum_barycentricChart]
      linarith [hx 0]
  have hsub : {y : Fin n → ℝ | (∀ i, -((n : ℝ) + 1)⁻¹ < y i) ∧ ∑ i, y i < ((n : ℝ) + 1)⁻¹} ⊆
      chartRegion n := fun y hy => ⟨fun i => (hy.1 i).le, hy.2.le⟩
  have hint : barycentricChart n x ∈ interior (chartRegion n) :=
    interior_maximal hsub (isOpen_setOf_lt_sum_lt n) hU
  exact (gauge_lt_one_iff_mem_interior (convex_chartRegion n) (chartRegion_mem_nhds n)).mpr hint

/-- The radial map sends a point of the simplex to the unit sphere exactly when one of the
coordinates of the point vanishes. -/
theorem norm_toClosedBall_eq_one_iff (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    ‖(toClosedBall n x : Fin n → ℝ)‖ = 1 ↔ ∃ i, x.1 i = 0 := by
  rw [norm_toClosedBall]
  constructor
  · intro h
    by_contra hne
    have hpos : ∀ i, 0 < x.1 i := fun i =>
      lt_of_le_of_ne (x.2.1 i) fun h0 => hne ⟨i, h0.symm⟩
    exact (gauge_barycentricChart_lt_one n x hpos).ne h
  · rintro ⟨i, hi⟩
    exact gauge_barycentricChart_of_apply_eq_zero n x i hi

/-- The radial map sends a point of the simplex into the open unit ball exactly when all the
coordinates of the point are positive. -/
theorem norm_toClosedBall_lt_one_iff (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    ‖(toClosedBall n x : Fin n → ℝ)‖ < 1 ↔ ∀ i, 0 < x.1 i := by
  have hle : ‖(toClosedBall n x : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (toClosedBall n x).2
  constructor
  · intro h i
    refine lt_of_le_of_ne (x.2.1 i) fun h0 => ?_
    exact h.ne ((norm_toClosedBall_eq_one_iff n x).mpr ⟨i, h0.symm⟩)
  · intro h
    refine lt_of_le_of_ne hle fun h1 => ?_
    obtain ⟨i, hi⟩ := (norm_toClosedBall_eq_one_iff n x).mp h1
    exact (h i).ne' hi

/-- The radial map from the simplex to the closed unit ball is a closed embedding. -/
theorem isClosedEmbedding_toClosedBall (n : ℕ) : Topology.IsClosedEmbedding (toClosedBall n) := by
  have hcpt : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  exact (toClosedBall n).continuous.isClosedEmbedding (toClosedBall_injective n)

/-- The radial map from the simplex to the closed unit ball is a topological embedding. -/
theorem isEmbedding_toClosedBall (n : ℕ) : Topology.IsEmbedding (toClosedBall n) :=
  (isClosedEmbedding_toClosedBall n).isEmbedding

/-- The radial map from the standard `n`-simplex to the closed unit ball of `ℝ^n`, as a
homeomorphism. -/
noncomputable def toClosedBallHomeomorph (n : ℕ) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  (Equiv.ofBijective (toClosedBall n) (toClosedBall_bijective n)).toHomeomorphOfIsInducing
    (isEmbedding_toClosedBall n).isInducing

/-- The homeomorphism `toClosedBallHomeomorph n` is the radial map. -/
theorem toClosedBallHomeomorph_apply (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    toClosedBallHomeomorph n x = toClosedBall n x :=
  rfl

/-- The radial map carries the boundary of the simplex, the set of points with a vanishing
coordinate, onto the unit sphere. -/
theorem image_toClosedBall_boundary (n : ℕ) :
    toClosedBall n '' {x : stdSimplex ℝ (Fin (n + 1)) | ∃ i, x.1 i = 0} =
      {z : closedBall (0 : Fin n → ℝ) 1 | ‖(z : Fin n → ℝ)‖ = 1} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (norm_toClosedBall_eq_one_iff n x).mpr hx
  · intro hz
    obtain ⟨x, rfl⟩ := toClosedBall_surjective n z
    exact ⟨x, (norm_toClosedBall_eq_one_iff n x).mp hz, rfl⟩

end stdSimplex
