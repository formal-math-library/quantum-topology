/-
The covering condition of a certificate of a lattice, tested at the corners of a grid.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Certificate
import Mathlib.Analysis.Convex.Combination

/-!
# Covering tested on cubes

In hyperboloid coordinates the distance to a point and the level of a null vector are convex, so
a cube is inside a ball or a horoball as soon as its eight corners are, and it misses a ball when
one corner is far enough outside.  These tests are sound, and on a fine grid they succeed
whenever the covering holds with strict inequalities.

## Main results

* `LowDimensionalTopology.LatticeData.cover_of_cubes`: soundness.
* `LowDimensionalTopology.LatticeData.exists_cubes_of_cover`: completeness.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

/-- A corner of the cube of side `h` at the integral point `k`. -/
def cubeCorner (h : ℝ) (k : Fin 3 → ℤ) (e : Fin 3 → Fin 2) : (EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 fun i => h * (k i + (e i : ℕ))

section Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem one_add_inner_le_time_mul (v w : E) : 1 + ⟪v, w⟫ ≤ time v * time w := by
  refine le_trans (add_le_add le_rfl (real_inner_le_norm v w)) ?_
  rw [time, time, ← sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖v‖ - ‖w‖)])

theorem time_le_time_add_norm (v w : E) : time v ≤ time w + ‖v - w‖ := by
  refine (sq_le_sq₀ (time_pos v).le (add_nonneg (time_pos w).le (norm_nonneg _))).1 ?_
  have h : v = w + (v - w) := (add_sub_cancel w v).symm
  rw [add_sq, time_sq, time_sq]
  conv_lhs => rw [h, norm_add_sq_real]
  have hw : ‖w‖ ≤ time w := (le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
  nlinarith [real_inner_le_norm w (v - w), mul_le_mul_of_nonneg_right hw (norm_nonneg (v - w))]

/-- The product with a vector of nonnegative time is convex in the coordinates. -/
theorem convexOn_lorentzProd_lift {z : ℝ × E} (hz : 0 ≤ z.1) :
    ConvexOn ℝ univ fun v : E => lorentzProd (lift v) z := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  simp only [lorentzProd_apply, lift, smul_eq_mul, inner_add_left, real_inner_smul_left]
  have hab' : time (a • v + b • w) ≤ a * time v + b * time w := by
    refine (sq_le_sq₀ (time_pos _).le
      (add_nonneg (mul_nonneg ha (time_pos v).le) (mul_nonneg hb (time_pos w).le))).1 ?_
    rw [time_sq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, add_sq, mul_pow,
      mul_pow, mul_pow, mul_pow, time_sq, time_sq]
    have h1 : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by linear_combination (a + b + 1) * hab
    nlinarith [mul_le_mul_of_nonneg_left (one_add_inner_le_time_mul v w) (mul_nonneg ha hb)]
  nlinarith [mul_le_mul_of_nonneg_right hab' hz]

/-- The product with a point varies at most by twice its time per unit of length. -/
theorem lorentzProd_lift_le_add (v w c : E) :
    lorentzProd (lift v) (lift c) ≤ lorentzProd (lift w) (lift c) + 2 * time c * ‖v - w‖ := by
  simp only [lorentzProd_apply, lift]
  have hc : ‖c‖ ≤ time c := (le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
  have h1 := mul_le_mul_of_nonneg_right (time_le_time_add_norm v w) (time_pos c).le
  have h2 := real_inner_le_norm (w - v) c
  rw [inner_sub_left, norm_sub_rev] at h2
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (v - w))]

end Lorentz

/-- A convex function that is small at the corners is small on the cube. -/
theorem le_of_forall_cubeCorner {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ConvexOn ℝ univ φ)
    {h c : ℝ} (hh : 0 ≤ h)
    {k : Fin 3 → ℤ} {v : EuclideanSpace ℝ (Fin 3)} (hv : ∀ i, h * k i ≤ v i ∧ v i ≤ h * (k i + 1))
    (hc : ∀ e, φ (cubeCorner h k e) ≤ c) : φ v ≤ c := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let t : Fin 3 → Set ℝ := fun i => {h * k i, h * (k i + 1)}
  have hmem : (fun i => v i) ∈ convexHull ℝ ((univ : Set (Fin 3)).pi t) := by
    rw [convexHull_pi]
    intro i _
    simp only [t, convexHull_pair]
    rw [segment_eq_Icc (mul_le_mul_of_nonneg_left (by linarith) hh)]
    exact hv i
  have hsub : L '' (univ : Set (Fin 3)).pi t ⊆ {u | u ∈ univ ∧ φ u ≤ c} := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    have hu' : ∀ i, ∃ e : Fin 2, u i = h * (k i + (e : ℕ)) := fun i => by
      rcases hu i (mem_univ i) with hi | hi
      · exact ⟨0, by simpa using hi⟩
      · exact ⟨1, by simpa using hi⟩
    choose e he using hu'
    rw [show L u = cubeCorner h k e from congrArg (WithLp.toLp 2) (funext he)]
    exact hc e
  have := convexHull_min hsub (hφ.convex_le c)
  rw [← LinearMap.image_convexHull] at this
  exact (this ⟨_, hmem, rfl⟩).2

/-- A point of a cube is near its first corner. -/
theorem norm_cubeCorner_sub_le {h : ℝ} {k : Fin 3 → ℤ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, h * k i ≤ v i ∧ v i ≤ h * (k i + 1)) : ‖cubeCorner h k 0 - v‖ ≤ 2 * h := by
  have hh : 0 ≤ h := by linarith [hv 0]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (h ^ 2) fun i _ => ?_) ?_
  · have h1 : (cubeCorner h k 0 - v) i = h * k i - v i := by simp [cubeCorner]
    rw [h1]
    nlinarith [hv i]
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg h]

namespace LatticeData

variable {G J : Type*} [Group G] {D : LatticeData G J}
    {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

omit [Group G] in
/-- A point of the covered ball has coordinates of bounded norm. -/
theorem norm_coord_le {x : HalfSpaceModel 2} (hx : cosh (dist x D.center) ≤ D.coverCosh) :
    ‖coord x‖ ≤ 2 * D.coverCosh * time (coord D.center) := by
  have hb : ∀ y : HalfSpaceModel 2, time (coord y) = cosh (dist (mk' 0 1 one_pos) y) :=
    fun y => (cosh_dist_base y).symm
  refine ((le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith) :
    ‖coord x‖ ≤ time (coord x)).trans ?_
  show time (coord x) ≤ _
  rw [hb, hb]
  have h1 : cosh (dist (mk' 0 1 one_pos) x) ≤
      cosh (dist (mk' 0 1 one_pos) D.center + dist x D.center) := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact dist_triangle_right _ _ _
  refine h1.trans ?_
  rw [cosh_add]
  have hs : ∀ t : ℝ, sinh t ≤ cosh t := fun t => (sinh_lt_cosh (x := t)).le
  have hs0 := sinh_nonneg_iff.2 (dist_nonneg (x := (mk' 0 1 one_pos : HalfSpaceModel 2)) (y :=
      D.center))
  have hs1 := sinh_nonneg_iff.2 (dist_nonneg (x := x) (y := D.center))
  nlinarith [mul_le_mul (hs (dist (mk' 0 1 one_pos : HalfSpaceModel 2) D.center))
      (hs (dist x D.center)) hs1
    (cosh_pos _).le, mul_le_mul_of_nonneg_left hx
    (cosh_pos (dist (mk' 0 1 one_pos : HalfSpaceModel 2) D.center)).le]

/-- **The cube test is sound**: if in a grid that is large enough each cube has a first corner
far outside the covered ball, or all corners deep in one covering ball or one covering horoball,
then the covered ball is covered with room. -/
theorem cover_of_cubes (hq : 0 < D.room) (hqQ : D.room ≤ D.bigRadius)
    (hnull : ∀ j, IsFutureNull (D.null j)) {h : ℝ} (hh : 0 < h) {N : ℕ}
    (hN : 2 * D.coverCosh * time (coord D.center) < h * N)
    (hcubes : ∀ k : Fin 3 → ℤ, (∀ i, -(N : ℤ) ≤ k i ∧ k i < N) →
      D.coverCosh + 4 * h * time (coord D.center) <
          lorentzProd (lift (cubeCorner h k 0)) (hyperboloid D.center) ∨
        (∃ w ∈ D.coverList, ∀ e, lorentzProd (lift (cubeCorner h k e))
          (hyperboloid (ρ w D.center)) ≤ (D.bigRadius / D.room + D.room / D.bigRadius) / 2) ∨
        ∃ j, ∃ f ∈ D.coverCusps j, ∀ e,
          D.room * lorentzProd (lift (cubeCorner h k e)) (D.nullAt ρ j f) ≤ 1)
    (x : HalfSpaceModel 2) (hx : cosh (dist x D.center) ≤ D.coverCosh) :
    (∃ w ∈ D.coverList, dist x (ρ w D.center) + log D.room ≤ log D.bigRadius) ∨
      ∃ j, ∃ f ∈ D.coverCusps j, D.room * level x (D.nullAt ρ j f) ≤ 1 := by
  set v := coord x
  let k : Fin 3 → ℤ := fun i => ⌊v i / h⌋
  have hv : ∀ i, h * k i ≤ v i ∧ v i ≤ h * (k i + 1) := fun i => by
    have h1 := Int.floor_le (v i / h)
    have h2 := (Int.lt_floor_add_one (v i / h)).le
    rw [le_div_iff₀' hh] at h1
    rw [div_le_iff₀' hh] at h2
    exact ⟨h1, h2⟩
  have hk : ∀ i, -(N : ℤ) ≤ k i ∧ k i < N := fun i => by
    have hvi : |v i| < h * N :=
      ((PiLp.norm_apply_le (p := 2) v i).trans (norm_coord_le hx)).trans_lt hN
    rw [abs_lt] at hvi
    refine ⟨Int.le_floor.2 ((le_div_iff₀' hh).2 ?_), Int.floor_lt.2 ((div_lt_iff₀' hh).2 ?_)⟩
    · push_cast
      linarith [hvi.1]
    · push_cast
      exact hvi.2
  rcases hcubes k hk with hout | ⟨w, hw, hwe⟩ | ⟨j, f, hf, hfe⟩
  · exfalso
    have h1 := lorentzProd_lift_le_add (cubeCorner h k 0) v (coord D.center)
    have h2 : lorentzProd (lift v) (lift (coord D.center)) = cosh (dist x D.center) :=
      lorentzProd_hyperboloid x D.center
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left (norm_cubeCorner_sub_le hv)
      (mul_nonneg zero_le_two (time_pos (coord D.center)).le)
    change _ < lorentzProd _ (lift (coord D.center)) at hout
    linarith
  · refine .inl ⟨w, hw, ?_⟩
    have hd : cosh (dist x (ρ w D.center)) ≤ (D.bigRadius / D.room + D.room / D.bigRadius) / 2 :=
      (lorentzProd_hyperboloid x (ρ w D.center)).symm.le.trans (le_of_forall_cubeCorner
        (convexOn_lorentzProd_lift (z := hyperboloid (ρ w D.center)) (time_pos _).le) hh.le hv hwe)
    rw [← inv_div D.bigRadius D.room, ← cosh_log (div_pos (hq.trans_le hqQ) hq), cosh_le_cosh,
      abs_of_nonneg dist_nonneg,
      abs_of_nonneg (log_nonneg ((one_le_div hq).2 hqQ)),
          log_div (hq.trans_le hqQ).ne' hq.ne'] at hd
    linarith
  · refine .inr ⟨j, f, hf, ?_⟩
    rw [← le_div_iff₀' hq]
    exact le_of_forall_cubeCorner (φ := fun u => lorentzProd (lift u) (D.nullAt ρ j f))
      (convexOn_lorentzProd_lift ((hnull j).map (ρ f)).2.le) hh.le hv fun e =>
        (le_div_iff₀' hq).2 (hfe e)

/-- **The cube test is complete**: if the covered ball is covered strictly then on the grids of
a small side `1 / n` the test holds with strict inequalities. -/
theorem exists_cubes_of_cover
    (hcover : ∀ x, cosh (dist x D.center) ≤ D.coverCosh →
      (∃ w ∈ D.coverList, cosh (dist x (ρ w D.center)) <
        (D.bigRadius / D.room + D.room / D.bigRadius) / 2) ∨
      ∃ j, ∃ f ∈ D.coverCusps j, D.room * level x (D.nullAt ρ j f) < 1) :
    ∃ n N : ℕ, 0 < n ∧ 2 * D.coverCosh * time (coord D.center) < (n : ℝ)⁻¹ * N ∧
      ∀ k : Fin 3 → ℤ, (∀ i, -(N : ℤ) ≤ k i ∧ k i < N) →
        D.coverCosh + 4 * (n : ℝ)⁻¹ * time (coord D.center) <
            lorentzProd (lift (cubeCorner (n : ℝ)⁻¹ k 0)) (hyperboloid D.center) ∨
          (∃ w ∈ D.coverList, ∀ e, lorentzProd (lift (cubeCorner (n : ℝ)⁻¹ k e))
            (hyperboloid (ρ w D.center)) < (D.bigRadius / D.room + D.room / D.bigRadius) / 2) ∨
          ∃ j, ∃ f ∈ D.coverCusps j, ∀ e,
            D.room * lorentzProd (lift (cubeCorner (n : ℝ)⁻¹ k e)) (D.nullAt ρ j f) < 1 := by
  set B := (D.bigRadius / D.room + D.room / D.bigRadius) / 2
  have hcont : ∀ z : (ℝ × EuclideanSpace ℝ (Fin 3)), Continuous fun v : (EuclideanSpace ℝ (Fin 3))
      => lorentzProd (lift v) z := fun z => by
    simp only [lorentzProd_apply, lift]
    exact (continuous_time.mul continuous_const).sub (continuous_id.inner continuous_const)
  let U : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
    {s | (∃ w ∈ D.coverList, s = {v | lorentzProd (lift v) (hyperboloid (ρ w D.center)) < B}) ∨
      ∃ j, ∃ f ∈ D.coverCusps j, s = {v | D.room * lorentzProd (lift v) (D.nullAt ρ j f) < 1}}
  have hUo : ∀ s ∈ U, IsOpen s := by
    rintro s (⟨w, -, rfl⟩ | ⟨j, f, -, rfl⟩)
    · exact isOpen_lt (hcont _) continuous_const
    · exact isOpen_lt (continuous_const.mul (hcont _)) continuous_const
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * D.coverCosh * time (coord D.center))
  set K := closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * (M + 2))
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => lorentzProd (lift v) (hyperboloid D.center)
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ v ∈ K \ ⋃₀ U, D.coverCosh + η ≤ φ v := by
    have hKc : IsCompact (K \ ⋃₀ U) :=
      (isCompact_closedBall _ _).diff (isOpen_sUnion hUo)
    rcases (K \ ⋃₀ U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨u, hu, hmin⟩ := hKc.exists_isMinOn hne (hcont _).continuousOn
    refine ⟨φ u - D.coverCosh, sub_pos.2 ?_, fun v hv => by linarith [isMinOn_iff.1 hmin v hv]⟩
    obtain ⟨x, rfl⟩ := coord_surjective u
    have hval : ∀ y, lorentzProd (lift (coord x)) (hyperboloid y) = cosh (dist x y) := fun y =>
      lorentzProd_hyperboloid x y
    by_contra hle
    rw [not_lt] at hle
    rcases hcover x ((hval _).symm.le.trans hle) with ⟨w, hw, hlt⟩ | ⟨j, f, hf, hlt⟩
    · exact hu.2 ⟨_, .inl ⟨w, hw, rfl⟩, (hval _).trans_lt hlt⟩
    · exact hu.2 ⟨_, .inr ⟨j, f, hf, rfl⟩, hlt⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric_sUnion (isCompact_closedBall _ _)
    (c := insert {v | D.coverCosh + η / 2 < φ v} U) (s := K)
    (fun s hs => hs.elim (fun e => e ▸ isOpen_lt continuous_const (hcont _)) (hUo s))
    fun v hv => by
      by_cases hvU : v ∈ ⋃₀ U
      · exact sUnion_mono (subset_insert _ _) hvU
      · refine ⟨_, mem_insert _ _, ?_⟩
        show D.coverCosh + η / 2 < φ v
        linarith [hηK v ⟨hv, hvU⟩]
  set t₀ := time (coord D.center)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / δ) (8 * t₀ / η))
  have hn0 : (0 : ℝ) < n := (lt_of_lt_of_le (by positivity) (le_max_left _ _)).trans hn
  have hh1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.cast_pos.1 hn0))
  have hh : 2 * (n : ℝ)⁻¹ < δ ∧ 4 * (n : ℝ)⁻¹ * t₀ < η / 2 := by
    have h1 := (le_max_left _ _).trans_lt hn
    have h2 := (le_max_right _ _).trans_lt hn
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hη] at h2
    constructor
    · rw [← div_eq_mul_inv, div_lt_iff₀ hn0]; linarith
    · rw [mul_assoc, mul_comm _ t₀, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hn0]; linarith
  refine ⟨n, n * M, Nat.cast_pos.1 hn0, ?_, fun k hk => ?_⟩
  · push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
    exact hM
  have hcorner : cubeCorner (n : ℝ)⁻¹ k 0 ∈ K := by
    rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (Finset.sum_le_card_nsmul _ _ ((M : ℝ) ^ 2) fun i _ => ?_) ?_
    · simp only [cubeCorner, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, add_zero]
      obtain ⟨h1, h2⟩ := hk i
      have h1' : -((n : ℝ) * M) ≤ (k i : ℝ) := by exact_mod_cast h1
      have h2' : (k i : ℝ) ≤ (n : ℝ) * M := by exact_mod_cast h2.le
      refine sq_le_sq' ?_ ?_
      · rw [le_inv_mul_iff₀ hn0]; linarith
      · rw [inv_mul_le_iff₀ hn0]; exact h2'
    · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hball : ∀ e, cubeCorner (n : ℝ)⁻¹ k e ∈ ball (cubeCorner (n : ℝ)⁻¹ k 0) δ := fun e => by
    rw [mem_ball, dist_comm, dist_eq_norm]
    refine (norm_cubeCorner_sub_le fun i => ?_).trans_lt hh.1
    have he : ((e i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (e i).isLt
    simp only [cubeCorner]
    constructor <;> nlinarith [inv_nonneg.2 hn0.le, Nat.cast_nonneg (α := ℝ) (e i : ℕ)]
  obtain ⟨s, hs, hsub⟩ := hleb _ hcorner
  rcases hs with rfl | ⟨w, hw, rfl⟩ | ⟨j, f, hf, rfl⟩
  · have : D.coverCosh + η / 2 < φ (cubeCorner (n : ℝ)⁻¹ k 0) := hsub (mem_ball_self hδ)
    exact .inl (by show _ < φ _; linarith [hh.2])
  · exact .inr (.inl ⟨w, hw, fun e => hsub (hball e)⟩)
  · exact .inr (.inr ⟨j, f, hf, fun e => hsub (hball e)⟩)

end LatticeData

end LowDimensionalTopology

end
