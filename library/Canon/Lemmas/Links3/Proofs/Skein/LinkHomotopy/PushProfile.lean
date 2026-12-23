/-
A small function in a chart of a marked surface by which points are pushed off the boundary.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.RegularFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The profile of a push off the boundary

In the chart at a point `q` of a marked surface points are to be moved inwards by the values of a
small function, supported near `q` and positive there, except at a marked point. If `q` is marked,
the function is a multiple of the distance from `q` near `q`.

## Main definitions and results

* `Published3.Links.MarkedLink.IsPushProfile`: such a function.
* `Published3.Links.MarkedLink.exists_isPushProfile`: there is one at every point.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- The first unit vector of the plane, which points inwards in the charts. -/
def inwardUnit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

@[simp] theorem norm_inwardUnit : ‖inwardUnit‖ = 1 := by simp [inwardUnit]

@[simp] theorem inwardUnit_zero : inwardUnit 0 = 1 := by simp [inwardUnit]

/-- The distance by which the points near `q` are pushed inwards, in the chart at `q`. -/
structure IsPushProfile (q : S.carrier) (h : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ h y
  abs_sub_le : ∀ y y', |h y - h y'| ≤ ‖y - y'‖ / 2
  mem_target : ∀ y ∈ (extChartAt (𝓡∂ 2) q).target, ∀ τ ∈ Icc (0 : ℝ) 1,
    y + (τ * h y) • inwardUnit ∈ (extChartAt (𝓡∂ 2) q).target
  eq_zero : ∃ K : Set S.carrier, IsClosed K ∧ K ⊆ (extChartAt (𝓡∂ 2) q).source ∧
    ∀ x ∈ (extChartAt (𝓡∂ 2) q).source, x ∉ K → h (extChartAt (𝓡∂ 2) q x) = 0
  marked : ∀ p ∈ S.marked, p ≠ q → p ∈ (extChartAt (𝓡∂ 2) q).source →
    ∀ᶠ y in 𝓝 (extChartAt (𝓡∂ 2) q p), h y = 0
  contDiffAt : ∀ y, (q ∈ S.marked → y ≠ extChartAt (𝓡∂ 2) q q) → ContDiffAt ℝ ∞ h y
  cone : q ∈ S.marked → ∃ k > 0, ∀ᶠ y in 𝓝 (extChartAt (𝓡∂ 2) q q),
    h y = k * ‖y - extChartAt (𝓡∂ 2) q q‖
  pos : ∀ᶠ x in 𝓝 q, x ∉ S.marked → 0 < h (extChartAt (𝓡∂ 2) q x)

/-- Every point of a marked surface has a push profile. -/
theorem exists_isPushProfile (q : S.carrier) : ∃ h, IsPushProfile q h := by
  classical
  set e := extChartAt (𝓡∂ 2) q with he
  set c := e q with hc
  have hrange : range (𝓡∂ 2) = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  obtain ⟨ε, hε, hεt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) q)
  have hqs : q ∈ e.source := mem_extChartAt_source q
  -- a radius which keeps away from the other marked points
  obtain ⟨r, ⟨hrε, hr1, hrM⟩, hr0⟩ : ∃ r : ℝ, (2 * r < ε ∧ r < 1 ∧
      ∀ p ∈ S.marked, p ≠ q → p ∈ e.source → r < dist (e p) c) ∧ 0 < r := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, 2 * r < ε :=
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (gt_mem_nhds hε)
    have h2 : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ S.marked, p ≠ q → p ∈ e.source → r < dist (e p) c := by
      refine (Finset.eventually_all _).2 fun p _ => ?_
      by_cases hp : p ≠ q ∧ p ∈ e.source
      · filter_upwards [gt_mem_nhds (dist_pos.2 fun h => hp.1 (e.injOn hp.2 hqs h))]
          with r hr _ _ using hr
      · exact .of_forall fun r h h' => absurd ⟨h, h'⟩ hp
    have h3 := (h1.and ((gt_mem_nhds zero_lt_one).and h2)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (h3.and self_mem_nhdsWithin).exists
  let f : ContDiffBump c := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hf0 : ∀ y, r ≤ dist y c → f y = 0 := fun y hy => f.zero_of_le_dist hy
  obtain ⟨C, hC⟩ := f.contDiff.lipschitzWith_of_hasCompactSupport (n := ∞) (𝕂 := ℝ)
    f.hasCompactSupport (by simp)
  -- the distance from a marked point, or a constant
  set ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => if q ∈ S.marked then ‖y - c‖ else 1 with hρ
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => by rw [hρ]; dsimp only; split_ifs <;> positivity
  have hρ1 : ∀ y, dist y c < r → ρ y ≤ 1 := fun y hy => by
    rw [hρ]; dsimp only; split_ifs
    · rw [← dist_eq_norm]; exact (hy.trans hr1).le
    · exact le_rfl
  have hρl : ∀ y y', |ρ y - ρ y'| ≤ ‖y - y'‖ := fun y y' => by
    rw [hρ]; dsimp only; split_ifs
    · exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
    · simp
  set a : ℝ := min r (1 / (2 * (C + 1))) with ha
  have hC0 : (0 : ℝ) < C + 1 := by positivity
  have ha0 : 0 < a := lt_min hr0 (by positivity)
  have har : a ≤ r := min_le_left _ _
  have haC : a * (C + 1) ≤ 1 / 2 := by
    calc a * (C + 1) ≤ 1 / (2 * (C + 1)) * (C + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hC0.le
      _ = 1 / 2 := by field_simp
  have hle : ∀ y, a * (f y * ρ y) ≤ r := fun y => by
    rcases lt_or_ge (dist y c) r with h | h
    · have h1 : f y * ρ y ≤ 1 := mul_le_one₀ f.le_one (hρ0 y) (hρ1 y h)
      nlinarith
    · rw [hf0 y h]; simpa using hr0.le
  refine ⟨fun y => a * (f y * ρ y), fun y => mul_nonneg ha0.le (mul_nonneg f.nonneg (hρ0 y)),
    fun y y' => ?_, fun y hy τ hτ => ?_, ?_, fun p hp hpq hps => ?_, fun y hy => ?_, fun hq => ?_,
    ?_⟩
  · have hmin : ∀ y, f y * ρ y = f y * min (ρ y) 1 := fun y => by
      rcases lt_or_ge (dist y c) r with h | h
      · rw [min_eq_left (hρ1 y h)]
      · rw [hf0 y h, zero_mul, zero_mul]
    have h1 : |f y - f y'| ≤ C * ‖y - y'‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hC.dist_le_mul y y'
    have h2 : |min (ρ y) 1 - min (ρ y') 1| ≤ ‖y - y'‖ :=
      (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hρl y y')
    have h3 : |f y * min (ρ y) 1 - f y' * min (ρ y') 1| ≤ (C + 1) * ‖y - y'‖ := by
      rw [show f y * min (ρ y) 1 - f y' * min (ρ y') 1 =
        (f y - f y') * min (ρ y) 1 + f y' * (min (ρ y) 1 - min (ρ y') 1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (le_min (hρ0 y) zero_le_one), abs_of_nonneg f.nonneg]
      have h4 := mul_le_mul h1 (min_le_right (ρ y) 1) (le_min (hρ0 y) zero_le_one) (by positivity)
      have h5 := mul_le_mul (f.le_one (x := y')) h2 (abs_nonneg _) zero_le_one
      linarith
    rw [hmin, hmin, ← mul_sub, abs_mul, abs_of_pos ha0]
    calc a * |f y * min (ρ y) 1 - f y' * min (ρ y') 1| ≤ a * ((C + 1) * ‖y - y'‖) :=
          mul_le_mul_of_nonneg_left h3 ha0.le
      _ = a * (C + 1) * ‖y - y'‖ := by ring
      _ ≤ 1 / 2 * ‖y - y'‖ := mul_le_mul_of_nonneg_right haC (norm_nonneg _)
      _ = ‖y - y'‖ / 2 := by ring
  · by_cases hyr : r ≤ dist y c
    · simpa [hf0 y hyr] using hy
    · have h0 : 0 ≤ a * (f y * ρ y) := mul_nonneg ha0.le (mul_nonneg f.nonneg (hρ0 y))
      have h1 : 0 ≤ τ * (a * (f y * ρ y)) := mul_nonneg hτ.1 h0
      refine hεt ⟨?_, ?_⟩
      · have h2 : ‖(τ * (a * (f y * ρ y))) • inwardUnit‖ ≤ r := by
          rw [norm_smul, norm_inwardUnit, mul_one, Real.norm_eq_abs, abs_of_nonneg h1]
          exact (mul_le_of_le_one_left h0 hτ.2).trans (hle y)
        rw [mem_ball, dist_eq_norm, add_sub_right_comm]
        have h3 : ‖y - c‖ < r := by rw [← dist_eq_norm]; exact not_le.1 hyr
        exact (norm_add_le _ _).trans_lt (by linarith)
      · have h2 := extChartAt_target_subset_range (I := 𝓡∂ 2) q hy
        rw [hrange] at h2 ⊢
        have h3 : 0 ≤ y 0 := h2
        simpa using add_nonneg h3 h1
  · have hKt : closedBall c r ∩ range (𝓡∂ 2) ⊆ e.target := fun y hy =>
      hεt ⟨(mem_closedBall.1 hy.1).trans_lt (by linarith), hy.2⟩
    refine ⟨e.symm '' (closedBall c r ∩ range (𝓡∂ 2)),
      (((isCompact_closedBall c r).inter_right (𝓡∂ 2).isClosed_range).image_of_continuousOn
        ((continuousOn_extChartAt_symm q).mono hKt)).isClosed, ?_, fun x hx hxK => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact e.map_target (hKt hy)
    · rw [hf0 (e x) ?_]
      · simp
      · by_contra h
        exact hxK ⟨e x, ⟨(not_le.1 h).le, extChartAt_target_subset_range (I := 𝓡∂ 2) q
          (e.map_source hx)⟩, e.left_inv hx⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      (hrM p hp hpq hps)] with y hy
    rw [hf0 y (le_of_lt hy)]
    simp
  · refine contDiffAt_const.mul (f.contDiff.contDiffAt.mul ?_)
    rw [hρ]
    split_ifs with hq
    · exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (hy hq))
    · exact contDiffAt_const
  · refine ⟨a, ha0, ?_⟩
    filter_upwards [f.eventuallyEq_one] with y hy
    rw [hy, hρ]
    simp only [if_pos hq, Pi.one_apply, one_mul]
    rfl
  · filter_upwards [(continuousAt_extChartAt (I := 𝓡∂ 2) q).eventually_mem (ball_mem_nhds _ hr0),
      extChartAt_source_mem_nhds (I := 𝓡∂ 2) q] with x hx hxs hxM
    refine mul_pos ha0 (mul_pos (f.pos_of_mem_ball hx) ?_)
    rw [hρ]
    dsimp only
    split_ifs with hq
    · exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hxM (e.injOn hxs hqs h ▸ hq))
    · exact one_pos

end Published3.Links.MarkedLink
