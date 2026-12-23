/-
A bounded set that all rays from a point pass is not far from the point.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AsymptoticCone.Rays
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Trapping by a small set at positive asymptotic volume ratio

If all rays from `x` in a non-negatively curved space pass a set of diameter `δ` at distance more
than `m δ` from `x`, they span comparison angles of at most `2 / m`, so a large ball about `x` is
covered by `m + 1` balls along one of them with radii `4 / m` times as large.  For `m` large this
contradicts a positive asymptotic volume ratio.

* `LocalModels.exists_trap_index`: such a number `m` exists in each dimension at least two.
* `LocalModels.IsNonnegCurved.exists_dist_le_of_rays_meet`: the set comes within `m δ` of the
  point.
-/

open Metric Set Filter MeasureTheory
open scoped ENNReal Topology

namespace LocalModels

/-- In dimension at least two `m + 1` balls of radius `4 / m` are small against any share `θ` of
the unit ball, if `m` is large. -/
theorem exists_trap_index {θ ω : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d) :
    ∃ m : ℕ, 0 < m ∧ ω * 4 ^ d * (m + 1) < θ * (m : ℝ) ^ d := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * (max ω 0 * 4 ^ d) / θ))
  have h1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have h2 := (div_lt_iff₀ hθ).1 ((le_max_right _ _).trans_lt hm)
  have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ d := pow_le_pow_right₀ h1.le hd
  refine ⟨m, by exact_mod_cast zero_lt_one.trans h1, ?_⟩
  calc ω * 4 ^ d * (m + 1) ≤ max ω 0 * 4 ^ d * (m + 1) := by
        gcongr
        exact le_max_left _ _
    _ ≤ max ω 0 * 4 ^ d * (2 * m) := by gcongr; linarith
    _ < θ * (m : ℝ) ^ 2 := by nlinarith
    _ ≤ θ * (m : ℝ) ^ d := mul_le_mul_of_nonneg_left hm2 hθ.le

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]

/-- **Trap.** Let a measure give balls at most `ω r ^ d` and large balls about `x` at least
`θ r ^ d`, with `ω 4 ^ d (m + 1) < θ m ^ d`.  If every ray from `x` passes a set of diameter at
most `δ`, a point of the set is within `m δ` of `x`. -/
theorem IsNonnegCurved.exists_dist_le_of_rays_meet (hX : IsNonnegCurved X) {μ : Measure X}
    {θ ω δ : ℝ} {d m : ℕ} (hm0 : 0 < m) (hm : ω * 4 ^ d * (m + 1) < θ * (m : ℝ) ^ d)
    (hθ : 0 < θ) (hd : d ≠ 0)
    (hup : ∀ (y : X) (r : ℝ), 0 < r → μ (closedBall y r) ≤ ENNReal.ofReal (ω * r ^ d)) (x : X)
    (hlow : ∀ᶠ r in atTop, ENNReal.ofReal (θ * r ^ d) ≤ μ (closedBall x r)) {S : Set X}
    (hδ : 0 < δ) (hS : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ δ)
    (hmeet : ∀ σ, IsRayFrom x σ → ∃ s, 0 ≤ s ∧ σ s ∈ S) :
    ∃ a ∈ S, dist x a ≤ m * δ := by
  by_contra! hfar
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm0
  have hunb : ∀ D : ℝ, ∃ y, D < dist x y := by
    intro D
    by_contra! hD
    have hD1 : 0 < D + 1 := by linarith [(dist_self x).symm.trans_le (hD x)]
    obtain ⟨r, hr, hrD, hrω⟩ := (hlow.and ((eventually_ge_atTop (D + 1)).and
      (((tendsto_pow_atTop hd).const_mul_atTop hθ).eventually_gt_atTop
        (max (ω * (D + 1) ^ d) 0)))).exists
    have hsub : closedBall x r ⊆ closedBall x (D + 1) := fun y _ => by
      rw [mem_closedBall, dist_comm]
      linarith [hD y]
    exact absurd ((hr.trans (measure_mono hsub)).trans (hup x _ hD1))
      (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff ((le_max_right _ _).trans_lt hrω)).2
        ((le_max_left _ _).trans_lt hrω)))
  obtain ⟨σ, hσ⟩ := hX.exists_isRayFrom x hunb
  obtain ⟨s, hs0, hs⟩ := hmeet σ hσ
  have hsm : m * δ < s := (hfar _ hs).trans_eq (hσ.dist_origin hs0)
  have hspos : 0 < s := lt_of_le_of_lt (by positivity) hsm
  -- all rays stay near `σ`
  have hnear : ∀ τ, IsRayFrom x τ → ∀ u, 0 ≤ u → dist (τ u) (σ u) ≤ 2 * u / m + 2 * s := by
    intro τ hτ u hu
    rcases le_total s u with h | h
    · obtain ⟨t, ht0, ht⟩ := hmeet τ hτ
      have hts : |t - s| ≤ δ := by
        rw [← hτ.dist_origin ht0, ← hσ.dist_origin hs0]
        exact ((le_of_eq (by rw [dist_comm x, dist_comm x])).trans (abs_dist_sub_le _ _ _)).trans
          (hS _ ht _ hs)
      have hat : dist (τ s) (σ s) ≤ 2 * δ := by
        have := hτ.2 s hs0 t ht0
        rw [abs_sub_comm] at this
        linarith [dist_triangle (τ s) (τ t) (σ s), hS _ ht _ hs]
      have h1 := hX.mul_dist_rays_le hτ hσ hs0 h
      have h2 : s * dist (τ u) (σ u) ≤ s * (2 * u / m) := by
        refine h1.trans ((mul_le_mul_of_nonneg_left hat hu).trans ?_)
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hsm.le hu]
      linarith [le_of_mul_le_mul_left h2 hspos]
    · have h3 := dist_triangle_left (τ u) (σ u) x
      rw [hτ.dist_origin hu, hσ.dist_origin hu] at h3
      linarith [show 0 ≤ 2 * u / m by positivity]
  obtain ⟨Λ, hΛ, hray⟩ := hX.exists_forall_ray_near_scale x hunb
    (show 0 < 1 / (2 * m : ℝ) by positivity) 1
  obtain ⟨r, hr, hrΛ, hrs⟩ := (hlow.and ((eventually_ge_atTop Λ).and
    (eventually_ge_atTop (4 * m * s)))).exists
  have hr0 : 0 < r := hΛ.trans_le hrΛ
  have hcov : closedBall x r ⊆
      ⋃ k ∈ Finset.range (m + 1), closedBall (σ (k * (r / m))) (4 * r / m) := by
    intro z hz
    rw [mem_closedBall, dist_comm] at hz
    obtain ⟨τ, hτ, hzτ⟩ := hray r hrΛ z (by rwa [one_mul])
    set u := dist x z
    have hu : 0 ≤ u := dist_nonneg
    have hq : 0 < r / (m : ℝ) := by positivity
    set k := ⌊u / (r / m)⌋₊
    have hk1 : (k : ℝ) * (r / m) ≤ u := (le_div_iff₀ hq).1 (Nat.floor_le (by positivity))
    have hk2 : u < (k + 1) * (r / m) := (div_lt_iff₀ hq).1 (Nat.lt_floor_add_one _)
    have hk : k < m + 1 := by
      refine Nat.lt_succ_of_le (Nat.floor_le_of_le ((div_le_iff₀ hq).2 ?_))
      rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
      exact hz
    refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
    rw [mem_closedBall]
    have h1 := hσ.2 u hu _ (show (0 : ℝ) ≤ k * (r / m) by positivity)
    rw [abs_of_nonneg (by linarith)] at h1
    have h2 := hnear τ hτ u hu
    have h3 : 2 * u / m ≤ 2 * (r / m) := by rw [mul_div_assoc]; gcongr
    have h4 : s ≤ r / m / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have h5 : 1 / (2 * m) * r = r / m / 2 := by field_simp
    linarith [dist_triangle4 z (τ u) (σ u) (σ (k * (r / m))), mul_div_assoc (4 : ℝ) r (m : ℝ)]
  have hlt : (m + 1) * (ω * (4 * r / m) ^ d) < θ * r ^ d := by
    rw [div_pow, mul_pow]
    calc ((m : ℝ) + 1) * (ω * (4 ^ d * r ^ d / (m : ℝ) ^ d))
        = ω * 4 ^ d * (m + 1) * r ^ d / (m : ℝ) ^ d := by ring
      _ < θ * r ^ d := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [mul_lt_mul_of_pos_right hm (pow_pos hr0 d)]
  refine absurd (hr.trans ((measure_mono hcov).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ =>
      hup _ _ (show (0 : ℝ) < 4 * r / m by positivity))))) (not_le.2 ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt

end LocalModels
