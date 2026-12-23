/-
Points with a bound backwards in time at small volume drop are almost hyperbolic.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.HistoryControl
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.UniformCoordinates
import Canon.Lemmas.Riemannian.Surgery.Existence.DerivativesBack

/-!
# Almost hyperbolic points from a bound backwards in time

At a time `t` let the points at distance less than `ρ √t` from `y` exist for the time `τ ρ² t`
with the scalar curvature bounded by a multiple of `1/t` along them, and let the balls about `y`
up to that radius not be collapsed. Shi's estimates and normal coordinates of the metric `g / t`
then give coordinates of bounded geometry backwards in time, so a small drop of the normalised
volume makes the normalised metric almost hyperbolic at `y`.

* `Riemannian.Surgery.History.exists_hyperbolic_of_scalLEBack`: the point is almost hyperbolic.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **Almost hyperbolic points from a bound backwards.** For `ρ`, `τ`, `B`, `κ` and a level `k`
there is `ε > 0` such that, if `d ≤ ε t` and the normalised volume drops by at most `ε` from `t/2`
to the present `t`, a point `y` whose ball of radius `ρ √t` exists back for the time `τ ρ² t`
with `R ≤ B / (ρ² t)`, and whose balls of radius `s ≤ ρ √t` have volume at least `κ s³`, has
sectional curvature within `1/(k+1)` of `-1` and small derivatives in `g / (4 (t + d))`. -/
theorem History.exists_hyperbolic_of_scalLEBack {ρ τ κ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hκ : 0 < κ) (B : ℝ) (k : ℕ) :
    ∃ ε > 0, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}
      [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier] {d : ℝ},
      H.IsBubblingOff P → H.CapsNonneg → 0 < d → H.first.HasScalBound d 0 →
      d ≤ ε * S.finish →
      H.volumeAt (S.finish / 2) * (S.finish / 2 + d) ^ (-(3 : ℝ) / 2) -
        S.volume S.finish * (S.finish + d) ^ (-(3 : ℝ) / 2) ≤ ε →
      ∀ y : S.space.carrier,
        (∀ z ∈ Riemannian.ball (S.metric S.finish) y (ρ * √S.finish),
          H.ScalLEBack (S.finish - τ * (ρ * √S.finish) ^ 2)
            (fun _ => B / (ρ * √S.finish) ^ 2) z) →
        (∀ s, 0 < s → s ≤ ρ * √S.finish → κ * s ^ 3 ≤
          (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) y s)) →
        Geometrisation.CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
            {y} (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
          ∀ j, 1 ≤ j → j ≤ k →
            Global.derivSq (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j y ≤
              1 / (k + 1) := by
  set τ₁ := min τ (1 / (2 * ρ ^ 2)) with hτ₁def
  have hτ₁ : 0 < τ₁ := lt_min hτ (by positivity)
  have hτρ : τ₁ * ρ ^ 2 ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ρ)).trans_eq ?_
    field_simp
  set B₁ := max B (2 * ρ ^ 2)
  have hB₁ : 0 < B₁ := lt_max_of_lt_right (by positivity)
  obtain ⟨C, hC⟩ := History.exists_derivSq_family_le.{u} hτ₁ hB₁
  set D : ℕ → ℝ := fun m => C m * (ρ ^ (4 + 2 * m))⁻¹ with hDdef
  obtain ⟨c₀, hc₀, hnormal⟩ := exists_normalCoordinates.{u}
  set r₁ := min (ρ / 4) (min 1 (c₀ / (|D 0| + 1)))
  have hr₁ : 0 < r₁ := lt_min (by linarith) (lt_min one_pos (by positivity))
  have hr₁ρ : r₁ ≤ ρ / 4 := min_le_left _ _
  have hD0 : D 0 * r₁ ^ 4 ≤ c₀ := by
    have h1 : r₁ ^ 4 ≤ r₁ :=
      pow_le_of_le_one hr₁.le ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have h2 : r₁ * (|D 0| + 1) ≤ c₀ :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [mul_le_mul (le_abs_self (D 0)) h1 (by positivity) (abs_nonneg (D 0)), hr₁]
  set v := κ * (r₁ / 8) ^ 3 with hvdef
  obtain ⟨ι, hι, -, N₀, hcoord⟩ := hnormal D hr₁ (show 0 < v by positivity) hD0
  choose E hE0 hE using fun l => Coord.exists_compSq_covIter_ricComp_le 3 l
  set a := 1 - τ₁ * ρ ^ 2 / 2 with hadef
  have ha : 1 / 2 ≤ a := by linarith
  have ha1 : a < 1 := by linarith [show 0 < τ₁ * ρ ^ 2 by positivity]
  obtain ⟨ε, hε, N, hhyp⟩ := History.exists_hyperbolic_at.{u} (a := a) (by linarith) ha1 hι
    (κ := 1 / 2) (by norm_num) (fun l => max (N₀ l) (E l * D l)) k
  refine ⟨ε, hε, fun {P S H} _ _ {d} hbo hcaps hd h0 hdt hdrop y hback hvol => ?_⟩
  set g := S.metric S.finish
  set t := S.finish with ht
  have ht0 : 0 < t := pos_of_mul_pos_right (hd.trans_le hdt) hε.le
  set r := ρ * √t with hrdef
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = ρ ^ 2 * t := by rw [hrdef, mul_pow, Real.sq_sqrt ht0.le]
  have hτr : τ₁ * r ^ 2 ≤ t / 2 := by
    rw [hr2, ← mul_assoc]
    nlinarith
  have hat : a * t = t - τ₁ * r ^ 2 / 2 := by
    rw [hadef, hr2]
    ring
  have hback₁ : ∀ z ∈ Riemannian.ball g y r,
      H.ScalLEBack (t - τ₁ * r ^ 2) (fun _ => B₁ / r ^ 2) z := fun z hz =>
    ((hback z hz).mono_time (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)) _)).mono fun _ _ =>
        div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg r)
  have hfam := hC hbo y hr (hτr.trans (by linarith)) ?_ hback₁
  swap
  · calc r ^ 2 ≤ B₁ * (t / 2) := by
          rw [hr2]
          nlinarith [le_max_right B (2 * ρ ^ 2)]
      _ ≤ B₁ * (1 + (t - τ₁ * r ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hB₁.le
  have hlast := History.derivSq_le_of_family (H := H) S.start_lt_finish.le (y := y) (r := r / 4)
    (B := fun m => C m * (r ^ (4 + 2 * m))⁻¹) fun φ W hW hφ hinj' hmaps m z hz =>
      hfam φ W hW hφ hinj' hmaps t
        (right_mem_Icc.2 (sub_le_self _ (by positivity))) z hz m
  -- normal coordinates at the scale `√t`
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hpow : ∀ m, t ^ (2 + m) * (C m * (r ^ (4 + 2 * m))⁻¹) = D m := fun m => by
    simp only [hDdef]
    rw [show 4 + 2 * m = 2 * (2 + m) by ring, pow_mul, pow_mul, hr2, mul_pow]
    field_simp
  have hsub : r₁ * √t ≤ r / 4 := by
    rw [hrdef]
    nlinarith [Real.sqrt_nonneg t]
  obtain ⟨ψ, hφ, hψ0, hψinj, hφi, hmaps₁, -, hell⟩ := hcoord g √t (Real.sqrt_pos.2 ht0) y (by
      rw [ENNReal.ofReal_le_iff_le_toReal
        (have := isFiniteMeasure_volumeMeasure g; measure_ne_top _ _)]
      refine le_trans (le_of_eq ?_) (hvol (r₁ * √t / 8) (by positivity) (by linarith))
      rw [hvdef]
      ring)
    fun m x hx => by
      rw [hsq, ← hpow m]
      exact mul_le_mul_of_nonneg_left
        (hlast m x (Riemannian.ball_subset_ball g y hsub hx)) (by positivity)
  have hmaps : MapsTo ψ (Metric.ball 0 ι) (Riemannian.ball g y (r / 4)) :=
    hmaps₁.mono_right (Riemannian.ball_subset_ball g y hsub)
  simp only [hsq] at hell
  have hun : ∀ z ∈ Metric.ball (0 : Space 3) ι, H.IsUnscathed (a * t) (ψ z) := fun z hz =>
    ((hback₁ _ (Riemannian.ball_subset_ball g y (by linarith) (hmaps hz))).mono_time
      (by rw [hat]; linarith [show 0 < τ₁ * r ^ 2 by positivity])).isUnscathed
  have hflow := hbo.isFlowOn_family Metric.isOpen_ball hφ hφi hun
  have hatt : a * t ≤ t := mul_le_of_le_one_left ht0.le ha1.le
  have hscaled := hflow.scale (J := Icc a 1) ht0 fun u hu =>
    ⟨by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hu.1 ht0.le,
      mul_le_of_le_one_right ht0.le hu.2⟩
  refine hhyp hbo hcaps hd h0 (right_mem_Icc.2 S.start_lt_finish.le) ht0 hdt ?_ y ψ hφ hφi
    (hψinj.mono (Metric.closedBall_subset_ball (half_lt_self hι))) hψ0 hun
    (fun z hz w => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ‖w‖))
      ((hell z hz).1 w).1) (fun l _ z hz => ((hell z hz).2 l).trans (le_max_left _ _))
    fun u hu z hz l _ => ?_
  · refine le_trans ?_ hdrop
    have := History.antitoneOn_normalised_volumeAt hd hbo hcaps h0
      (⟨by linarith, by linarith⟩ : t / 2 ∈ Icc 0 S.finish)
      (⟨by nlinarith, hatt⟩ : a * t ∈ Icc 0 S.finish) (by nlinarith)
    simp only at this
    linarith
  · have hmax : max (a * t) (t * u) = t * u :=
      max_eq_right (by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hu.1 ht0.le)
    have h1 := hE l _ _ _ hscaled ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 ha1.le) (right_mem_Icc.2 ha1.le) ha1.ne) u hu z hz
    simp only [hmax] at h1
    refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (hE0 l)) (le_max_right _ _))
    have hm := hflow.isMetricOn (t * u)
    rw [hmax] at hm
    rw [Coord.derivSq_smul hti hm hz, ← hpow l, inv_pow, inv_inv]
    refine mul_le_mul_of_nonneg_left (hfam ψ _ Metric.isOpen_ball hφ hφi hmaps (t * u) ?_ z hz l)
      (by positivity)
    constructor
    · rw [← hat, mul_comm a]
      exact mul_le_mul_of_nonneg_left hu.1 ht0.le
    · exact mul_le_of_le_one_right ht0.le hu.2

end Riemannian.Surgery
