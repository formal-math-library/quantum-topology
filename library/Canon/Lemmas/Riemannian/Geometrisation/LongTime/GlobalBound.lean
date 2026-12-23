/-
Curvature at bounded distance below the scale of canonical neighbourhoods.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BoundedDistanceHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# Curvature at bounded distance below the scale of canonical neighbourhoods

Below the scale `r` every point of large curvature of a history has a canonical neighbourhood, at
all times, so no hypothesis on the past is needed: a neck centre and the points about it exist for
a time of order `1/R` backwards with curvature of order `R`.

* `Riemannian.Surgery.exists_scalLEBack_of_neckCentre`: the control backwards about a neck centre.
* `Riemannian.Surgery.exists_scal_le_of_le_r`: `R ≤ K r₀⁻²` on the ball of radius `A r₀` about a
  point with `R ≤ r₀⁻²`, for `r₀ ≤ r`, `h ≤ θ r₀` and `Φ r₀² ≤ t`.
* `Riemannian.Surgery.exists_scal_le_of_le_r_of_threshold`: the same for `Θ ≤ D/h²` instead.

Route: bounded curvature at bounded distance along a history; canonical neighbourhoods at scale
`r` give its bounds along trajectories near necks.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

set_option maxSynthPendingDepth 4

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- Near a neck centre the scalar curvature is at most twice that of the centre. -/
theorem exists_scal_le_two_mul_of_neckCentre :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε : ℝ} {z w : M}, ε ≤ ε₀ → IsNeckCentre g ε z →
        w ∈ Riemannian.ball g z (3 / √(Global.scal g z)) →
        0 < Global.scal g z ∧ Global.scal g w ≤ 2 * Global.scal g z := by
  obtain ⟨ε₁, hε₁, hsc⟩ := exists_scal_near_neck (η := 1 / 4) (by norm_num)
  refine ⟨min ε₁ (1 / 5), lt_min hε₁ (by norm_num), fun g ε z w hε hz hw => ?_⟩
  obtain ⟨Q, φ, hφ, a, ha, rfl⟩ := hz
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hε5 : ε ≤ 1 / 5 := hε.trans (min_le_right _ _)
  have hQ := hφ.scale_pos
  have hRz := abs_le.1 (hsc g hφ hε1 a (mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) ha))
  have hR0 : 0 < Global.scal g (φ a) := by linarith [hRz.1]
  refine ⟨hR0, ?_⟩
  have hlog : |Real.log ‖a‖| + 4 < ε⁻¹ := by
    rw [ha, Real.log_one, abs_zero, zero_add]
    refine lt_of_lt_of_le (by norm_num : (4 : ℝ) < (1 / 5 : ℝ)⁻¹) (inv_anti₀ hφ.quality_pos hε5)
  have hrad : 3 / √(Global.scal g (φ a)) ≤ 4 / √Q := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hR0) (Real.sqrt_pos.2 hQ)]
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    nlinarith [Real.mul_self_sqrt hR0.le, Real.mul_self_sqrt hQ.le, hRz.1]
  obtain ⟨b, hb, rfl, -⟩ := hφ.exists_abs_log_le_of_mem_ball (hε5.trans (by norm_num))
    (norm_pos_iff.1 (ha ▸ one_pos)) hlog (z := w) (ball_subset_ball hrad hw)
  linarith [(abs_le.1 (hsc g hφ hε1 b hb)).2, hRz.1]

/-- **Backwards about a neck centre.** For surgeries of small quality, in a history with canonical
neighbourhoods at scale `r` before the present, the points within `3/√R` of a neck centre with
`r⁻² ≤ R`, `R` less than a small multiple of `h⁻²`, exist for the time `1/(4 C R)` backwards, with
curvature at most `4 R`. -/
theorem exists_scalLEBack_of_neckCentre :
    ∃ ε₀ > 0, ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 ≤ P.C →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P S.finish →
      ∀ {ε s : ℝ} {z w : S.space.carrier}, ε ≤ ε₀ → IsNeckCentre (S.metric S.finish) ε z →
        (P.r ^ 2)⁻¹ ≤ Global.scal (S.metric S.finish) z →
        Global.scal (S.metric S.finish) z < c * (P.h ^ 2)⁻¹ → 0 ≤ s → s ≤ S.finish →
        P.C * Global.scal (S.metric S.finish) z * (S.finish - s) ≤ 1 / 4 →
        w ∈ Riemannian.ball (S.metric S.finish) z (3 / √(Global.scal (S.metric S.finish) z)) →
        H.ScalLEBack s (fun _ => 4 * Global.scal (S.metric S.finish) z) w := by
  obtain ⟨ε₀, hε₀, hnear⟩ := exists_scal_le_two_mul_of_neckCentre.{u}
  obtain ⟨δ₀, hδ₀, c, hc, hback⟩ := exists_scalLEBack.{u}
  refine ⟨ε₀, hε₀, δ₀, hδ₀, c / 2, by positivity,
    fun {P} hδ hδle hC {S H} hbub hcn {ε s z w} hε hz hzr hzh hs hsf hsmall hw => ?_⟩
  obtain ⟨hR0, hRw⟩ := hnear (S.metric S.finish) hε hz hw
  set R := Global.scal (S.metric S.finish) z
  refine History.ScalLEBack.mono (fun t ht => ?_) (hback hδ hδle hC (Q := 2 * R) (b := S.finish)
    (by positivity) (by linarith) (by linarith) hs (by linarith) hbub hcn hsf le_rfl
    (by simpa using hRw))
  refine (div_one_sub_le_two_mul (by positivity) (le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (by positivity)) ?_)).trans_eq (by ring)
  linarith


/-- **Curvature at bounded distance below the scale `r`.**  For `r₀ ≤ r` with `h` small against
`r₀` and `r₀²` small against the time, `R x ≤ r₀⁻²` gives `R ≤ K r₀⁻²` at distance less than
`A r₀` from `x`; the constants depend on `ε`, `C` and `A` only. -/
theorem exists_scal_le_of_le_r :
    ∃ ε₀ > 0, ∀ ε C A : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∃ K ≥ (1 : ℝ), ∃ Φ > (0 : ℝ), ∃ δ₀ > 0,
      ∃ θ > (0 : ℝ), ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → P.ε ≤ ε → 0 ≤ P.C → P.C ≤ C →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P S.finish →
        HasCanonicalNeighbourhoods (S.metric S.finish) P.ε P.C P.r →
      ∀ {x : S.space.carrier} {r₀ : ℝ}, 0 < r₀ → r₀ ≤ P.r → 0 < P.h → P.h ≤ θ * r₀ →
        Φ * r₀ ^ 2 ≤ S.finish → Global.scal (S.metric S.finish) x ≤ (r₀ ^ 2)⁻¹ →
        ∀ w ∈ Riemannian.ball (S.metric S.finish) x (A * r₀),
          Global.scal (S.metric S.finish) w ≤ K / r₀ ^ 2 := by
  obtain ⟨ε₁, hε₁, hbound⟩ := History.exists_scal_le_at_bounded_distance.{u}
  obtain ⟨ε₂, hε₂, δ₀, hδ₀, c, hc, hback⟩ := exists_scalLEBack_of_neckCentre.{u}
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂), fun ε C A hε hεε hC => ?_⟩
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨K, hK, Φ, hbound⟩ :=
    hbound ε C A hε (hεε.trans (min_le_left _ _)) hC (fun _ => 1 / (4 * C)) fun _ => by positivity
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨K, hK, max Φ (1 / (4 * C)), lt_max_of_lt_right (by positivity), δ₀, hδ₀, √(c / (2 * K)),
    by positivity, fun {P} hδ hδle hPε hPC hPCC {S H} hbub hcn hnow {x r₀} hr hrr hh hhr ht hx
      w hw => ?_⟩
  set g := S.metric S.finish
  set Q := (r₀ ^ 2)⁻¹ with hQdef
  have hQ : 0 < Q := by positivity
  have hsqrt : ∀ a : ℝ, a / √Q = a * r₀ := fun a => by
    rw [hQdef, Real.sqrt_inv, Real.sqrt_sq hr.le, div_inv_eq_mul]
  have hQr : (P.r ^ 2)⁻¹ ≤ Q := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hrr 2)
  have hQt : max Φ (1 / (4 * C)) ≤ Q * S.finish := by
    rw [hQdef, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact ht
  have hKh : K * Q < c * (P.h ^ 2)⁻¹ := by
    have h1 : P.h ^ 2 ≤ c / (2 * K) * r₀ ^ 2 := by
      refine (pow_le_pow_left₀ hh.le hhr 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    rw [hQdef, ← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hK0 (pow_pos hh 2)]
  have hcan := hnow.mono hPε hPCC (hr.trans_le hrr) le_rfl
  rw [div_eq_mul_inv]
  refine hbound hbub hQ hx ?_ (fun z _ hzQ _ => hcan z (hQr.trans hzQ)) ?_ w
    (by rw [hsqrt]; exact hw)
  · linarith [(le_max_left _ _).trans hQt]
  intro z _ hzn hzQ Λ hΛ hΛK γ _ _ _ _ _ w hw
  set R := Global.scal g z
  have hR : 0 < R := hQ.trans_le hzQ
  have hs : 1 / (4 * C) / R ≤ S.finish := by
    rw [div_le_iff₀ hR]
    have h0 : 0 ≤ S.finish := le_trans (by positivity) ht
    exact ((le_max_right _ _).trans hQt).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hzQ h0)
  refine History.ScalLEBack.mono (fun _ _ => ?_) (hback hδ hδle hPC hbub hcn
    (by linarith [hεε.trans (min_le_right _ _)]) hzn (hQr.trans hzQ)
    (lt_of_le_of_lt ((le_mul_of_one_le_left hR.le hΛ).trans hΛK) hKh) (sub_nonneg.2 hs)
    (sub_le_self _ (by positivity)) ?_ hw)
  · nlinarith [le_mul_of_one_le_left hR.le hΛ]
  · rw [sub_sub_cancel]
    calc P.C * R * (1 / (4 * C) / R) = P.C / (4 * C) := by field_simp
      _ ≤ C / (4 * C) := div_le_div_of_nonneg_right hPCC (by positivity)
      _ = 1 / 4 := by field_simp

/-- **The same at all small scales.**  Where the threshold is at most `D / h²`, no relation between
`h` and `r₀` is needed. -/
theorem exists_scal_le_of_le_r_of_threshold :
    ∃ ε₀ > 0, ∀ ε C A : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∃ δ₀ > 0, ∀ D : ℝ, 0 ≤ D →
      ∃ K ≥ (1 : ℝ), ∃ Φ > (0 : ℝ),
      ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → P.ε ≤ ε → 0 ≤ P.C → P.C ≤ C →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P S.finish →
        HasCanonicalNeighbourhoods (S.metric S.finish) P.ε P.C P.r →
      ∀ {x : S.space.carrier} {r₀ : ℝ}, 0 < r₀ → r₀ ≤ P.r → 0 < P.h → P.Θ ≤ D / P.h ^ 2 →
        Φ * r₀ ^ 2 ≤ S.finish → Global.scal (S.metric S.finish) x ≤ (r₀ ^ 2)⁻¹ →
        ∀ w ∈ Riemannian.ball (S.metric S.finish) x (A * r₀),
          Global.scal (S.metric S.finish) w ≤ K / r₀ ^ 2 := by
  obtain ⟨ε₀, hε₀, hbound⟩ := exists_scal_le_of_le_r.{u}
  refine ⟨ε₀, hε₀, fun ε C A hε hεε hC => ?_⟩
  obtain ⟨K, hK, Φ, hΦ, δ₀, hδ₀, θ, hθ, hbound⟩ := hbound ε C A hε hεε hC
  refine ⟨δ₀, hδ₀, fun D hD => ⟨max K (D / θ ^ 2), le_max_of_le_left hK, Φ, hΦ,
    fun {P} hδ hδle hPε hPC hPCC {S H} hbub hcn hnow {x r₀} hr hrr hh hΘ ht hx w hw => ?_⟩⟩
  rcases le_or_gt P.h (θ * r₀) with hle | hgt
  · exact (hbound hδ hδle hPε hPC hPCC hbub hcn hnow hr hrr hh hle ht hx w hw).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · refine ((hbub.isValid.scal_le _ (right_mem_Icc.2 S.start_lt_finish.le) w).trans hΘ).trans
      (le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    rw [div_div, ← mul_pow]
    exact div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_left₀ (by positivity) hgt.le 2)

end Riemannian.Surgery

end
