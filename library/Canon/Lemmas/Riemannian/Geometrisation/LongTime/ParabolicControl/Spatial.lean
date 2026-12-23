/-
Curvature and volume of balls at one time of a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.IsometricImage
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Continuity
import Canon.Lemmas.Riemannian.HamiltonIvey.Relative
import Canon.Lemmas.Riemannian.VolumeComparison.Component

/-!
# Balls at one time

* `Riemannian.Surgery.exists_curvatureMemOn_of_scalLEOnBall`: where the scalar curvature is at
  most `K r⁻²` and `r` is small against `√t`, pinching gives sectional curvature at least `-η r⁻²`.
* `Riemannian.ofReal_mul_pow_le_volume_ball`: the volume of a ball from that of a ball inside it.
* `Riemannian.Surgery.Stage.IsValid.exists_volume_ball_le`: volumes of balls at nearby times.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

/-- **The volume of a ball from one inside it.** Where the sectional curvature is at least `-r⁻²`
on a ball of radius `R ≤ a r` that contains a ball of radius `r` of volume at least `w r³`, its
concentric balls of radius `c ≤ R` have volume at least `w' c³`, `w' = w (6 a exp (2 a²))⁻³`. -/
theorem ofReal_mul_pow_le_volume_ball {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {x z : M} {a c r R w : ℝ} (hr : 0 < r) (hc : 0 < c) (hcR : c ≤ R) (hR : R ≤ a * r)
    (hK : CurvatureMemOn g (Riemannian.ball g z R) (Ici (-(r ^ 2)⁻¹)))
    (hsub : Riemannian.ball g x r ⊆ Riemannian.ball g z R)
    (hvol : ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r)) :
    ENNReal.ofReal (w / (6 * Real.exp (2 * a ^ 2) * a) ^ 3 * c ^ 3) ≤
      Riemannian.volumeMeasure g (Riemannian.ball g z c) := by
  have hR0 : 0 < R := hc.trans_le hcR
  have ha : 0 < a := pos_of_mul_pos_left (hR0.trans_le hR) hr.le
  have h := volumeMeasure_ball_le_of_sectional_ge_of_compactSpace g (p := z) (R := R)
    (k := (r ^ 2)⁻¹) (by positivity)
    (fun e he y hy hyb u v huv => by
      simpa [e.right_inv hy] using mem_Ici.1 (hK _ hyb e he (e.map_target hy) u v huv))
    (t := c / R) ⟨div_pos hc hR0, (div_le_one hR0).2 hcR⟩
  rw [div_mul_cancel₀ c hR0.ne'] at h
  set X := 6 * Real.exp (2 * a ^ 2) * a * r / c
  have hX : 0 < X := by positivity
  have hle : 6 * Real.exp (2 * (r ^ 2)⁻¹ * R ^ 2) / (c / R) ≤ X := by
    rw [div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    rw [show 6 * Real.exp (2 * a ^ 2) * a * r = 6 * Real.exp (2 * a ^ 2) * (a * r) by ring]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)) hR hR0.le
      (by positivity)
    rw [mul_assoc, inv_mul_eq_div]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 ?_) zero_le_two
    rw [← mul_pow]
    exact pow_le_pow_left₀ hR0.le hR 2
  have h2 := (hvol.trans (measure_mono hsub)).trans (h.trans
    (mul_le_mul' (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hle) 3) le_rfl))
  rw [← ENNReal.ofReal_pow hX.le] at h2
  have h3 := ENNReal.div_le_of_le_mul' h2
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hX 3)] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1
  simp only [X]
  field_simp

namespace Surgery

universe u

/-- **Pinching on a ball.** -/
theorem exists_curvatureMemOn_of_scalLEOnBall (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ {P : SurgeryParams} {S : Stage.{u}}, S.IsValid P →
      ∀ {t r ρ : ℝ} {z : S.space.carrier}, t ∈ Icc S.start S.finish → 0 < r → r ≤ b * √t →
        ScalLEOnBall ρ (K / r ^ 2) S t z →
        CurvatureMemOn (S.metric t) (Riemannian.ball (S.metric t) z ρ)
          (Ici (-(η / r ^ 2))) := by
  set k := max K 0 + 1
  have hk : 0 < k := by positivity
  set ε := η / (2 * k)
  have hε : 0 < ε := by positivity
  refine ⟨√(η / (2 * Real.exp (3 + ε⁻¹))), by positivity,
    fun {P S} hS {t r ρ z} ht hr hrb h => ?_⟩
  have ht0 : 0 ≤ t := hS.start_nonneg.trans ht.1
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hsmall : Real.exp (3 + ε⁻¹) * (1 + t)⁻¹ ≤ η / 2 / r ^ 2 := by
    have h1 := pow_le_pow_left₀ hr.le hrb 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht0, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)] at h1
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hr2]
    linarith
  intro y hy e he hye u v huv
  refine mem_Ici.2 (le_trans (neg_le_neg ?_) ((hS.pinched t ht).neg_le_sectionalCurvature_of_one_le
    ht0 hε (Q := (1 + t)⁻¹) (inv_mul_cancel₀ (by linarith)).ge he hye huv))
  have h1 : max (Global.scal (S.metric t) y) 0 ≤ k / r ^ 2 :=
    max_le ((h y hy).trans (div_le_div_of_nonneg_right
      ((le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)) hr2.le)) (by positivity)
  have h2 : ε * (k / r ^ 2) = η / 2 / r ^ 2 := by
    simp only [ε]
    field_simp
  have h3 : η / r ^ 2 = η / 2 / r ^ 2 + η / 2 / r ^ 2 := by ring
  linarith [mul_le_mul_of_nonneg_left h1 hε.le]

variable {P : SurgeryParams} {S : Stage.{u}}

/-- **Volumes of balls at nearby times.** In a stage the volume of a ball is at most a factor
times that of a slightly larger ball at a nearby time, with a factor near one. -/
theorem Stage.IsValid.exists_volume_ball_le (hS : S.IsValid P) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc S.start S.finish) [MeasurableSpace S.space.carrier]
    [BorelSpace S.space.carrier] {c c' : ℝ} (hc : c < c') {Λ : ℝ} (hΛ : 1 < Λ) :
    ∀ᶠ t in 𝓝[Icc S.start S.finish] t₀, ∀ x : S.space.carrier,
      Riemannian.volumeMeasure (S.metric t) (Riemannian.ball (S.metric t) x c) ≤
        ENNReal.ofReal Λ *
          Riemannian.volumeMeasure (S.metric t₀) (Riemannian.ball (S.metric t₀) x c') := by
  obtain ⟨B, hB⟩ := hS.exists_inner_le
  have hlim : ∀ f : ℝ → ℝ, Continuous f → Filter.Tendsto (fun t => f |t₀ - t|)
      (𝓝[Icc S.start S.finish] t₀) (𝓝 (f 0)) := fun f hf => by
    have : Continuous fun t : ℝ => f |t₀ - t| := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto t₀)
  have h1 := (hlim (fun d => Real.exp (B * d) * c) (by fun_prop)).eventually_lt_const
    (by simpa using hc : Real.exp (B * 0) * c < c')
  have h2 := (hlim (fun d => Real.exp (B * d) ^ 3) (by fun_prop)).eventually_lt_const
    (by simpa using hΛ : Real.exp (B * 0) ^ 3 < Λ)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t htc htΛ ht x
  have hvol := volumeMeasure_le_of_inner_le_sq (S.metric t₀) (S.metric t)
    (C := Real.exp (B * |t₀ - t|)) (Real.exp_pos _).le fun y v => by
      rw [abs_sub_comm]
      exact hB t ht t₀ ht₀ y v
  refine (hvol _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal htΛ.le) (measure_mono
    ((Riemannian.ball_subset_ball_of_inner_le _ _ (Real.exp_pos _) (hB t₀ ht₀ t ht) x c).trans
      (ball_subset_ball htc.le)))

end Surgery

end Riemannian
