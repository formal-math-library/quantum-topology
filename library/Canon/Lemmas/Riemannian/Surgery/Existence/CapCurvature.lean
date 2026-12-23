/-
The scalar curvature on the caps put in by surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData

/-!
# The scalar curvature on a surgery cap

* `Riemannian.Surgery.exists_scal_surgeryCap`: on caps of small quality and scale `Q` the scalar
  curvature at the points of a given ball is between fixed multiples of `Q`.
* `Riemannian.Surgery.exists_le_scal_surgeryCap`: the lower bound.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open StandardCap (capCoord capCoord_apply isMetricOn_capCoord exists_pos_le_scal_capCoord)

/-- On a compact ball the standard cap is bounded below by a multiple of the Euclidean metric. -/
theorem exists_mul_norm_sq_le_capCoord (R : ℝ) :
    ∃ m > 0, ∀ z ∈ closedBall (0 : Space 3) R, ∀ u, m * ‖u‖ ^ 2 ≤ capCoord z u u := by
  have hlog : Continuous StandardCap.logFactor := StandardCap.contDiff_logFactor.continuous
  have hc : Continuous fun z : Space 3 => 2 * Real.exp (StandardCap.logFactor (‖z‖ ^ 2)) := by
    fun_prop
  obtain ⟨m, hm, hle⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ))
    (isCompact_closedBall (0 : Space 3) R) hc.continuousOn
    fun z _ => mul_pos two_pos (Real.exp_pos _)
  refine ⟨m, hm, fun z hz u => ?_⟩
  rw [capCoord_apply, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (hle z hz) (sq_nonneg _)

/-- **Scalar curvature on a surgery cap.** On caps of small quality the scalar curvature at the
points of a ball is between fixed multiples of the scale. -/
theorem exists_scal_surgeryCap (R : ℝ) :
    ∃ δ₀ > 0, ∃ c > 0, ∃ C : ℝ, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
        ∀ x ∈ closedBall (0 : Space 3) R, c * Q ≤ Global.scal g (ψ x) ∧
          Global.scal g (ψ x) ≤ C * Q := by
  obtain ⟨c₀, hc₀, hscal⟩ := exists_pos_le_scal_capCoord (n := 3) le_rfl
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Space 3) R).exists_bound_of_continuousOn
    ((Coord.contDiffOn_scal isMetricOn_capCoord).continuousOn.mono (subset_univ _))
  obtain ⟨η, hη, hnear⟩ := exists_forall_scal_mem isMetricOn_capCoord
    (isCompact_closedBall (0 : Space 3) R) (subset_univ _)
    (isOpen_Ioo (a := c₀ / 2) (b := C₀ + 1)) fun u hu =>
      ⟨by linarith [hscal u], by linarith [(le_abs_self _).trans (hC₀ u hu)]⟩
  set ρ := max (R + 1) 2
  obtain ⟨m, hm, hcap⟩ := exists_mul_norm_sq_le_capCoord ρ
  have hρ : (2 : ℝ) ≤ ρ := le_max_right _ _
  refine ⟨min (min (1 / 3) ρ⁻¹) (min η (m / 2)), by positivity, c₀ / 2, by positivity, C₀ + 1,
    fun {M} _ _ _ g {δ Q ψ} hψ hδ hδ₀ hQ x hx => ?_⟩
  have hδ3 : δ ≤ 1 / 3 := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρe : ρ ≤ Real.exp δ⁻¹ := by
    have h : ρ ≤ δ⁻¹ := (le_inv_comm₀ (by linarith) hδ).2
      (hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith [Real.add_one_le_exp δ⁻¹]
  have hδη : δ ≤ η := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδm : δ < m := (hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
    (by linarith)
  have h3 : (3 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ three_pos hδ, inv_eq_one_div]
    exact hδ3
  have hsub : Metric.ball (0 : Space 3) ρ ⊆ Metric.ball 0 (Real.exp δ⁻¹) :=
    Metric.ball_subset_ball hρe
  set G := fun z => Q • pullback g ψ z with hG
  have hclose : ∀ j : ℕ, j ≤ 2 → ∀ z ∈ Metric.ball (0 : Space 3) ρ,
      ‖iteratedFDeriv ℝ j (fun z => G z - capCoord z) z‖ ≤ δ := fun j hj z hz => by
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by linarith [norm_nonneg z]))) (hψ.close j (by linarith) z (hsub hz))
  have hchart : ∀ z ∈ Metric.ball (0 : Space 3) ρ,
      ContDiffAt ℝ ∞ (chartAt (Space 3) (ψ z) ∘ ψ) z ∧
        PullsBackNear (pullback g ψ) (chartMetric g.inner (chartAt (Space 3) (ψ z)))
          (chartAt (Space 3) (ψ z) ∘ ψ) z := by
    intro z hz
    have hr : OpenPartialHomeomorph.refl (Space 3) ∈ atlas (Space 3) (Space 3) := by simp
    obtain ⟨h1, h2⟩ := pullsBackNear_chartMetric_comap (N := Space 3) (M := M)
      (fun z => pullback g ψ z) g.inner hr (chart_mem_atlas (Space 3) (ψ z)) (y := z) (mem_univ z)
      (mem_chart_source _ _) Metric.isOpen_ball (hsub hz) hψ.contMDiffOn (fun z _ v w => rfl)
    rw [chartMetric_refl] at h2
    exact ⟨h1, h2⟩
  have hP : IsMetricOn (pullback g ψ) (Metric.ball 0 ρ) := by
    refine ⟨Metric.isOpen_ball, fun z hz => ?_, fun z u v => g.symm (ψ z) _ _, fun z hz u hu => ?_⟩
    · exact (contDiffAt_of_pullsBackNear (hchart z hz).1
        ((contDiffOn_chartMetric g (chart_mem_atlas _ _)).contDiffAt
          ((chartAt _ (ψ z)).open_target.mem_nhds
            ((chartAt _ (ψ z)).map_source (mem_chart_source _ _)))) (hchart z hz).2).contDiffWithinAt
    · have h0 := hclose 0 zero_le z hz
      rw [norm_iteratedFDeriv_zero] at h0
      have h1 : (capCoord z - G z) u u ≤ δ * ‖u‖ * ‖u‖ :=
        (Real.le_norm_self _).trans (((capCoord z - G z).le_opNorm₂ u u).trans
          (by rw [norm_sub_rev]; gcongr))
      have h2 := hcap z (Metric.ball_subset_closedBall hz) u
      simp only [hG, sub_apply, smul_apply, smul_eq_mul] at h1
      have h3 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
      exact pos_of_mul_pos_right (show 0 < Q * pullback g ψ z u u by nlinarith) hQ.le
  have hGm : IsMetricOn G (Metric.ball 0 ρ) :=
    ⟨hP.isOpen, hP.contDiffOn.const_smul Q, fun z u v => congrArg (Q • ·) (hP.symm z u v),
      fun z hz u hu => mul_pos hQ (hP.pos z hz u hu)⟩
  have hx2 : x ∈ Metric.ball (0 : Space 3) ρ :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt
      ((lt_add_one R).trans_le (le_max_left _ _)))
  have hkey := hnear G x _ hx hx2 hGm fun j hj => (hclose j hj x hx2).trans hδη
  obtain ⟨hτ, hp⟩ := hchart x hx2
  have hs := mem_chart_source (Space 3) (ψ x)
  have hmem : (chartAt (Space 3) (ψ x) ∘ ψ) x ∈ (chartAt (Space 3) (ψ x)).target :=
    (chartAt (Space 3) (ψ x)).map_source hs
  rw [hP.scal_const_smul hx2 hQ,
    Coord.scal_pullback (m' := chartMetric g.inner (chartAt (Space 3) (ψ x))) hP
      (isMetricOn_chartMetric g (chart_mem_atlas _ (ψ x))) hx2 hmem
      (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp] at hkey
  refine ⟨?_, ?_⟩
  · rw [mul_comm, ← le_inv_mul_iff₀ hQ]
    exact hkey.1.le
  · rw [mul_comm (C₀ + 1) Q, ← inv_mul_le_iff₀ hQ]
    exact hkey.2.le

/-- On caps of small quality the scalar curvature at the points of a ball is at least a fixed
multiple of the scale. -/
theorem exists_le_scal_surgeryCap (R : ℝ) :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
        ∀ x ∈ closedBall (0 : Space 3) R, c * Q ≤ Global.scal g (ψ x) := by
  obtain ⟨δ₀, hδ₀, c, hc, C, h⟩ := exists_scal_surgeryCap R
  exact ⟨δ₀, hδ₀, c, hc, fun g _ _ _ hψ hδ hle hQ x hx => (h g hψ hδ hle hQ x hx).1⟩

end Riemannian.Surgery
