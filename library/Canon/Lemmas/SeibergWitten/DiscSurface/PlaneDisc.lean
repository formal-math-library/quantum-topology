/-
Elliptic equations of order one on small discs in the plane.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.FiniteNet
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneSolvable

/-!
# Solutions on small discs in the plane

On small discs an elliptic equation of order one has solutions that are small. They are cut off near
the edge of the disc, so the equation can be solved up to finitely many values.

## Main result

* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_of_disc`
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- **Small discs**: near a point an elliptic equation can be solved up to finitely many values. The
disc does not depend on the error. -/
theorem exists_isPlaneSolvable_of_disc {W : Set ℂ} (hW : IsOpen W) {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
    (hA : ContDiffOn ℝ ∞ A W) (hA' : ContDiffOn ℝ ∞ A' W) (hQ : ContDiffOn ℝ ∞ Q W)
    (hAA' : IsPlaneElliptic A A' W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) :
    ∃ ρ > 0, ∃ b : ℂ → ℂ →L[ℝ] ℂ, closedBall z₀ (2 * ρ) ⊆ W ∧ ContDiff ℝ ∞ b ∧
      tsupport b ⊆ {z | ρ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 / 2 * ρ} ∧ ∀ ε > 0, ∃ T : Set (ℂ → ℂ),
        T.Finite ∧ (∀ f ∈ T, IsPlaneTest (ball z₀ (2 * ρ)) f) ∧
        IsPlaneSolvable (planeOperator A A' Q) (closedBall z₀ ρ) (closedBall z₀ (3 / 2 * ρ)) 2
          (16 * ε) {h | ∃ f ∈ T, ∀ z, h z = b z (f z)} := by
  obtain ⟨ρ₁, hρ₁, hρW, hadj⟩ := exists_ball_integral_le hW hA hA' hQ hAA' hz₀ one_pos
  set ρ := ρ₁ / 3 with hρ'
  have hρ : 0 < ρ := by positivity
  have h2ρ : closedBall z₀ (2 * ρ) ⊆ W :=
    (closedBall_subset_ball (by linarith)).trans hρW
  -- the cut-off
  let β : ContDiffBump z₀ := ⟨ρ, 5 / 4 * ρ, hρ, by linarith⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hβs : tsupport β = closedBall z₀ (5 / 4 * ρ) := β.tsupport_eq
  have hβW : tsupport β ⊆ W :=
    hβs.trans_subset ((closedBall_subset_closedBall (by linarith)).trans h2ρ)
  -- the errors
  let a (z : ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ β z 1 • A z + fderiv ℝ β z I • A' z
  have hβ' (w : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ β z w :=
    (hβ.fderiv_right (by simp)).clm_apply contDiff_const
  have ha0 (z : ℂ) (hz : fderiv ℝ β z = 0) : a z = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [a, hz]
  have has : tsupport a ⊆ tsupport β :=
    closure_minimal (fun z hz => by_contra fun h => hz (ha0 z (fderiv_of_notMem_tsupport ℝ h)))
      (isClosed_tsupport _)
  have ha : ContDiff ℝ ∞ a := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport β
    · exact ((hβ' 1).contDiffAt.smul (hA.contDiffAt (hW.mem_nhds (hβW hz)))).add
        ((hβ' I).contDiffAt.smul (hA'.contDiffAt (hW.mem_nhds (hβW hz))))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz] with x hx
      exact ha0 x (fderiv_of_notMem_tsupport ℝ hx)
  have has' : tsupport a ⊆ closedBall z₀ (5 / 4 * ρ) := has.trans hβs.subset
  have haρ : tsupport a ⊆ {z | ρ ≤ ‖z - z₀‖} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const (by fun_prop))
    by_contra h
    refine hz (ha0 z ?_)
    rw [(β.eventuallyEq_one_of_mem_ball (mem_ball_iff_norm.2 (not_le.1 h))).fderiv_eq]
    exact fderiv_const_apply _
  have hac : HasCompactSupport a := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) has'
  -- the bounds
  have hD : closedBall z₀ (3 / 2 * ρ) ⊆ W := (closedBall_subset_closedBall (by linarith)).trans h2ρ
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall z₀ (3 / 2 * ρ)).exists_bound_of_continuousOn
    (hA.continuousOn.mono hD)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall z₀ (3 / 2 * ρ)).exists_bound_of_continuousOn
    (hA'.continuousOn.mono hD)
  obtain ⟨M₃, hM₃⟩ := ha.continuous.bounded_above_of_compact_support hac
  obtain ⟨M, hM, h₁, h₂, h₃⟩ : ∃ M, 0 < M ∧ M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M :=
    ⟨max 1 (max M₁ (max M₂ M₃)), by positivity, by simp, by simp, by simp⟩
  have hb : tsupport (fun z => (2 * (1 + 1) : ℝ) • a z) = tsupport a :=
    congrArg closure (Function.support_const_smul_of_ne_zero (2 * (1 + 1) : ℝ) a (by positivity))
  refine ⟨ρ, hρ, fun z => (2 * (1 + 1) : ℝ) • a z, h2ρ, ha.const_smul _, fun z hz =>
    ⟨haρ (hb.subset hz), (mem_closedBall_iff_norm.1 (has' (hb.subset hz))).trans (by linarith)⟩,
    fun ε hε => ?_⟩
  -- the values
  obtain ⟨T, hT, hTD, hTg⟩ := exists_finite_near hW hA hA' hQ hAA' hac.isCompact
    (isCompact_closedBall z₀ (3 / 2 * ρ)) (has'.trans ((closedBall_subset_ball (by linarith)).trans
      ball_subset_interior_closedBall)) hD (ε := (2 * ε / M) ^ 2) (by positivity)
  have h2 : closedBall z₀ (3 / 2 * ρ) ⊆ ball z₀ (2 * ρ) := closedBall_subset_ball (by linarith)
  have hTU (f : ℂ → ℂ) (hf : f ∈ T) : IsPlaneTest (ball z₀ (2 * ρ)) f :=
    (hTD f hf).mono (interior_subset.trans h2)
  have hUW : ball z₀ (2 * ρ) ⊆ W := ball_subset_closedBall.trans h2ρ
  have h3 := isPlaneSolvable_of_cutoff (N := 0) zero_le_one hε hM.le
    (div_pos (by positivity) hM).le isOpen_ball (hA.mono hUW) (hA'.mono hUW) (hQ.mono hUW)
    (fun w hw => hadj w (hw.mono (ball_subset_ball (by linarith))))
    (isClosed_closedBall (x := z₀) (ε := ρ)) (isClosed_closedBall (x := z₀) (ε := 3 / 2 * ρ)) h2
    Subset.rfl (fun z hz => ⟨(hM₁ z hz).trans h₁, (hM₂ z hz).trans h₂⟩) hβ
    (fun z => ⟨β.nonneg, β.le_one⟩) (fun z hz => β.one_of_mem_closedBall hz)
    (hβs.trans_subset (closedBall_subset_closedBall (by linarith))) ha
    (fun z => (hM₃ z).trans h₃) hTU (fun g hg h h' => hTg g hg.contDiff h h') fun g _ => by
      have h4 (z : ℂ) : fderiv ℝ β z 1 • A z (g z) + fderiv ℝ β z I • A' z (g z) - a z (g z) = 0 :=
        sub_self _
      simp only [h4, norm_zero, zero_pow two_ne_zero, integral_zero, zero_mul, add_zero]
      exact mul_nonneg (sq_nonneg _) (integral_nonneg fun z => by positivity)
  rw [mul_div_cancel₀ _ hM.ne', show 2 * (1 + 1) * (2 * ε + 2 * ε) = 16 * ε by ring] at h3
  rw [one_add_one_eq_two] at h3 ⊢
  exact ⟨T, hT, hTU, h3⟩

end SeibergWitten.DiscSurface
