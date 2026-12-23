/-
Cut-off singular parts on a surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy

/-!
# Cut-off singular parts

A function with a singularity at the centre of a chart, multiplied by a cut-off function, is a
function on the surface; off the centre its `∂̄` is a smooth form of type `(0, 1)` supported where
the cut-off function varies.

## Main results

* `FarTopology.ConformalBlocks.exists_cutOff`: cut-off functions.
* `FarTopology.ConformalBlocks.cutOff_mul`: the form and the function of a cut-off singular part.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff

namespace FarTopology.ConformalBlocks

/-- A smooth function which is `1` on the disc of radius `δ / 2` and `0` outside that of radius
`3 δ / 4`. -/
theorem exists_cutOff (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall c (3 * δ / 4) ∧
      ∀ w ∈ ball c (δ / 2), χ w = 1 := by
  let β : ContDiffBump c := ⟨δ / 2, 3 * δ / 4, by linarith, by linarith⟩
  refine ⟨fun w => (β w : ℂ), ofRealCLM.contDiff.comp β.contDiff, ?_, fun w hw => by
    simp [β.one_of_mem_closedBall (ball_subset_closedBall hw)]⟩
  refine closure_minimal (fun w hw => ?_) isClosed_closedBall
  rw [← β.tsupport_eq]
  exact subset_tsupport _ fun h => hw (by simp [h])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **A cut-off singular part.**  For a function `P` analytic on a closed disc in a chart but its
centre, and a cut-off function `χ` there, `∂̄χ · P` gives a smooth form of type `(0, 1)` supported
in the disc and zero near the centre, which off the centre is `∂̄` of the function `χ P` extended
by zero. -/
theorem cutOff_mul (e : atlas ℂ X) {c : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsub : closedBall c δ ⊆ e.1.target) {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ closedBall c (3 * δ / 4)) (hχ1 : ∀ w ∈ ball c (δ / 2), χ w = 1)
    {P : ℂ → ℂ} (hP : ∀ w ∈ closedBall c δ, w ≠ c → AnalyticAt ℂ P w) :
    ContDiff ℝ ∞ (fun w => wirtingerBar χ w * P w) ∧
      tsupport (fun w => wirtingerBar χ w * P w) ⊆ closedBall c (3 * δ / 4) ∧
      (∀ w ∈ ball c (δ / 2), wirtingerBar χ w * P w = 0) ∧
      (∀ y ∉ e.1.symm '' closedBall c δ,
        e.1.source.indicator (fun y => χ (e.1 y) * P (e.1 y)) y = 0) ∧
      (∀ w ∈ ball c (δ / 2),
        e.1.source.indicator (fun y => χ (e.1 y) * P (e.1 y)) (e.1.symm w) = P w) ∧
      ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, e'.1.symm z ≠ e.1.symm c →
        DifferentiableAt ℝ (e.1.source.indicator (fun y => χ (e.1 y) * P (e.1 y)) ∘ e'.1.symm) z ∧
          wirtingerBar (e.1.source.indicator (fun y => χ (e.1 y) * P (e.1 y)) ∘ e'.1.symm) z =
            chartForm e (fun w => wirtingerBar χ w * P w) e' z := by
  set φ : ℂ → ℂ := fun w => wirtingerBar χ w * P w with hφ
  have hinner : ∀ w ∈ ball c (δ / 2), φ w = 0 := fun w hw => by
    have h : χ =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact hχ1 v hv
    simp [φ, (wirtinger_congr h).2,
      (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
  have hφs : tsupport φ ⊆ tsupport χ := closure_minimal
    (fun w hw => by_contra fun h => hw (by simp [φ, (wirtinger_of_notMem_tsupport h).2]))
    (isClosed_tsupport _)
  have hball : tsupport χ ⊆ closedBall c δ :=
    hχs.trans (closedBall_subset_closedBall (by linarith))
  have hcut : ∀ z, z ≠ c → DifferentiableAt ℝ (fun v => χ v * P v) z ∧
      wirtingerBar (fun v => χ v * P v) z = φ z := by
    intro z hz
    by_cases h : z ∈ tsupport χ
    · have hpz := (hP z (hball h) hz).differentiableAt
      have hχz : DifferentiableAt ℝ χ z := hχ.differentiable (by simp) z
      refine ⟨hχz.mul (hpz.restrictScalars ℝ), ?_⟩
      rw [(wirtinger_mul hχz (hpz.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hpz).2,
        mul_zero, add_zero]
    · have hev : (fun v => χ v * P v) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with v hv
        simp [hv]
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
      simp [φ, (wirtinger_congr hev).2, (wirtinger_of_notMem_tsupport h).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]
  have hφd : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hzc : z = c
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (hzc ▸ mem_ball_self (half_pos hδ) : z ∈ ball c (δ / 2))]
        with y hy
      exact hinner y hy
    by_cases h : z ∈ tsupport χ
    · exact ((contDiff_wirtinger hχ).2.contDiffAt).mul
        (((hP z (hball h) hzc).contDiffAt (n := ∞)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
      simp [φ, (wirtinger_of_notMem_tsupport hy).2]
  set q : X → ℂ := e.1.source.indicator fun y => χ (e.1 y) * P (e.1 y) with hq
  set S := e.1.symm '' tsupport χ with hS
  have hSc : IsClosed S := ((((isCompact_closedBall c δ).of_isClosed_subset (isClosed_tsupport _)
    hball).image_of_continuousOn (e.1.continuousOn_symm.mono (hball.trans hsub)))).isClosed
  have hSs : S ⊆ e.1.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.1.map_target (hsub (hball hw))
  have hq0 : ∀ y ∉ S, q y = 0 := fun y hy => by
    refine indicator_apply_eq_zero.2 fun hys => ?_
    rw [image_eq_zero_of_notMem_tsupport (f := χ) fun h => hy ⟨_, h, e.1.left_inv hys⟩, zero_mul]
  refine ⟨hφd, hφs.trans hχs, hinner, fun y hy => hq0 y fun h => hy (image_mono hball h),
    fun w hw => ?_, fun e' z hz hne => ?_⟩
  · have hwt : w ∈ e.1.target :=
      hsub (closedBall_subset_closedBall (half_le_self hδ.le) (ball_subset_closedBall hw))
    simp [q, indicator_of_mem (e.1.map_target hwt), e.1.right_inv hwt, hχ1 w hw]
  by_cases hs : e'.1.symm z ∈ e.1.source
  · set v := e'.1.symm.trans e.1 with hv
    have hwv : z ∈ v.source := ⟨hz, hs⟩
    have hvz : v z ≠ c := fun h => hne (by rw [← h]; exact (e.1.left_inv hs).symm)
    have hev : q ∘ e'.1.symm =ᶠ[𝓝 z] (fun y => χ y * P y) ∘ v := by
      filter_upwards [v.open_source.mem_nhds hwv] with y hy
      simp only [Function.comp_apply, q, indicator_of_mem (show e'.1.symm y ∈ e.1.source from
        hy.2)]
      rfl
    have hvd := differentiableAt_transition e e' hwv
    obtain ⟨h1, h2⟩ := hcut _ hvz
    refine ⟨(h1.comp z (hvd.restrictScalars ℝ)).congr_of_eventuallyEq hev, ?_⟩
    rw [(wirtinger_congr hev).2, (wirtinger_comp_holomorphic h1 hvd).2, h2, chartForm,
      indicator_of_mem hwv]
  · have hev : q ∘ e'.1.symm =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(e'.1.continuousAt_symm hz).preimage_mem_nhds
        (hSc.isOpen_compl.mem_nhds fun h => hs (hSs h))] with y hy
      exact hq0 _ hy
    refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
    rw [(wirtinger_congr hev).2, (wirtinger_of_differentiableAt (differentiableAt_const _)).2,
      chartForm, indicator_of_notMem fun h => hs h.2]

end FarTopology.ConformalBlocks

end
