/-
Cut-offs on small balls of the product of the line with a three-manifold.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChartBall
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# Cut-offs on small balls

On the product of the line with a closed framed three-manifold there are cut-offs on small balls
with gradients of the size of the inverse radius, uniformly in the centre. Functions with bounded
gradient change at most by a multiple of the radius there.

## Main results

* `SeibergWitten.VortexSurface.exists_ballCutoff`: the cut-offs.
-/

open Manifold MeasureTheory Set
open FarTopology.InstantonClosed SeibergWitten.FlowAsymptotics
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A cut-off on the ball of radius `r`. -/
private def IsBallCutoff
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (C t₀ : ℝ) (y₀ : Y) (r : ℝ) (ψ : ℝ → Y → ℝ) :
    Prop :=
  IsTestField univ ψ ∧ ψ t₀ y₀ = 1 ∧
    (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧ ‖pathGradient e ψ t y‖ ≤ C / r ∧
      (r ≤ |t - t₀| → ψ t y = 0)) ∧
    (volume.prod (frameVolume e)).real {p | ψ p.1 p.2 ≠ 0} ≤ C * r ^ 4 ∧
    ∀ (f : ℝ → Y → ℝ) (M : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
      (∀ t y i, |pathDeriv e f t y (unit i)| ≤ M) →
        ∀ t y, ψ t y ≠ 0 → |f t y - f t₀ y₀| ≤ C * r * M

private theorem IsBallCutoff.mono {C C' t₀ r : ℝ} {y₀ : Y} {ψ : ℝ → Y → ℝ}
    (h : IsBallCutoff e C t₀ y₀ r ψ) (hC : C ≤ C') (hr : 0 < r) :
    IsBallCutoff e C' t₀ y₀ r ψ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun t y => ⟨(h3 t y).1, (h3 t y).2.1, (h3 t y).2.2.1.trans (by gcongr),
    (h3 t y).2.2.2⟩, h4.trans (by gcongr), fun f M hf hM t y hψ => (h5 f M hf hM t y hψ).trans ?_⟩
  have : 0 ≤ M := (abs_nonneg _).trans (hM t y 0)
  gcongr

variable [T2Space Y] [CompactSpace Y]

/-- Cut-offs on small balls with centre near a point. -/
private theorem exists_nhds_isBallCutoff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : Y) :
    ∃ W ∈ 𝓝 x₀, ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ (t₀ : ℝ), ∀ y₀ ∈ W, ∀ r, 0 < r → r ≤ r₀ →
      ∃ ψ : ℝ → Y → ℝ, IsBallCutoff e C t₀ y₀ r ψ := by
  obtain ⟨o, F, rfl⟩ := FrameHodge.exists_orientedFrame he
  have := isFiniteMeasure_frameVolume he
  set φ := extChartAt (𝓡 3) x₀
  obtain ⟨s, hs, hst⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds (mem_extChartAt_target x₀))
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_comp_symm_sub_le (V := ℝ) he x₀ hst
  obtain ⟨C₂, hC₂, h2⟩ := exists_chartCutoff he x₀ hst
  obtain ⟨m, U, -, hU, h3⟩ := exists_chart_ball_bounds F x₀ (isCompact_closedBall (φ x₀) s) hst
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨D, hD⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (hb.continuous_deriv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨chartPatch (𝓡 3) x₀ (φ x₀) (s / 2), (isOpen_chartPatch x₀ _ _).mem_nhds
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (by positivity)⟩, 1 + C₁ + D + 6 * C₂ + 2 * U,
      s / 2, by positivity, by positivity, fun t₀ y₀ hy₀ r hr hrs => ?_⟩
  set q := φ y₀
  have hq : Metric.ball q r ⊆ Metric.closedBall (φ x₀) s := by
    refine (Metric.ball_subset_ball' ?_).trans Metric.ball_subset_closedBall
    linarith [Metric.mem_ball.1 hy₀.2]
  have hqy : φ.symm q = y₀ := φ.left_inv hy₀.1
  obtain ⟨g, hg, hg1, hg2, hg3, hg4⟩ := h2 q (r / 2) (half_pos hr)
    (by rwa [mul_div_cancel₀ r two_ne_zero])
  rw [mul_div_cancel₀ r two_ne_zero] at hg3
  let f (t : ℝ) : ℝ := b ((t - t₀) / r)
  have hf : ContDiff ℝ ∞ f := hb.comp ((contDiff_id.sub contDiff_const).div_const r)
  have hf0 {t : ℝ} (ht : r ≤ |t - t₀|) : f t = 0 := by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr]
    exact (one_le_div hr).2 ht
  have hf1 (t : ℝ) : |deriv f t| ≤ D / r := by
    have h4 : deriv f t = deriv b ((t - t₀) / r) / r := by
      refine (((hb.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const t₀).div_const r)).deriv).trans ?_
      simp [div_eq_mul_inv]
    rw [h4, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hD _) hr.le
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 * g p.2 :=
    (hf.contMDiff.comp contMDiff_fst).mul (hg.comp contMDiff_snd)
  have hfb (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := ⟨b.nonneg, b.le_one⟩
  have hψ0 {t : ℝ} {y : Y} (h : f t * g y ≠ 0) : |t - t₀| < r ∧ y ∈ chartPatch (𝓡 3) x₀ q r :=
    ⟨not_le.1 fun h4 => left_ne_zero_of_mul h (hf0 h4),
      hg3 (subset_tsupport _ (right_ne_zero_of_mul h))⟩
  refine ⟨fun t y => f t * g y, ⟨hψ, ?_, subset_univ _⟩, ?_, fun t y => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine HasCompactSupport.intro ((isCompact_closedBall t₀ r).prod isCompact_univ)
      fun p hp => ?_
    have h4 : r ≤ |p.1 - t₀| := by
      by_contra h
      exact hp ⟨Metric.mem_closedBall.2 (not_le.1 h).le, trivial⟩
    simp only [hf0 h4, zero_mul]
  · have h4 : f t₀ = 1 := b.one_of_mem_closedBall (by simp [b])
    have h5 := hg2 q (Metric.mem_closedBall_self (half_pos hr).le)
    rw [hqy] at h5
    simp only [h4, h5, mul_one]
  · exact mul_nonneg (hfb t).1 (hg1 y).1
  · exact mul_le_one₀ (hfb t).2 (hg1 y).1 (hg1 y).2
  · have h0 : pathDeriv F.toFun (fun t y => f t * g y) t y (unit 0) = deriv f t * g y := by
      rw [pathDeriv_unit_zero]
      exact deriv_mul_const (hf.differentiable (by simp) t) _
    have h4 (i : Fin 3) : pathDeriv F.toFun (fun t y => f t * g y) t y (unit i.succ) =
        f t * frameDeriv F.toFun i g y := by
      rw [pathDeriv_unit_succ]
      exact frameDeriv_clm_apply F.toFun i (ContinuousLinearMap.mul ℝ ℝ (f t))
        (hg.mdifferentiableAt (by simp))
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, norm_unit, mul_one, Fin.sum_univ_succ (n := 3), h0, h4, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (hfb t).1, abs_of_nonneg (hg1 y).1]
    refine (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hg1 y).2)
      (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (abs_nonneg _) (hfb t).2)).trans ?_
    refine (add_le_add (hf1 t) (Finset.sum_le_sum fun i _ => hg4 i y)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_div_iff₀ hr]
    field_simp
    push_cast
    linarith
  · intro h
    simp only [hf0 h, zero_mul]
  · have h4 : {p : ℝ × Y | f p.1 * g p.2 ≠ 0} ⊆
        Metric.ball t₀ r ×ˢ chartPatch (𝓡 3) x₀ q r := fun p hp => hψ0 hp
    have h5 : (frameVolume F.toFun).real (chartPatch (𝓡 3) x₀ q r) ≤ U * r ^ 3 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((h3 q r hr.le _ (isOpen_chartPatch x₀ q r).measurableSet).2 fun x hx =>
          ⟨hx.1, hq hx.2, Metric.ball_subset_closedBall hx.2⟩)
    have h6 : (volume.prod (frameVolume F.toFun))
        (Metric.ball t₀ r ×ˢ chartPatch (𝓡 3) x₀ q r) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
    refine (measureReal_mono h4 h6).trans ?_
    rw [measureReal_prod_prod, Real.volume_real_ball hr.le]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    have h7 : 0 ≤ (1 + C₁ + D + 6 * C₂) * r ^ 4 := by positivity
    linarith
  · intro v M hv hM t y hty
    obtain ⟨ht, hy⟩ := hψ0 hty
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t y 0)
    have h4 : |v t y - v t₀ y| ≤ M * |t - t₀| := by
      have h5 : ContDiff ℝ ∞ fun t => v t y :=
        contMDiff_iff_contDiff.1 (hv.comp (contMDiff_id.prodMk contMDiff_const))
      refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ)
        (fun t _ => h5.differentiable (by simp) t) (fun t _ => ?_) convex_univ trivial trivial
      rw [← pathDeriv_unit_zero (e := F.toFun)]
      exact hM t y 0
    have h5 := h1 (v t₀) (hv.comp (contMDiff_const.prodMk contMDiff_id)) q r M hq
      (fun y _ k => by
        rw [← pathDeriv_unit_succ]
        exact hM t₀ y k.succ) (φ y) hy.2 q (Metric.mem_ball_self hr)
    rw [hqy, φ.left_inv hy.1, Real.norm_eq_abs] at h5
    have h6 : ‖φ y - q‖ ≤ r := (mem_ball_iff_norm.1 hy.2).le
    have h7 := mul_le_mul_of_nonneg_left ht.le hM0
    have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hC₁ hM0)
    have h9 := abs_sub_le (v t y) (v t₀ y) (v t₀ y₀)
    have h10 : 0 ≤ (D + 6 * C₂ + 2 * U) * r * M := by positivity
    linarith

/-- **Cut-offs on small balls** of the product. -/
theorem exists_ballCutoff (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ (t₀ : ℝ) (y₀ : Y) (r : ℝ), 0 < r → r ≤ r₀ →
      ∃ ψ : ℝ → Y → ℝ, IsTestField univ ψ ∧ ψ t₀ y₀ = 1 ∧
        (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧ ‖pathGradient e ψ t y‖ ≤ C / r ∧
          (r ≤ |t - t₀| → ψ t y = 0)) ∧
        (volume.prod (frameVolume e)).real {p | ψ p.1 p.2 ≠ 0} ≤ C * r ^ 4 ∧
        ∀ (f : ℝ → Y → ℝ) (M : ℝ),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
          (∀ t y i, |pathDeriv e f t y (unit i)| ≤ M) →
            ∀ t y, ψ t y ≠ 0 → |f t y - f t₀ y₀| ≤ C * r * M := by
  have h := isCompact_univ (X := Y) |>.induction_on
    (p := fun S => ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ (t₀ : ℝ), ∀ y₀ ∈ S, ∀ r, 0 < r → r ≤ r₀ →
      ∃ ψ : ℝ → Y → ℝ, IsBallCutoff e C t₀ y₀ r ψ) ⟨1, 1, one_pos, one_pos, fun _ _ h => h.elim⟩
    (fun S T hST ⟨C, r₀, hC, hr₀, h⟩ => ⟨C, r₀, hC, hr₀, fun t y hy => h t y (hST hy)⟩)
    (fun S T ⟨C, r₀, hC, hr₀, h⟩ ⟨C', r₀', hC', hr₀', h'⟩ => ⟨max C C', min r₀ r₀',
      hC.trans_le (le_max_left _ _), lt_min hr₀ hr₀', fun t y hy r hr hrr => hy.elim
        (fun hy => (h t y hy r hr (hrr.trans (min_le_left _ _))).imp fun _ h =>
          h.mono (le_max_left _ _) hr)
        fun hy => (h' t y hy r hr (hrr.trans (min_le_right _ _))).imp fun _ h =>
          h.mono (le_max_right _ _) hr⟩)
    fun x _ => (exists_nhds_isBallCutoff he x).imp fun _ h => ⟨mem_nhdsWithin_of_mem_nhds h.1, h.2⟩
  exact h.imp fun C ⟨r₀, hC, hr₀, h⟩ => ⟨r₀, hC, hr₀, fun t y => h t y trivial⟩

end SeibergWitten.VortexSurface
