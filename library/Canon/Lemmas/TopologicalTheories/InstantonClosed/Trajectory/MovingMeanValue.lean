/-
The mean value inequality for the velocity in moving frames, uniform in a family.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityMeanValue

/-!
# Small energy in moving frames, uniformly in a family

A path of frames has minus the trace of its velocity as logarithmic derivative of the volume.  For
a smooth family of paths of frames, each constant near both ends, the mean value inequality on the
cylinder holds with constants which serve a compact interval of parameters and all times: near the
moving part by the inequality for a family, elsewhere by that of the two end frames.  With the
Bochner inequality the selection argument bounds the velocity of the solutions with bounded
gradients by a small energy, up to one.  The equation is needed only near the strip.

## Main results

* `FarTopology.InstantonClosed.volumeRate_eq_neg_trace`: the rate of the volume.
* `FarTopology.InstantonClosed.exists_mean_value_frameFamily`: the mean value inequality.
* `FarTopology.InstantonClosed.exists_bochner_moving_sup_le`: the Bochner inequality.
* `FarTopology.InstantonClosed.exists_moving_velocityDensity_le_of_integral_le`: small energy on a
  strip bounds the velocity on the half strip.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Path

variable {F : ℝ → OrientedFrame o}

/-- The velocity of a path of frames is the opposite of the rate of the matrices back, moved to the
frame. -/
theorem pathVelocity_eq_neg (hF : IsSmoothFramePath e F) (t : ℝ) (x : M) :
    pathVelocity e F t x =
      -(pathMatrix e F t x * matrixVelocity (symmMatrix e F) t x) := by
  have h1 : ∀ s, pathMatrix e F s x * symmMatrix e F s x = 1 := fun s =>
    transition_mul_transition_eq_one (F s) e x
  have hsum : Matrix.of (fun a b => deriv (fun s => pathMatrix e F s x a b) t) *
      symmMatrix e F t x +
        pathMatrix e F t x * matrixVelocity (symmMatrix e F) t x = 0 := by
    ext a b
    have hd : HasDerivAt (fun s => ∑ k, pathMatrix e F s x a k * symmMatrix e F s x k b)
        (∑ k, (deriv (fun s => pathMatrix e F s x a k) t * symmMatrix e F t x k b +
          pathMatrix e F t x a k * deriv (fun s => symmMatrix e F s x k b) t)) t :=
      HasDerivAt.fun_sum fun k _ =>
        ((contDiff_time (hF.smooth a k) x).differentiable (by simp) t).hasDerivAt.mul
          ((contDiff_time (hF.smooth_symm k b) x).differentiable (by simp) t).hasDerivAt
    have hconst : HasDerivAt
        (fun s => ∑ k, pathMatrix e F s x a k * symmMatrix e F s x k b) 0 t := by
      simp only [← Matrix.mul_apply, h1]
      exact hasDerivAt_const t _
    simpa [Matrix.mul_apply, matrixVelocity, Finset.sum_add_distrib] using hd.unique hconst
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left hsum)
  exact congrArg _ (congrFun (inv_transition e (F t)) x)

/-- **The volume of a path of frames** has minus the trace of its velocity as logarithmic
derivative. -/
theorem volumeRate_eq_neg_trace (hF : IsSmoothFramePath e F) (t : ℝ) (x : M) :
    volumeRate e F t x = -(pathVelocity e F t x).trace := by
  have hpos : ∀ s, 0 < (e.transition (F s) x).det := fun s => det_transition_pos e (F s) x
  have hρ : ∀ s, frameRatio e.isFrame (F s).toFun x = (e.transition (F s) x).det⁻¹ := fun s => by
    show |(e.transition (F s) x).det|⁻¹ = _
    rw [abs_of_pos (hpos s)]
  simp only [volumeRate, hρ]
  have hd := Cylinder.hasDerivAt_det_transition hF.smooth t x
  rw [(hd.fun_inv (hpos t).ne').deriv]
  field_simp [(hpos t).ne']

/-- The rate of the volume of a bounded path of frames is bounded. -/
theorem abs_volumeRate_le {C₀ : ℝ} (hF : IsFramePathBounded e F C₀) (t : ℝ) (x : M) :
    |volumeRate e F t x| ≤ 3 * C₀ := by
  rw [volumeRate_eq_neg_trace hF.toIsSmoothFramePath, pathVelocity_eq_neg hF.toIsSmoothFramePath,
    Matrix.trace_neg, neg_neg, Matrix.trace]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (hF.velocity t x i i).1).trans_eq (by simp))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **The Bochner inequality along a solution of bounded frames and gradients.**  If the equation
holds near a time and the energy density `u` is at most `B ≥ 1` on that slice, the expression
under the divergence is at most `C B` there and the error at most `C (1 + √B) B`, with a constant
of the bounds alone. -/
theorem exists_bochner_moving_sup_le {δ : ℝ} (hδ : 0 < δ) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (A : ℝ → Form M),
      IsFramePathBounded e F C₀ → IsBoundedGradient e G L → ∀ {S : Set ℝ},
      IsMovingSolutionOn e F G A S →
      let v := movingVelocity e F A
      let w := movingDefect e F A
      ∀ t, S ∈ 𝓝 t →
      ∀ B, 1 ≤ B → (∀ y, velocityDensity (v t) y ≤ B) → ∀ x,
        |fluxTime (v t) (w t) x| ≤ C * B ∧ (∀ b, |fluxSpace (v t) (w t) b x| ≤ C * B) ∧
        (1 - δ) * gradientDensity (F t) (A t) (v t) (formVelocity v t) x +
          (deriv (fun s => fluxTime (v s) (w s) x) t +
            volumeRate e F t x * fluxTime (v t) (w t) x) +
            frameDiv (F t) (fluxSpace (v t) (w t)) x - C * ((1 + √B) * B) ≤
          (deriv (deriv fun s => velocityDensity (v s) x) t +
            volumeRate e F t x * deriv (fun s => velocityDensity (v s) x) t +
            frameLaplacian (F t) (velocityDensity (v t)) x) / 2 := by
  obtain ⟨D, hD0, hD⟩ := exists_norm_movingDefect_le (e := e) (C₀ := 3 * C₀) (by positivity) hL
  obtain ⟨C, hC0, hC⟩ :=
    exists_bochner_moving_le (e := e) hδ (C₀ := 3 * C₀) (by positivity) hL
  refine ⟨max (C * (1 + 12 * D ^ 2)) (6 * D), le_max_of_le_right (by positivity),
    fun F G A hF₀ hG S hsol => ?_⟩
  intro v w t hflow B hB hu x
  have hF : IsFramePathBounded e F (3 * C₀) := hF₀.mono (by linarith)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hv : ∀ a y, ‖v t a y‖ ≤ √B := fun a y => Real.le_sqrt_of_sq_le
    ((Finset.single_le_sum (f := fun a => ‖v t a y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans (hu y))
  have hs1 : 1 ≤ √B := Real.one_le_sqrt.2 hB
  have hw : ∀ a, ‖w t a x‖ ≤ D * (2 * √B) := fun a =>
    (hD _ _ A hF hG hsol hflow (√B) (Real.sqrt_nonneg _) hv a x).trans (by nlinarith)
  have hsq : √B * √B = B := Real.mul_self_sqrt hB0
  have hin : ∀ a b, |⟪v t a x, w t b x⟫| ≤ 2 * D * B := fun a b => by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hv a x) (hw b) (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    linear_combination 2 * D * hsq
  refine ⟨?_, fun b => ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ => hin a a).trans_eq (by simp; ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)
    refine (abs_sub _ _).trans ((add_le_add (hin _ _) (hin _ _)).trans ?_)
    nlinarith
  have hκ : |volumeRate e F t x| ≤ 3 * C₀ := abs_volumeRate_le hF₀ t x
  have hW : velocityDensity (w t) x ≤ 12 * D ^ 2 * B := by
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hw a) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination 12 * D ^ 2 * hsq
  have h := hC _ _ A hF hG hsol t (mem_of_mem_nhds hflow) x _ hκ
  have hu0 : 0 ≤ velocityDensity (v t) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : C * ((1 + √(velocityDensity (v t) x)) * velocityDensity (v t) x +
      velocityDensity (w t) x) ≤ max (C * (1 + 12 * D ^ 2)) (6 * D) * ((1 + √B) * B) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
      (add_le_add le_rfl (Real.sqrt_le_sqrt (hu x))) (hu x) hu0 (by positivity))
      hW) hC0) (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    nlinarith [mul_nonneg (mul_nonneg hC0 (sq_nonneg D)) (mul_nonneg (Real.sqrt_nonneg B) hB0)]
  linarith

end Path

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {c d a b : ℝ} {e₀ e₁ : OrientedFrame o} (h₀ : ∀ σ ∈ Icc c d, ∀ t < a, F σ t = e₀)
  (h₁ : ∀ σ ∈ Icc c d, ∀ t, b < t → F σ t = e₁)

include hF h₀ h₁

/-- **The mean value inequality on the cylinders of a family**, in divergence form, with constants
independent of the parameter and the time. -/
theorem exists_mean_value_frameFamily : ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ σ ∈ Icc c d, ∀ (u p : ℝ → M → ℝ) (q : ℝ → Fin 3 → M → ℝ), IsSmoothFamily u →
      IsSmoothFamily p → (∀ i, IsSmoothFamily fun t => q t i) → (∀ t x, 0 ≤ u t x) →
      ∀ t₀ A B K r : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ K → 0 < r → r ≤ r₀ →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x, |p t x| ≤ A ∧ (∀ i, |q t i x| ≤ A) ∧
        deriv (fun s => p s x) t + volumeRate e (F σ) t x * p t x + frameDiv (F σ t) (q t) x - B -
          K * u t x ≤ cylinderLaplacian e (F σ) u t x) →
      ∀ x, u t₀ x ≤ C * (((r ^ 4)⁻¹ + K ^ 2) * (∫ t in (t₀ - r)..(t₀ + r),
        ∫ y, u t y ∂frameVolume (F σ t).toFun) + r * A + r ^ 2 * B) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, hfam⟩ :=
    exists_mean_value_parameterFamily (g := F) hF c d (a - 1) (b + 1)
  obtain ⟨C₂, r₂, hC₂, hr₂, hleft⟩ := exists_mean_value e₀
  obtain ⟨C₃, r₃, hC₃, hr₃, hright⟩ := exists_mean_value e₁
  refine ⟨max C₁ (max C₂ C₃), min (min r₁ r₂) (min r₃ 1), lt_max_of_lt_left hC₁, by positivity,
    fun σ hσ u p q hu hp hq hu0 t₀ A B K r hA hB hK hr hrr hineq x => ?_⟩
  have hab : t₀ - r ≤ t₀ + r := by linarith
  have hr₁' : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₂' : r ≤ r₂ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₃' : r ≤ r₃ := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnn : 0 ≤ ((r ^ 4)⁻¹ + K ^ 2) * (∫ t in (t₀ - r)..(t₀ + r),
      ∫ y, u t y ∂frameVolume (F σ t).toFun) + r * A + r ^ 2 * B :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab
      fun t _ => integral_nonneg (hu0 t))) (by positivity)) (by positivity)
  by_cases ht₀ : t₀ ∈ Icc (a - 1) (b + 1)
  · exact ((hfam σ hσ) u p q hu hp hq hu0 t₀ ht₀ A B K r hA hB hK hr hr₁' hineq x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  have hend : ∀ f : OrientedFrame o, (∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ᶠ s in 𝓝 t, F σ s = f) →
      (∫ t in (t₀ - r)..(t₀ + r), ∫ y, u t y ∂frameVolume (F σ t).toFun) =
          ∫ t in (t₀ - r)..(t₀ + r), ∫ y, u t y ∂frameVolume f.toFun ∧
        ∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ y, |p t y| ≤ A ∧ (∀ i, |q t i y| ≤ A) ∧
          deriv (fun s => p s y) t + frameDiv f (q t) y - B - K * u t y ≤
            deriv (deriv fun s => u s y) t + frameLaplacian f (u t) y := fun f hfr => by
    refine ⟨intervalIntegral.integral_congr fun t ht => ?_, fun t ht y => ?_⟩
    · rw [(hfr t (uIcc_of_le hab ▸ ht)).self_of_nhds]
    obtain ⟨ha, hb, hc⟩ := hineq t ht y
    refine ⟨ha, hb, ?_⟩
    have hκ : volumeRate e (F σ) t y = 0 := by
      rw [volumeRate, EventuallyEq.deriv_eq (f := fun _ => frameRatio e.isFrame f.toFun y)
        ((hfr t ht).mono fun s hs => by simp only [hs]), deriv_const, zero_div]
    rw [cylinderLaplacian, hκ, (hfr t ht).self_of_nhds] at hc
    simpa using hc
  rcases not_and_or.1 ht₀ with h | h
  · obtain ⟨heq, hin⟩ := hend e₀ fun t ht => (eventually_lt_nhds (b := a)
      (by linarith [ht.2])).mono fun s hs => h₀ σ hσ s hs
    rw [heq] at hnn ⊢
    exact (hleft u p q hu hp hq hu0 t₀ A B K r hA hB hK hr hr₂' hin x).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hnn)
  · obtain ⟨heq, hin⟩ := hend e₁ fun t ht => (eventually_gt_nhds (b := b)
      (by linarith [ht.1])).mono fun s hs => h₁ σ hσ s hs
    rw [heq] at hnn ⊢
    exact (hright u p q hu hp hq hu0 t₀ A B K r hA hB hK hr hr₃' hin x).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hnn)

/-- **The mean value inequality of the velocity**, uniform over the parameters and the bounded
gradients. -/
theorem exists_mean_value_moving_velocity {L : ℝ} (hL : 0 ≤ L) : ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ σ ∈ Icc c d, ∀ (G : ℝ → Form M → Form M) (A : ℝ → Form M), IsBoundedGradient e G L →
      ∀ {S : Set ℝ}, IsMovingSolutionOn e (F σ) G A S →
      ∀ t ρ B, 0 < ρ → ρ ≤ r₀ → (∀ s, |s - t| ≤ ρ → S ∈ 𝓝 s) → 1 ≤ B →
        (∀ s y, |s - t| ≤ ρ → velocityDensity (movingVelocity e (F σ) A s) y ≤ B) → ∀ x,
          velocityDensity (movingVelocity e (F σ) A t) x ≤ C * ((ρ ^ 4)⁻¹ *
            (∫ s in (t - ρ)..(t + ρ), ∫ y, velocityDensity (movingVelocity e (F σ) A s) y
              ∂frameVolume (F σ s).toFun) +
            ρ * B + ρ ^ 2 * (1 + √B) * B) := by
  obtain ⟨C₀, hC₀, hFb⟩ := exists_isFramePathBounded_family hF isCompact_Icc h₀ h₁
  obtain ⟨C, r₀, hC, hr₀, hmv⟩ := exists_mean_value_frameFamily hF h₀ h₁
  obtain ⟨C', hC', hbo⟩ := exists_bochner_moving_sup_le (e := e) one_pos hC₀ hL
  refine ⟨C * (1 + 2 * C'), r₀, by positivity, hr₀,
    fun σ hσ G A hG S hsol t ρ B hρ hρ₀ hflow hB hub x => ?_⟩
  have hs := (hFb σ hσ).toIsSmoothFramePath
  have hv := isSmoothPath_movingVelocity hs hsol.smooth
  have hw := isSmoothPath_movingDefect hs hsol.smooth
  specialize hbo (F σ) G A (hFb σ hσ) hG hsol
  set v := movingVelocity e (F σ) A
  set w := movingDefect e (F σ) A
  have hu0 : ∀ s y, 0 ≤ velocityDensity (v s) y := fun s y =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hp := isSmoothFamily_fluxTime hv hw
  have hq := isSmoothFamily_fluxSpace hv hw
  have hineq : ∀ s ∈ Icc (t - ρ) (t + ρ), ∀ y, |2 * fluxTime (v s) (w s) y| ≤ 2 * C' * B ∧
      (∀ b, |2 * fluxSpace (v s) (w s) b y| ≤ 2 * C' * B) ∧
      deriv (fun r => 2 * fluxTime (v r) (w r) y) s +
          volumeRate e (F σ) s y * (2 * fluxTime (v s) (w s) y) +
          frameDiv (F σ s) (fun b z => 2 * fluxSpace (v s) (w s) b z) y -
            2 * C' * ((1 + √B) * B) - 0 * velocityDensity (v s) y ≤
        deriv (deriv fun r => velocityDensity (v r) y) s +
          volumeRate e (F σ) s y * deriv (fun r => velocityDensity (v r) y) s +
          frameLaplacian (F σ s) (velocityDensity (v s)) y := fun s hs y => by
    have hst : |s - t| ≤ ρ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h1, h2, h3⟩ := hbo s (hflow s hst) B hB (fun z => hub s z hst) y
    refine ⟨?_, fun b => ?_, ?_⟩
    · rw [abs_mul, abs_two]
      linarith
    · rw [abs_mul, abs_two]
      linarith [h2 b]
    have hdiv : frameDiv (F σ s) (fun b z => 2 * fluxSpace (v s) (w s) b z) y =
        2 * frameDiv (F σ s) (fluxSpace (v s) (w s)) y := by
      rw [frameDiv, frameDiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show frameDeriv (F σ s).toFun b (fun z => 2 * fluxSpace (v s) (w s) b z) y =
          2 * frameDeriv (F σ s).toFun b (fluxSpace (v s) (w s) b) y from
        frameDeriv_clm_apply (F σ s).toFun b (ContinuousLinearMap.mul ℝ ℝ 2)
          ((contMDiff_slice (hq b) s).mdifferentiableAt (by simp))]
      ring
    rw [deriv_const_mul _ ((contDiff_time hp y).differentiable (by simp) s), hdiv, zero_mul,
      sub_zero]
    linarith
  refine (hmv σ hσ _ _ _ (isSmoothFamily_velocityDensity hv)
    (contMDiff_const.mul hp) (fun b => contMDiff_const.mul (hq b)) hu0 t (2 * C' * B)
    (2 * C' * ((1 + √B) * B)) 0 ρ (by positivity) (by positivity) le_rfl hρ hρ₀ hineq x).trans ?_
  have hU : 0 ≤ (ρ ^ 4)⁻¹ * ∫ s in (t - ρ)..(t + ρ),
      ∫ y, velocityDensity (v s) y ∂frameVolume (F σ s).toFun :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun s _ =>
      integral_nonneg (hu0 s))
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : 0 ≤ ρ * B + ρ ^ 2 * ((1 + √B) * B) := by positivity
  nlinarith [mul_nonneg hC' hU]

/-- **Small energy on a strip bounds the velocity on the half strip**, up to one, with constants
uniform over the parameters and the bounded gradients. -/
theorem exists_moving_velocityDensity_le_of_integral_le {L : ℝ} (hL : 0 ≤ L) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ σ ∈ Icc c d, ∀ (G : ℝ → Form M → Form M) (A : ℝ → Form M), IsBoundedGradient e G L →
      ∀ {S : Set ℝ}, IsMovingSolutionOn e (F σ) G A S →
      ∀ t₀ r : ℝ, 0 < r → (∀ s, |s - t₀| ≤ r → S ∈ 𝓝 s) →
        (∫ s in (t₀ - r)..(t₀ + r), ∫ y, velocityDensity (movingVelocity e (F σ) A s) y
          ∂frameVolume (F σ s).toFun) ≤ ε →
        ∀ t x, |t - t₀| ≤ r / 2 → velocityDensity (movingVelocity e (F σ) A t) x ≤
          C * (∫ s in (t₀ - r)..(t₀ + r), ∫ y, velocityDensity (movingVelocity e (F σ) A s) y
            ∂frameVolume (F σ s).toFun) * ((r ^ 4)⁻¹ + 1) + 1 := by
  obtain ⟨C₁, ρ₀, hC₁, hρ₀, hmv⟩ := exists_mean_value_moving_velocity hF h₀ h₁ hL
  obtain ⟨ε, C, hε, hC, hsel⟩ := exists_forall_le_of_mean_value (M := M) (C₁ := 3 * C₁)
    (ρ₀ := min ρ₀ (min 1 (4 * C₁)⁻¹)) (by positivity) (by positivity)
  refine ⟨ε, C, hε, hC, fun σ hσ G A hG S hsol t₀ r hr hflow hE t x ht => ?_⟩
  specialize hmv σ hσ G A hG hsol
  have hs := isSmoothFramePath_member hF σ
  have hv := isSmoothPath_movingVelocity hs hsol.smooth
  set u : ℝ → M → ℝ := fun s y => velocityDensity (movingVelocity e (F σ) A s) y
  have hu : IsSmoothFamily u := isSmoothFamily_velocityDensity hv
  have hu0 : ∀ s y, 0 ≤ u s y := fun s y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set E := ∫ s in (t₀ - r)..(t₀ + r), ∫ y, u s y ∂frameVolume (F σ s).toFun
  have hint := continuous_integral_frameVolume (e := e) (f := (F σ)) hs.smooth hu.continuous
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg (by linarith) fun s _ =>
    integral_nonneg (hu0 s)
  have hex : max (u t x - 1) 0 ≤ C * E * ((r ^ 4)⁻¹ + 1) := by
    refine hsel (fun s y => max (u s y - 1) 0)
      ((hu.continuous.sub continuous_const).max continuous_const) (fun s y => le_max_right _ _)
      t₀ r E hr hE0 hE (fun s ρ B hρ hρ' hin hub y => ?_) t x ht
    obtain ⟨hρ₀', hρ''⟩ := le_min_iff.1 hρ'
    obtain ⟨hρ1, hρC⟩ := le_min_iff.1 hρ''
    have hB : 0 ≤ B := (le_max_right _ _).trans (hub s y (by simpa using hρ.le))
    refine max_le ?_ (by positivity)
    have h := hmv s ρ (B + 1) hρ hρ₀'
      (fun q hq => hflow q ((abs_sub_le q s t₀).trans (by linarith))) (by linarith)
      (fun s' y' hs' => by
      linarith [(le_max_left (u s' y' - 1) 0).trans (hub s' y' hs')]) y
    have hsE : (ρ ^ 4)⁻¹ *
        (∫ s' in (s - ρ)..(s + ρ), ∫ z, u s' z ∂frameVolume (F σ s').toFun) ≤
          (ρ ^ 4)⁻¹ * E := by
      obtain ⟨hl, hl'⟩ := abs_le.1 (le_sub_iff_add_le.2 hin)
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (by linarith)
        (by linarith) (by linarith) (ae_of_all _ fun s' => integral_nonneg (hu0 s'))
        (hint.intervalIntegrable _ _)) (by positivity)
    have hsq : √(B + 1) ≤ √B + 1 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B]
    have hBB : (1 + √(B + 1)) * (B + 1) ≤ 3 * ((1 + √B) * B) + 3 := by
      refine (mul_le_mul_of_nonneg_right (by linarith : 1 + √(B + 1) ≤ 2 + √B)
        (by linarith)).trans ?_
      nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B, sq_nonneg (√B - 1)]
    have hC4 : 4 * C₁ * ρ ≤ 1 := by
      have := (mul_le_mul_of_nonneg_left hρC (by positivity : 0 ≤ 4 * C₁))
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
    have h0 : 0 ≤ C₁ * ((ρ ^ 4)⁻¹ * E) := by positivity
    have h1 : 0 ≤ C₁ * (ρ * B) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hBB (by positivity : 0 ≤ C₁ * ρ ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hρ2 hC₁.le
    have h4 := mul_le_mul_of_nonneg_left hsE hC₁.le
    show u s y - 1 ≤ _
    nlinarith
  linarith [(le_max_left (u t x - 1) 0).trans hex]

end FarTopology.InstantonClosed

end
