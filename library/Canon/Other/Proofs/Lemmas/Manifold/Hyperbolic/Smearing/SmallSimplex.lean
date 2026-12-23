import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Bisection
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.ConeLift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Images of small simplices

A map of the cone of forms that fixes the form of `(0, 1)` and has bounded derivative nearby takes
a straight simplex of size `ε` there to one of volume at most a multiple of `ε³`, and to first
order multiplies the signed volume by the determinant of its derivative.

## Main results

* `Canon.UpperHalfSpace3.exists_abs_straightVolume_comp_le`
* `Canon.UpperHalfSpace3.tendsto_straightVolume_comp_sub`
* `Canon.UpperHalfSpace3.exists_straightVolume_ne_zero`
-/

noncomputable section

open Matrix Set Topology Filter

namespace Canon.UpperHalfSpace3

/-- The determinant of the form of `(0, 1)` and three vectors. -/
def basePointDet (d : Fin 3 → Fin 4 → ℝ) : ℝ :=
  (Matrix.of (Fin.cons (lorentzPoint default) d : Fin 4 → Fin 4 → ℝ)).det

/-- The determinant is continuous. -/
theorem continuous_basePointDet : Continuous basePointDet := by
  refine Continuous.matrix_det (continuous_matrix fun k l => ?_)
  refine Fin.cases ?_ (fun j => ?_) k
  · simpa using continuous_const
  · simpa [Function.comp_def] using (continuous_apply l).comp (continuous_apply j)

/-- The vertices of a path are continuous in its steps. -/
theorem continuous_stepTuple (a : Fin 4 → ℝ) : Continuous fun d : Fin 3 → (Fin 4 → ℝ) =>
    stepTuple a d := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp [stepTuple] <;> fun_prop

/-- The determinant of the vertices of a path from the form of `(0, 1)`. -/
theorem det_stepTuple_smul (ε : ℝ) (d : Fin 3 → Fin 4 → ℝ) :
    (Matrix.of (stepTuple (lorentzPoint default) (ε • d))).det = ε ^ 3 * basePointDet d := by
  have h : Matrix.of (stepTuple (lorentzPoint default) (ε • d)) =
      (!![1, 0, 0, 0; 1, ε, 0, 0; 1, ε, ε, 0; 1, ε, ε, ε] : Matrix (Fin 4) (Fin 4) ℝ) *
        Matrix.of (Fin.cons (lorentzPoint default) d : Fin 4 → Fin 4 → ℝ) := by
    rw [show (Fin.cons (lorentzPoint default) d : Fin 4 → Fin 4 → ℝ) =
        ![(lorentzPoint default), d 0, d 1, d 2] by
      funext k; fin_cases k <;> rfl]
    ext k l
    fin_cases k <;> simp [stepTuple, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h, Matrix.det_mul, basePointDet]
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The signed volume of a small straight simplex through its steps. -/
theorem straightVolume_stepTuple {ε : ℝ} {d : Fin 3 → Fin 4 → ℝ}
    (h : ∀ k, stepTuple (lorentzPoint default) (ε • d) k ∈ timelike) :
    straightVolume (stepTuple (lorentzPoint default) (ε • d)) =
      2 * ε ^ 3 * basePointDet d * gramVolume
          (formGram (stepTuple (lorentzPoint default) (ε • d))) := by
  rw [straightVolume_eq_det_mul fun k => isConeForm_of_timelike (h k), det_stepTuple_smul]
  ring

/-- The Gram function of small simplices is near its value at the point. -/
theorem exists_gramVolume_near {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ e : Fin 3 → Fin 4 → ℝ, ‖e‖ < δ → (∀ k, stepTuple (lorentzPoint default) e k ∈
        timelike) ∧
      |gramVolume (formGram (stepTuple (lorentzPoint default) e)) -
        gramVolume (formGram fun _ : Fin 4 => (lorentzPoint default))| < η := by
  have h0 : stepTuple (lorentzPoint default) (0 : Fin 3 → Fin 4 → ℝ) = fun _ =>
      (lorentzPoint default) := by
    funext k; fin_cases k <;> simp [stepTuple]
  have hgram : Continuous formGram :=
    continuous_matrix fun k l => by simp [formGram, formInner]; fun_prop
  have hpos : ∀ k l : Fin 4, 0 < formGram (fun _ : Fin 4 => (lorentzPoint default)) k l :=
      fun _ _ =>
    formInner_pos (lorentzPoint_timelike _) (isConeForm_of_timelike (lorentzPoint_timelike _))
  have hg : ContinuousAt (fun e : Fin 3 →
      (Fin 4 → ℝ) => gramVolume (formGram (stepTuple (lorentzPoint default) e))) 0 :=
    ContinuousAt.comp (g := gramVolume) (f := fun e =>
        formGram (stepTuple (lorentzPoint default) e))
      (by simp only [h0]; exact continuousAt_gramVolume hpos)
      (hgram.comp (continuous_stepTuple (lorentzPoint default))).continuousAt
  have ht : ∀ᶠ e in 𝓝 (0 : Fin 3 → Fin 4 → ℝ), ∀ k,
      stepTuple (lorentzPoint default) e k ∈ timelike :=
    eventually_all.2 fun k =>
        ((continuous_apply k).comp (continuous_stepTuple (lorentzPoint default))).tendsto 0
      (isOpen_timelike.mem_nhds (by simp [h0, lorentzPoint_timelike]))
  have he := hg.tendsto.eventually (Metric.ball_mem_nhds _ hη)
  simp only [h0] at he
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (ht.and he)
  exact ⟨δ, hδ, fun e he => by
    obtain ⟨h1, h2⟩ := hb (by rwa [dist_zero_right])
    exact ⟨h1, by simpa [Real.dist_eq] using h2⟩⟩

/-- The images of the vertices of a small path are those of a path with controlled steps. -/
theorem exists_steps {W : (Fin 4 → ℝ) → Fin 4 → ℝ} {ρ L M ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hεM : 4
    * ε * M < ρ)
    (hL : ∀ x ∈ Metric.ball (lorentzPoint default) ρ, DifferentiableAt ℝ W x ∧ ‖fderiv ℝ W x‖ ≤ L)
    (hW : W (lorentzPoint default) = (lorentzPoint default)) {u : Fin 3 → Fin 4 → ℝ} (hu : ‖u‖ ≤
        M) :
    ∃ d : Fin 3 → Fin 4 → ℝ, (fun k => W (stepTuple (lorentzPoint default) (ε • u) k)) =
        stepTuple (lorentzPoint default) (ε • d) ∧
      ‖d‖ ≤ L * M ∧ (∀ k, ‖stepTuple (lorentzPoint default) (ε • u) k - (lorentzPoint default)‖ ≤
          3 * ε * M) ∧
      ∀ j : Fin 3, d j = ε⁻¹ •
        (W (stepTuple (lorentzPoint default) (ε • u) j.succ) - W
            (stepTuple (lorentzPoint default) (ε • u) j.castSucc)) := by
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (lorentzPoint default) (Metric.mem_ball_self hρ)).2
  set x := stepTuple (lorentzPoint default) (ε • u)
  have hs : ∀ j, ‖ε • u j‖ ≤ ε * M := fun j => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm u j).trans hu) hε.le
  have hx : ∀ k, ‖x k - (lorentzPoint default)‖ ≤ 3 * ε * M := fun k => by
    have h01 : ‖ε • u 0 + ε • u 1‖ ≤ 2 * (ε * M) :=
      (norm_add_le _ _).trans (by linarith [hs 0, hs 1])
    have h012 : ‖ε • u 0 + ε • u 1 + ε • u 2‖ ≤ 3 * (ε * M) :=
      (norm_add_le _ _).trans (by linarith [hs 2])
    have := mul_nonneg hε.le hM
    fin_cases k <;> simp [x, stepTuple]
    · linarith
    · linarith [hs 0]
    · calc _ = ‖ε • u 0 + ε • u 1‖ := by congr 1; abel
        _ ≤ _ := by linarith
    · calc _ = ‖ε • u 0 + ε • u 1 + ε • u 2‖ := by congr 1; abel
        _ ≤ _ := by linarith
  have hball : ∀ k, x k ∈ Metric.ball (lorentzPoint default) ρ := fun k => by
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [hx k, mul_nonneg hε.le hM]
  refine ⟨fun j => ε⁻¹ • (W (x j.succ) - W (x j.castSucc)), ?_, ?_, hx, fun j => rfl⟩
  · funext k
    have hx0 : W (x 0) = (lorentzPoint default) := by
        rw [show x 0 = (lorentzPoint default) from rfl, hW]
    fin_cases k <;> simp [stepTuple, smul_smul, mul_inv_cancel₀ hε.ne', hx0]
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL0 hM)).2 fun j => ?_
    have h := (convex_ball (lorentzPoint default) ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hL y hy).1)
      (fun y hy => (hL y hy).2) (hball j.castSucc) (hball j.succ)
    have hd : x j.succ - x j.castSucc = ε • u j := by
      fin_cases j <;> simp [x, stepTuple]
    rw [hd] at h
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_le_iff₀ hε]
    nlinarith [hs j]

/-- Images of small simplices have small volume, uniformly. -/
theorem exists_abs_straightVolume_comp_le {ρ L M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hL0 : 0 ≤ L) :
    ∃ ε₀ > (0 : ℝ), ∃ C : ℝ, ∀ W : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ x ∈ Metric.ball (lorentzPoint default) ρ, DifferentiableAt ℝ W x ∧ ‖fderiv ℝ W x‖ ≤ L) →
          W (lorentzPoint default) = (lorentzPoint default) →
      ∀ u : Fin 3 → Fin 4 → ℝ, ‖u‖ ≤ M → ∀ ε ∈ Ioo 0 ε₀,
        |straightVolume (fun k => W (stepTuple (lorentzPoint default) (ε • u) k))| ≤ C * ε ^ 3 := by
  obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near one_pos
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Fin 3 → Fin 4 → ℝ) (L *
      M)).exists_bound_of_continuousOn
    continuous_basePointDet.continuousOn
  set g := gramVolume (formGram fun _ : Fin 4 => (lorentzPoint default))
  refine ⟨min (ρ / (4 * M + 1)) (δ / (L * M + 1)), lt_min (by positivity) (by positivity),
    2 * A * (|g| + 1), fun W hW hWo u hu ε hε => ?_⟩
  have h1 := (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_left _ _))
  have h2 := (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_right _ _))
  obtain ⟨d, hd, hdM, -, -⟩ := exists_steps hρ hε.1 (by nlinarith [hε.1]) hW hWo hu
  obtain ⟨hmem, hg⟩ := hnear (ε • d) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
    nlinarith [mul_le_mul_of_nonneg_left hdM hε.1.le, hε.1])
  rw [hd, straightVolume_stepTuple hmem, abs_mul, abs_mul, abs_mul, abs_two,
    abs_of_pos (pow_pos hε.1 3)]
  have hA' := hA d (mem_closedBall_zero_iff.2 hdM)
  rw [Real.norm_eq_abs] at hA'
  have hgg : |gramVolume (formGram (stepTuple (lorentzPoint default) (ε • d)))| ≤ |g| + 1 := by
    have := abs_sub_abs_le_abs_sub
        (gramVolume (formGram (stepTuple (lorentzPoint default) (ε • d)))) g
    linarith
  calc 2 * ε ^ 3 * |basePointDet d| *
        |gramVolume (formGram (stepTuple (lorentzPoint default) (ε • d)))|
      ≤ 2 * ε ^ 3 * A * (|g| + 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hA' ?_) hgg (abs_nonneg _) ?_
        · have := hε.1; positivity
        · have := hε.1; have := (abs_nonneg _).trans hA'; positivity
    _ = _ := by ring

/-- To first order the image of a small simplex has its volume times the determinant. -/
theorem tendsto_straightVolume_comp_sub {W : (Fin 4 → ℝ) → Fin 4 → ℝ} {ρ L M : ℝ} (hρ : 0 < ρ)
    (hL : ∀ x ∈ Metric.ball (lorentzPoint default) ρ, DifferentiableAt ℝ W x ∧ ‖fderiv ℝ W x‖ ≤ L)
    (hW : W (lorentzPoint default) = (lorentzPoint default)) (hWd : fderiv ℝ W (lorentzPoint
        default) (lorentzPoint default) = (lorentzPoint default)) {u : ℕ → Fin 3 → Fin 4 → ℝ} (hu :
            ∀ n, ‖u n‖ ≤ M)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n =>
        (straightVolume (fun k => W (stepTuple (lorentzPoint default) (ε n • u n) k)) -
      (fderiv ℝ W (lorentzPoint default)).det * straightVolume
          (stepTuple (lorentzPoint default) (ε n • u n))) / ε n ^ 3)
      atTop (𝓝 0) := by
  set D := fderiv ℝ W (lorentzPoint default)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu 0)
  have hev : ∀ᶠ n in atTop, 4 * ε n * M < ρ := by
    have h : Tendsto (fun n => 4 * ε n * M) atTop (𝓝 0) := by
      simpa using (hε0.const_mul 4).mul_const M
    exact h.eventually (Iio_mem_nhds hρ)
  choose! d hd hdM hdx hdj using fun n (h : 4 * ε n * M < ρ) =>
      exists_steps hρ (hε n) h hL hW (hu n)
  -- the steps of the image are near the images of the steps
  have hdiff : Tendsto (fun n => d n - fun j => D (u n j)) atTop (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro η hη
    have hο := ((hL (lorentzPoint default) (Metric.mem_ball_self hρ)).1.hasFDerivAt).isLittleO.def
      (show (0 : ℝ) < η / (7 * M + 1) by positivity)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hο
    have hr2 : ∀ᶠ n in atTop, 3 * ε n * M < r := by
      have h : Tendsto (fun n => 3 * ε n * M) atTop (𝓝 0) := by
        simpa using (hε0.const_mul 3).mul_const M
      exact h.eventually (Iio_mem_nhds hr)
    filter_upwards [hev, hr2] with n hn hn2
    refine (pi_norm_lt_iff hη).2 fun j => ?_
    set x := stepTuple (lorentzPoint default) (ε n • u n)
    have hb : ∀ k, ‖W (x k) - (lorentzPoint default) - D (x k - (lorentzPoint default))‖ ≤ η / (7 *
        M + 1) * (3 * ε n * M) := fun k => by
      have := hr' (y := x k) (by rw [dist_eq_norm]; exact (hdx n hn k).trans_lt hn2)
      rw [hW] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hdx n hn k) (by positivity))
    have hstep : x j.succ - x j.castSucc = ε n • u n j := by
      fin_cases j <;> simp [x, stepTuple]
    have e : d n j - D (u n j) =
        (ε n)⁻¹ • ((W (x j.succ) - (lorentzPoint default) - D (x j.succ - (lorentzPoint default))) -
        (W (x j.castSucc) - (lorentzPoint default) - D (x j.castSucc - (lorentzPoint default)))) :=
            by
      rw [hdj n hn j, show D (u n j) = (ε n)⁻¹ • D (x j.succ - x j.castSucc) by
        rw [hstep, map_smul, smul_smul, inv_mul_cancel₀ (hε n).ne', one_smul], ← smul_sub]
      congr 1
      simp only [map_sub]
      abel
    rw [Pi.sub_apply, e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hε n),
      inv_mul_lt_iff₀ (hε n)]
    refine (norm_sub_le _ _).trans_lt ((add_le_add (hb _) (hb _)).trans_lt ?_)
    calc η / (7 * M + 1) * (3 * ε n * M) + η / (7 * M + 1) * (3 * ε n * M) =
        η * (6 * M / (7 * M + 1)) * ε n := by ring
      _ < η * 1 * ε n := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hη) (hε n)
          rw [div_lt_one (by positivity)]
          linarith
      _ = ε n * η := by ring
  have hdet : ∀ v : Fin 3 → Fin 4 → ℝ, basePointDet (fun j => D (v j)) = D.det * basePointDet v :=
      by
    intro v
    have h : Matrix.of (Fin.cons (lorentzPoint default) fun j => D (v j) : Fin 4 → Fin 4 → ℝ) =
        Matrix.of (Fin.cons (lorentzPoint default) v : Fin 4 → Fin 4 → ℝ) *
            (LinearMap.toMatrix' (D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)))ᵀ := by
      ext k l
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply, Matrix.transpose_apply]
      have hk : ∀ z : (Fin 4 → ℝ), ∑ j, z j * LinearMap.toMatrix' (D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 →
          ℝ)) l j = D z l := fun z =>
          by
        rw [show D z = (LinearMap.toMatrix' (D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))) *ᵥ z from
          (LinearMap.toMatrix'_mulVec _ _).symm]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.cons_zero]
        rw [hk, hWd]
      · simp only [Fin.cons_succ]
        rw [hk]
    rw [basePointDet, h, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix',
        basePointDet,
      ContinuousLinearMap.det]
    ring
  set g := gramVolume (formGram fun _ : Fin 4 => (lorentzPoint default))
  have hgram : ∀ e : ℕ → Fin 3 → Fin 4 → ℝ, Tendsto e atTop (𝓝 0) →
      Tendsto (fun n => gramVolume (formGram (stepTuple (lorentzPoint default) (e n)))) atTop
          (𝓝 g) := by
    intro e he
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near hη
    filter_upwards [(NormedAddGroup.tendsto_nhds_zero.1 he) δ hδ] with n hn
    exact (hnear _ hn).2
  have hsmall : ∀ {v : ℕ → Fin 3 → Fin 4 → ℝ} {R : ℝ}, (∀ᶠ n in atTop, ‖v n‖ ≤ R) →
      Tendsto (fun n => ε n • v n) atTop (𝓝 0) := fun {v R} hv =>
    squeeze_zero_norm' (a := fun n => ε n * R) (hv.mono fun n hn => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε n)]
      exact mul_le_mul_of_nonneg_left hn (hε n).le) (by simpa using hε0.mul_const R)
  have hd0 := hsmall (hev.mono fun n hn => hdM n hn)
  have hu0 := hsmall (Eventually.of_forall hu)
  have hb : Tendsto (fun n => basePointDet (d n) - basePointDet (fun j => D (u n j))) atTop (𝓝 0) :=
      by
    rw [Metric.tendsto_nhds]
    intro η hη
    have huc := ((isCompact_closedBall (0 : Fin 3 → Fin 4 → ℝ) (L * M + ‖D‖ *
        M)).uniformContinuousOn_of_continuous
      continuous_basePointDet.continuousOn)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
    filter_upwards [(NormedAddGroup.tendsto_nhds_zero.1 hdiff) δ hδ, hev] with n hn hn'
    have hDu : ‖fun j => D (u n j)‖ ≤ ‖D‖ * M :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (D.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u n) j).trans (hu n)) (norm_nonneg _))
    have hL0 : 0 ≤ L * M := (norm_nonneg _).trans (hdM n hn')
    rw [Real.dist_eq, sub_zero]
    exact hδ' _ (mem_closedBall_zero_iff.2 ((hdM n hn').trans (by nlinarith [norm_nonneg D])))
      _ (mem_closedBall_zero_iff.2 (hDu.trans (le_add_of_nonneg_left hL0)))
      (by rwa [dist_eq_norm])
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Fin 3 → Fin 4 → ℝ) M).exists_bound_of_continuousOn
    continuous_basePointDet.continuousOn
  have hmem : ∀ e : ℕ → Fin 3 → Fin 4 → ℝ, Tendsto e atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∀ k, stepTuple (lorentzPoint default) (e n) k ∈ timelike := fun e he => by
    obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near one_pos
    filter_upwards [(NormedAddGroup.tendsto_nhds_zero.1 he) δ hδ] with n hn
    exact (hnear _ hn).1
  have hmain : Tendsto (fun n => 2 * (basePointDet (d n) - basePointDet (fun j => D (u n j))) *
      gramVolume (formGram (stepTuple (lorentzPoint default) (ε n • d n))) + 2 * D.det *
          basePointDet (u n) *
      (gramVolume (formGram (stepTuple (lorentzPoint default) (ε n • d n))) -
        gramVolume (formGram (stepTuple (lorentzPoint default) (ε n • u n))))) atTop (𝓝 0) := by
    have h1 := ((hb.const_mul 2).mul (hgram _ hd0))
    have h2 : Tendsto (fun n => 2 * D.det * basePointDet (u n) *
        (gramVolume (formGram (stepTuple (lorentzPoint default) (ε n • d n))) -
          gramVolume (formGram (stepTuple (lorentzPoint default) (ε n • u n))))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (by simpa using ((hgram _ hd0).sub (hgram _ hu0)).norm.const_mul (2 * |D.det| * A))
      rw [norm_mul, norm_mul, norm_mul, Real.norm_two, Real.norm_eq_abs D.det]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hA _ (mem_closedBall_zero_iff.2 (hu n))) (by positivity)) (norm_nonneg _)
    simpa using h1.add h2
  refine hmain.congr' ?_
  filter_upwards [hev, hmem _ hd0, hmem _ hu0] with n hn h1 h2
  rw [hd n hn, straightVolume_stepTuple h1, straightVolume_stepTuple h2, hdet]
  have := (hε n).ne'
  field_simp
  ring

/-- The Gram function at the point is positive. -/
theorem gramVolume_basePoint_pos : 0 < gramVolume (formGram fun _ : Fin 4 => (lorentzPoint
    default)) := by
  set B := formGram fun _ : Fin 4 => (lorentzPoint default)
  have hB : ∀ k l, B k l = 1 := fun k l => by simp [B, formGram, formInner_lorentzPoint]
  have hopen : IsOpen (gramBody B) := by
    refine IsOpen.inter ?_ (isOpen_lt
      (f := fun s : (Fin 4 → ℝ) => ∑ k, ∑ l, s k * s l * B k l) (g := fun _ => (1 : ℝ)) (by
          fun_prop)
      continuous_const)
    show IsOpen {s : (Fin 4 → ℝ) | ∀ k, 0 < s k}
    rw [show {s : (Fin 4 → ℝ) | ∀ k, 0 < s k} = ⋂ k, {s | 0 < s k} by ext; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  refine ENNReal.toReal_pos (hopen.measure_pos MeasureTheory.volume ⟨fun _ => 8⁻¹, ?_⟩).ne' ?_
  · exact ⟨fun _ => by norm_num, by simp [hB]; norm_num⟩
  · exact (((isCompact_univ_pi fun k => isCompact_Icc).measure_lt_top).trans_le'
      (MeasureTheory.measure_mono
      (gramBody_subset (fun k l => by simp [hB]) fun k => by simp [hB]))).ne

/-- Some straight simplex has signed volume. -/
theorem exists_straightVolume_ne_zero :
    ∃ w : Fin 4 → Fin 4 → ℝ, (∀ k, w k ∈ timelike) ∧ straightVolume w ≠ 0 := by
  obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near gramVolume_basePoint_pos
  set d : Fin 3 → Fin 4 → ℝ := fun j => Pi.single j.succ 1
  set ε := δ / (‖d‖ + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨hmem, hg⟩ := hnear (ε • d) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg d])
  refine ⟨_, hmem, ?_⟩
  have hd : basePointDet d = 1 := by
    rw [basePointDet, show (Fin.cons (lorentzPoint default) d : Fin 4 → Fin 4 → ℝ) =
        ![(lorentzPoint default), d 0, d 1, d 2] by
      funext k; fin_cases k <;> rfl]
    simp [d, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      lorentzPoint_eq, default, Pi.single_apply]
  have hg' : 0 < gramVolume (formGram (stepTuple (lorentzPoint default) (ε • d))) := by
    linarith [(abs_lt.1 hg).1]
  rw [straightVolume_stepTuple hmem, hd]
  positivity

end Canon.UpperHalfSpace3

end
