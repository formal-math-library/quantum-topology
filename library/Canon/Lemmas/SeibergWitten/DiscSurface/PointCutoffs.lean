/-
Cut-off functions at points of the plane against Cauchy-Riemann equations.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.WeightedCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneCutoff

/-!
# Cut-off functions at points of the plane

Finitely many points of the plane have cut-off functions `θ` near them such that the means of
`‖dθ‖² ‖a‖²` and of `(1 - θ)² ‖a‖²` are small against the mean of `‖a‖² + ‖D a‖²` near the points,
for all functions `a`, where `D` is the Cauchy-Riemann operator.

## Main result

* `SeibergWitten.DiscSurface.exists_cutoff_forall_integral_le`
-/

open Complex Filter FloerAnalysis MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

variable {d : ℕ}

/-- The derivatives of the components of a function. -/
private theorem fderiv_component {a : ℂ → EuclideanSpace ℂ (Fin d)} (ha : ContDiff ℝ ∞ a)
    (i : Fin d) (z v : ℂ) : fderiv ℝ (fun z => a z i) z v = fderiv ℝ a z v i :=
  congrArg (· v) (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℂ) i).hasFDerivAt.comp z
    (ha.differentiable (by simp) z).hasFDerivAt).fderiv)

/-- The derivatives of a function with support in a small ball are bounded by the Cauchy-Riemann
operator. -/
private theorem exists_integral_fderiv_le (q : ℂ) : ∃ K > 0, ∃ ρ > 0,
    ∀ a : ℂ → EuclideanSpace ℂ (Fin d), IsPlaneTest (ball q ρ) a →
      ∫ z, (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2) ≤
        K * ∫ z, ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2 := by
  obtain ⟨K, hK, ρ, hρ, -, h⟩ := exists_integral_norm_sq_fderiv_le isOpen_univ
    (A := fun _ => (-I) • .id ℝ ℂ) (B := fun _ => .id ℝ ℂ) (C := fun _ => 0) continuousOn_const
    continuousOn_const continuousOn_const (mem_univ q) fun x y hxy => by
      have h1 : (y - x * I : ℂ) ≠ 0 := fun h => hxy (by
        have h1 := congrArg re h
        have h2 := congrArg im h
        simp at h1 h2
        rw [h1, h2]
        rfl)
      refine (injective_iff_map_eq_zero _).2 fun b hb => (mul_eq_zero.1 ?_).resolve_left h1
      rw [← hb]
      simp
      ring
  refine ⟨K, hK, ρ, hρ, fun a ha => ?_⟩
  have hd (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ a z v :=
    (ha.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hc (v : ℂ) : HasCompactSupport fun z => fderiv ℝ a z v :=
    ha.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v
  have hi {f : ℂ → EuclideanSpace ℂ (Fin d)} (hf : Continuous f) (hfc : HasCompactSupport f)
      (i : Fin d) : Integrable fun z => ‖f z i‖ ^ 2 :=
    integrable_norm_sq ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℂ) i).continuous.comp hf)
      (hfc.comp_left (g := fun v : EuclideanSpace ℂ (Fin d) => v i) rfl)
  have h1 (i : Fin d) : ∫ z, (‖fderiv ℝ a z 1 i‖ ^ 2 + ‖fderiv ℝ a z I i‖ ^ 2) ≤
      K * ∫ z, ‖(fderiv ℝ a z I - I • fderiv ℝ a z 1) i‖ ^ 2 := by
    have h0 : tsupport (fun z => a z i) ⊆ tsupport a :=
      closure_mono fun z hz h0 => hz (by simp [h0])
    have h2 := h (fun z => a z i)
      ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℂ) i).contDiff.comp ha.contDiff,
        ha.hasCompactSupport.comp_left (g := fun v : EuclideanSpace ℂ (Fin d) => v i) rfl,
        h0.trans ha.tsupport_subset⟩
    simp only [fderiv_component ha.contDiff, planeOperator] at h2
    refine h2.trans_eq ?_
    simp [sub_eq_neg_add]
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => (hi (hd 1).continuous (hc 1) i).fun_add
    (hi (hd I).continuous (hc I) i), integral_finsetSum _ fun i _ => hi
      (f := fun z => fderiv ℝ a z I - I • fderiv ℝ a z 1)
      ((hd I).continuous.sub ((hd 1).continuous.const_smul I)) ((hc I).sub ((hc 1).smul_left
        (f := fun _ => I))) i, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h1 i

/-- The squares of continuous functions are integrable on balls. -/
private theorem integrableOn_norm_sq {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Continuous f) (q : ℂ) (r : ℝ) : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball q r) :=
  ((hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall q r)).mono_set
    ball_subset_closedBall

/-- The derivatives of a function in a small ball are bounded by the function and the
Cauchy-Riemann operator in a larger one. -/
private theorem exists_setIntegral_fderiv_le (q : ℂ) {s : ℝ} (hs : 0 < s) : ∃ K > 0, ∃ ρ > 0,
    ρ ≤ s ∧ ∀ a : ℂ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ a →
      ∫ z in ball q (ρ / 2), (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2) ≤
        K * ∫ z in ball q ρ, (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2) := by
  obtain ⟨K, hK, ρ₀, hρ₀, h⟩ := exists_integral_fderiv_le (d := d) q
  obtain ⟨ρ, hρ, hρs, hρρ⟩ : ∃ ρ > 0, ρ ≤ s ∧ ρ ≤ ρ₀ :=
    ⟨min s ρ₀, lt_min hs hρ₀, min_le_left _ _, min_le_right _ _⟩
  let ψ : ContDiffBump q := ⟨ρ / 2, 3 / 4 * ρ, by positivity, by linarith⟩
  obtain ⟨M, hM⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (ψ.contDiff.continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨K * (2 + 8 * M ^ 2), by positivity, ρ, hρ, hρs, fun a ha => ?_⟩
  have hw : IsPlaneTest (ball q ρ) fun z => ψ z • a z :=
    ⟨ψ.contDiff.smul ha, ψ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans <|
      ψ.tsupport_eq.trans_subset (closedBall_subset_ball (show 3 / 4 * ρ < ρ by linarith))⟩
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hdw (v : ℂ) : Continuous fun z => fderiv ℝ (fun z => ψ z • a z) z v :=
    ((hw.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have h1 (z v : ℂ) : fderiv ℝ (fun z => ψ z • a z) z v =
      ψ z • fderiv ℝ a z v + fderiv ℝ ψ z v • a z := by
    rw [fderiv_fun_smul (ψ.contDiff.differentiable one_ne_zero z) (ha.differentiable (by simp) z)]
    rfl
  have h2 := h _ (hw.mono (ball_subset_ball hρρ))
  have hE : Continuous fun z => fderiv ℝ a z I - I • fderiv ℝ a z 1 :=
    (hd I).sub ((hd 1).const_smul I)
  have h3 (z : ℂ) (hz : z ∈ ball q (ρ / 2)) (v : ℂ) :
      fderiv ℝ (fun z => ψ z • a z) z v = fderiv ℝ a z v := by
    have h3 := ψ.eventuallyEq_one_of_mem_ball hz
    rw [h1, h3.eq_of_nhds, h3.fderiv_eq]
    simp
  have h4 (z : ℂ) :
      ‖fderiv ℝ (fun z => ψ z • a z) z I - I • fderiv ℝ (fun z => ψ z • a z) z 1‖ ^ 2 ≤
      (ball q ρ).indicator (fun z => (2 + 8 * M ^ 2) *
        (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2)) z := by
    by_cases hz : z ∈ ball q ρ
    · have h4 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ ψ z v • a z‖ ≤ M * ‖a z‖ := by
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right (((fderiv ℝ ψ z).le_opNorm v).trans ?_) (norm_nonneg _)
        rw [hv, mul_one]
        exact hM z
      have h5 : fderiv ℝ (fun z => ψ z • a z) z I - I • fderiv ℝ (fun z => ψ z • a z) z 1 =
          ψ z • (fderiv ℝ a z I - I • fderiv ℝ a z 1) +
            (fderiv ℝ ψ z I • a z - I • (fderiv ℝ ψ z 1 • a z)) := by
        rw [h1, h1, smul_add, smul_sub, smul_comm I (ψ z)]
        abel
      have h6 : ‖ψ z • (fderiv ℝ a z I - I • fderiv ℝ a z 1)‖ ≤
          ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ := by
        rw [norm_smul, Real.norm_of_nonneg ψ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) ψ.le_one
      have h7 : ‖fderiv ℝ ψ z I • a z - I • (fderiv ℝ ψ z 1 • a z)‖ ≤ 2 * (M * ‖a z‖) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul I, norm_I, one_mul]
        linarith [h4 I norm_I, h4 1 norm_one]
      rw [indicator_of_mem hz, h5]
      have h8 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h6 h7)) 2
      have h9 := sq_nonneg ‖a z‖
      have h10 := mul_nonneg (sq_nonneg M) (sq_nonneg ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖)
      nlinarith [sq_nonneg (‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ - 2 * (M * ‖a z‖))]
    · have h5 : fderiv ℝ (fun z => ψ z • a z) z = 0 := image_eq_zero_of_notMem_tsupport
        fun h => hz (hw.tsupport_subset (tsupport_fderiv_subset ℝ h))
      simp [h5, indicator_of_notMem hz]
  have h5 := (Integrable.fun_add (integrableOn_norm_sq ha.continuous q ρ)
    (integrableOn_norm_sq hE q ρ)).const_mul (2 + 8 * M ^ 2)
  have hi (v : ℂ) := integrable_norm_sq (hdw v) (hw.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  calc ∫ z in ball q (ρ / 2), (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2) =
        ∫ z in ball q (ρ / 2), (‖fderiv ℝ (fun z => ψ z • a z) z 1‖ ^ 2 +
          ‖fderiv ℝ (fun z => ψ z • a z) z I‖ ^ 2) :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by simp only [h3 z hz]
    _ ≤ ∫ z, (‖fderiv ℝ (fun z => ψ z • a z) z 1‖ ^ 2 + ‖fderiv ℝ (fun z => ψ z • a z) z I‖ ^ 2) :=
        setIntegral_le_integral ((hi 1).add (hi I)) (.of_forall fun z => by positivity)
    _ ≤ _ := h2
    _ ≤ K * ∫ z, (ball q ρ).indicator (fun z => (2 + 8 * M ^ 2) *
          (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2)) z :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
          ((integrable_indicator_iff measurableSet_ball).2 h5) (.of_forall h4)) hK.le
    _ = _ := by rw [integral_indicator measurableSet_ball, integral_const_mul, mul_assoc]

/-- The norm of a derivative. -/
private theorem norm_fderiv_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun p => f (equivRealProdCLM.symm p)) (equivRealProdCLM z)‖ ^ 2 ≤
      2 * (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2) := by
  have h1 : HasFDerivAt (fun p => f (equivRealProdCLM.symm p))
      ((fderiv ℝ f z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (equivRealProdCLM z) := by
    refine HasFDerivAt.comp _ ?_ equivRealProdCLM.symm.hasFDerivAt
    rw [equivRealProdCLM.symm_apply_apply]
    exact hf.hasFDerivAt
  have h2 : ‖fderiv ℝ (fun p => f (equivRealProdCLM.symm p)) (equivRealProdCLM z)‖ ≤
      ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ := by
    rw [h1.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    have h2 : (equivRealProdCLM.symm p : ℂ) = p.1 • (1 : ℂ) + p.2 • I := by
      rw [equivRealProdCLM_symm_apply]
      simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h2, map_add, map_smul,
      map_smul, add_mul, mul_comm _ ‖p‖, mul_comm _ ‖p‖]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · exact mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  linarith [sq_nonneg (‖fderiv ℝ f z 1‖ - ‖fderiv ℝ f z I‖)]

/-- **One point.** -/
private theorem exists_one (q : ℂ) {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝 q, θ z = 0) ∧
      (∀ z ∉ ball q s, θ z = 1) ∧ ∀ a : ℂ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ a →
        ∫ z, (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 ≤
          η * ∫ z in ball q s, (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2) := by
  obtain ⟨K, hK, ρ, hρ, hρs, h1⟩ := exists_setIntegral_fderiv_le (d := d) q hs
  obtain ⟨r, hr, hr1, hrρ, hrK⟩ : ∃ r > 0, r ≤ 1 / 9 ∧ r ≤ ρ / 6 ∧ 144 * r ^ 2 * K ≤ η := by
    have h2 : Tendsto (fun r : ℝ => 144 * r ^ 2 * K) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 (min (1 / 9) (ρ / 6)) :=
      Ioc_mem_nhdsGT (by positivity)
    obtain ⟨r, h4, h5, h6⟩ := (((h2.mono_left nhdsWithin_le_nhds).eventually_le_const hη).and
      h3).exists
    exact ⟨r, h5, h6.trans (min_le_left _ _), h6.trans (min_le_right _ _), h4⟩
  set η' := η / (4 * (1 + 2 * K)) with hη'
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ := GenericCurves.exists_cutoff_forall_integral_le
    (F := EuclideanSpace ℂ (Fin d)) (finite_singleton (equivRealProdCLM q)) hr
      (by positivity : 0 < η')
  rw [thickening_singleton] at t4 t5
  -- the ball of the coordinates
  let B : Set ℂ := equivRealProdCLM ⁻¹' ball (equivRealProdCLM q) r
  have hB : closure B ⊆ ball q (3 * r) := by
    refine (closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage equivRealProdCLM.continuous)).trans fun z hz => ?_
    have h2 : ‖equivRealProdCLM (z - q)‖ ≤ r := by
      rw [map_sub]
      exact mem_closedBall_iff_norm.1 hz
    have h3 : |(z - q).re| ≤ r := (norm_fst_le (equivRealProdCLM (z - q))).trans h2
    have h4 : |(z - q).im| ≤ r := (norm_snd_le (equivRealProdCLM (z - q))).trans h2
    rw [mem_ball_iff_norm]
    linarith [norm_le_abs_re_add_abs_im (z - q)]
  have hBρ : ball q (3 * r) ⊆ ball q (ρ / 2) := ball_subset_ball (by linarith)
  let Θ (z : ℂ) : ℝ := θ (equivRealProdCLM z)
  have hΘ : ContDiff ℝ ∞ Θ := t1.comp equivRealProdCLM.contDiff
  have hΘ1 (z : ℂ) (hz : z ∉ B) : Θ z = 1 := t4 _ hz
  have hρB : ball q (3 * r) ⊆ ball q s := hBρ.trans (ball_subset_ball (by linarith))
  refine ⟨Θ, hΘ, fun z => t2 _, equivRealProdCLM.continuous.continuousAt.eventually (t3 _ rfl),
    fun z hz => hΘ1 z fun h => hz (hρB (hB (subset_closure h))), fun a ha => ?_⟩
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hE : Continuous fun z => fderiv ℝ a z I - I • fderiv ℝ a z 1 :=
    (hd I).sub ((hd 1).const_smul I)
  have hJ (r : ℝ) : IntegrableOn
      (fun z => ‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2) (ball q r) :=
    Integrable.fun_add (integrableOn_norm_sq ha.continuous q r) (integrableOn_norm_sq hE q r)
  have hG (r : ℝ) :
      IntegrableOn (fun z => ‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2) (ball q r) :=
    Integrable.fun_add (integrableOn_norm_sq (hd 1) q r) (integrableOn_norm_sq (hd I) q r)
  have hm {f : ℂ → ℝ} {r r' : ℝ} (hf : IntegrableOn f (ball q r')) (hf0 : ∀ z, 0 ≤ f z)
      (h : r ≤ r') : ∫ z in ball q r, f z ≤ ∫ z in ball q r', f z :=
    setIntegral_mono_set hf (.of_forall hf0) (ball_subset_ball h).eventuallyLE
  set J := ∫ z in ball q s, (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2)
  set G := ∫ z in ball q (3 * r), (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2)
  have hGJ : G ≤ K * J := (hm (hG _) (fun z => by positivity) (by linarith)).trans
    ((h1 a ha).trans (mul_le_mul_of_nonneg_left (hm (hJ _) (fun z => by positivity) hρs) hK.le))
  have hSJ : ∫ z in ball q (3 * r), ‖a z‖ ^ 2 ≤ J :=
    (setIntegral_mono (integrableOn_norm_sq ha.continuous q _) (hJ _) fun z =>
      le_add_of_nonneg_right (sq_nonneg _)).trans (hm (hJ _) (fun z => by positivity) (by linarith))
  have hG0 : 0 ≤ G := integral_nonneg fun z => by positivity
  -- the derivative of the cut-off function
  have hΘd : Continuous (fderiv ℝ Θ) := hΘ.continuous_fderiv (by simp)
  have hΘ0 (z : ℂ) (hz : z ∉ closure B) : fderiv ℝ Θ z = 0 := by
    have h2 : Θ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with w hw
      exact hΘ1 w fun h => hw (subset_closure h)
    rw [h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have hΘe (z : ℂ) : fderiv ℝ Θ z =
      (fderiv ℝ θ (equivRealProdCLM z)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    equivRealProdCLM.comp_right_fderiv
  have hi {f : ℂ → ℝ} (hf : Continuous f) (hf0 : ∀ z, fderiv ℝ Θ z = 0 → f z = 0) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.intro ((isCompact_closedBall q (3 * r)).of_isClosed_subset
      isClosed_closure (hB.trans ball_subset_closedBall)) fun z hz => hf0 z (hΘ0 z hz))
  have hA : Integrable fun z => ‖fderiv ℝ Θ z‖ ^ 2 * ‖a z‖ ^ 2 :=
    hi ((hΘd.norm.pow 2).mul (ha.continuous.norm.pow 2)) fun z hz => by simp [hz]
  have hA' : ∫ z, ‖fderiv ℝ Θ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ η' * (J + 2 * G) := by
    have hθd := t1.continuous_fderiv (by simp)
    have h2 := t5 (fun p => a (equivRealProdCLM.symm p))
      ((ha.comp equivRealProdCLM.symm.contDiff).of_le (by simp))
    rw [← volume_preserving_equiv_real_prod.integral_comp
      measurableEquivRealProd.measurableEmbedding,
      ← volume_preserving_equiv_real_prod.setIntegral_preimage_emb
        measurableEquivRealProd.measurableEmbedding] at h2
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
      (hi (f := fun z => ‖fderiv ℝ θ (equivRealProdCLM z)‖ ^ 2 * ‖a z‖ ^ 2) ?_ fun z hz => ?_)
        (.of_forall fun z => ?_)).trans (h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · exact ((hθd.comp equivRealProdCLM.continuous).norm.pow 2).mul (ha.continuous.norm.pow 2)
    · have h3 : fderiv ℝ θ (equivRealProdCLM z) = 0 := ContinuousLinearMap.ext fun p => by
        simpa using (congrArg (· (equivRealProdCLM.symm p)) ((hΘe z).symm.trans hz))
      rw [h3, norm_zero, zero_pow two_ne_zero, zero_mul]
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
      rw [hΘe]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      exact ((fderiv ℝ θ (equivRealProdCLM z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (equivRealProd_apply_le v) (norm_nonneg _))
    · have h3 : IntegrableOn
          (fun z => ‖a z‖ ^ 2 + 2 * (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2))
          (ball q (3 * r)) :=
        Integrable.fun_add (integrableOn_norm_sq ha.continuous q _) ((hG _).const_mul 2)
      calc _ ≤ ∫ z in B, (‖a z‖ ^ 2 + 2 * (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2)) := ?_
        _ ≤ ∫ z in ball q (3 * r),
            (‖a z‖ ^ 2 + 2 * (‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2)) :=
          setIntegral_mono_set h3 (.of_forall fun z => by positivity)
            (subset_closure.trans hB).eventuallyLE
        _ = (∫ z in ball q (3 * r), ‖a z‖ ^ 2) + 2 * G := by
          rw [integral_add (integrableOn_norm_sq ha.continuous q _) ((hG _).const_mul 2),
            integral_const_mul]
        _ ≤ _ := add_le_add_left hSJ _
      refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
        (h3.mono_set (subset_closure.trans hB)) (.of_forall fun z => ?_)
      have h4 := norm_fderiv_comp_le (ha.differentiable (by simp) z)
      exact add_le_add (congrArg (‖a ·‖ ^ 2) (equivRealProdCLM.symm_apply_apply z)).le h4
  -- the function near the point
  have hΘs : tsupport (fun z => 1 - Θ z) ⊆ closure B :=
    closure_mono fun z hz => by_contra fun h => hz (sub_eq_zero.2 (hΘ1 z h).symm)
  have hw : IsPlaneTest (ball q (3 * r)) fun z => (1 - Θ z) • a z :=
    ⟨(contDiff_const.sub hΘ).smul ha, .of_support_subset_isCompact
      ((isCompact_closedBall q (3 * r)).of_isClosed_subset isClosed_closure
        (hB.trans ball_subset_closedBall)) ((subset_tsupport _).trans
          ((tsupport_smul_subset_left _ _).trans hΘs)),
      (tsupport_smul_subset_left _ _).trans (hΘs.trans hB)⟩
  have hw' : ∫ z, ‖(1 - Θ z) • a z‖ ^ 2 ≤
      72 * r ^ 2 * (G + ∫ z, ‖fderiv ℝ Θ z‖ ^ 2 * ‖a z‖ ^ 2) := by
    have h3 := (hG (3 * r)).integrable_indicator measurableSet_ball
    refine hw.integral_norm_sq_le.trans ((mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
      (.of_forall fun z => sq_nonneg _) ((h3.add hA).const_mul 2) (.of_forall fun z => ?_))
        (by positivity)).trans_eq ?_)
    · have h4 : fderiv ℝ (fun z => (1 - Θ z) • a z) z 1 =
          (1 - Θ z) • fderiv ℝ a z 1 - fderiv ℝ Θ z 1 • a z := by
        rw [fderiv_fun_smul ((hΘ.differentiable (by simp) z).const_sub 1)
          (ha.differentiable (by simp) z), fderiv_const_sub]
        simp [sub_eq_add_neg]
      have h5 : ‖(1 - Θ z) • fderiv ℝ a z 1‖ ^ 2 ≤ (ball q (3 * r)).indicator
          (fun z => ‖fderiv ℝ a z 1‖ ^ 2 + ‖fderiv ℝ a z I‖ ^ 2) z := by
        by_cases hz : z ∈ B
        · rw [indicator_of_mem (hB (subset_closure hz)), norm_smul, mul_pow, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.2
            ⟨?_, ?_⟩))).trans (le_add_of_nonneg_right (sq_nonneg _)) <;>
          linarith [(t2 (equivRealProdCLM z)).1, (t2 (equivRealProdCLM z)).2]
        · rw [hΘ1 z hz, sub_self, zero_smul, norm_zero, zero_pow two_ne_zero]
          exact indicator_nonneg (fun z _ => by positivity) z
      have h6 : ‖fderiv ℝ Θ z 1 • a z‖ ^ 2 ≤ ‖fderiv ℝ Θ z‖ ^ 2 * ‖a z‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
        simpa using (fderiv ℝ Θ z).le_opNorm 1
      have h7 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((1 - Θ z) • fderiv ℝ a z 1)
        (fderiv ℝ Θ z 1 • a z)) 2
      beta_reduce
      rw [h4, Pi.add_apply]
      linarith [sq_nonneg (‖(1 - Θ z) • fderiv ℝ a z 1‖ - ‖fderiv ℝ Θ z 1 • a z‖)]
    · rw [integral_const_mul, integral_add' h3 hA, integral_indicator measurableSet_ball]
      ring
  have h2 (z : ℂ) : (‖fderiv ℝ Θ z‖ ^ 2 + (1 - Θ z) ^ 2) * ‖a z‖ ^ 2 =
      ‖fderiv ℝ Θ z‖ ^ 2 * ‖a z‖ ^ 2 + ‖(1 - Θ z) • a z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, add_mul]
  simp only [h2]
  rw [integral_add hA (integrable_norm_sq hw.contDiff.continuous hw.hasCompactSupport)]
  set A := ∫ z, ‖fderiv ℝ Θ z‖ ^ 2 * ‖a z‖ ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun z => by positivity
  have hJ0 : 0 ≤ J := integral_nonneg fun z => by positivity
  have h3 : η' * (J + 2 * G) ≤ η / 4 * J := by
    have h3 : η' * (1 + 2 * K) = η / 4 := by
      rw [hη']
      field_simp
    rw [← h3, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 72 * r ^ 2 ≤ 1 := by nlinarith
  have h5 : 72 * r ^ 2 * G ≤ η / 2 * J := by
    have h5 := mul_le_mul_of_nonneg_left hGJ (by positivity : 0 ≤ 72 * r ^ 2)
    have h6 := mul_le_mul_of_nonneg_right hrK hJ0
    linarith
  have h6 := mul_le_mul_of_nonneg_right h4 hA0
  linarith

/-- The mean of a function with the weight of a cut-off function. -/
private theorem integrable_cutoff {Q : Set ℂ} (hQ : Q.Finite) {s : ℝ} {θ : ℂ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h : ∀ z ∉ thickening s Q, θ z = 1) {a : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : ContDiff ℝ ∞ a) :
    Integrable fun z => (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 := by
  refine ((((hθ.continuous_fderiv (by simp)).norm.pow 2).add ((continuous_const.sub
    hθ.continuous).pow 2)).mul (ha.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (.intro (hQ.isCompact.cthickening (r := s)) fun z hz => ?_)
  have h1 : θ =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hz] with w hw
    exact h w fun h' => hw (thickening_subset_cthickening s Q h')
  simp [h1.fderiv_eq, h1.eq_of_nhds]

/-- **Points of the plane have small cut-off functions** `θ`, zero near the points and one at
distances at least `s`: the means of `‖dθ‖² ‖a‖²` and of `(1 - θ)² ‖a‖²` are small against the mean
of `‖a‖²` and of the Cauchy-Riemann operator near the points, for all functions `a`. -/
theorem exists_cutoff_forall_integral_le {Q : Set ℂ} (hQ : Q.Finite) {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧ (∀ q ∈ Q, ∀ᶠ z in 𝓝 q, θ z = 0) ∧
      (∀ z ∉ thickening s Q, θ z = 1) ∧ ∀ a : ℂ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ a →
        ∫ z, (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 ≤
          η * ∫ z in thickening s Q, (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2) := by
  induction Q, hQ using Set.Finite.induction_on generalizing η with
  | empty => exact ⟨fun _ => 1, contDiff_const, fun _ => by simp, by simp, by simp, by simp⟩
  | @insert q Q _ hQ' ih =>
    have hsub : thickening s Q ⊆ thickening s (insert q Q) :=
      thickening_subset_of_subset s (subset_insert q Q)
    have hsub' : ball q s ⊆ thickening s (insert q Q) := ball_subset_thickening (mem_insert q Q) s
    obtain ⟨θ₁, h1, h2, h3, h4, h5⟩ := ih (η := η / 4) (by positivity)
    obtain ⟨θ₂, k1, k2, k3, k4, k5⟩ := exists_one (d := d) q hs (η := η / 4) (by positivity)
    refine ⟨fun z => θ₁ z * θ₂ z, h1.mul k1, fun z => ?_, ?_, fun z hz => ?_, fun a ha => ?_⟩
    · exact ⟨mul_nonneg (h2 z).1 (k2 z).1, mul_le_one₀ (h2 z).2 (k2 z).1 (k2 z).2⟩
    · rintro w (rfl | hw)
      · filter_upwards [k3] with z hz
        rw [hz, mul_zero]
      · filter_upwards [h3 w hw] with z hz
        rw [hz, zero_mul]
    · beta_reduce
      rw [h4 z fun h => hz (hsub h), k4 z fun h => hz (hsub' h), one_mul]
    have h6 (z : ℂ) : (‖fderiv ℝ (fun z => θ₁ z * θ₂ z) z‖ ^ 2 + (1 - θ₁ z * θ₂ z) ^ 2) *
        ‖a z‖ ^ 2 ≤ 2 * ((‖fderiv ℝ θ₁ z‖ ^ 2 + (1 - θ₁ z) ^ 2) * ‖a z‖ ^ 2) +
          2 * ((‖fderiv ℝ θ₂ z‖ ^ 2 + (1 - θ₂ z) ^ 2) * ‖a z‖ ^ 2) := by
      have h6 : ‖fderiv ℝ (fun z => θ₁ z * θ₂ z) z‖ ≤ ‖fderiv ℝ θ₂ z‖ + ‖fderiv ℝ θ₁ z‖ := by
        rw [fderiv_fun_mul (h1.differentiable (by simp) z) (k1.differentiable (by simp) z)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (h2 z).1, Real.norm_of_nonneg (k2 z).1]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (h2 z).2)
          (mul_le_of_le_one_left (norm_nonneg _) (k2 z).2)
      have h7 : 1 - θ₁ z * θ₂ z ≤ (1 - θ₁ z) + (1 - θ₂ z) := by
        nlinarith [mul_nonneg (sub_nonneg.2 (h2 z).2) (sub_nonneg.2 (k2 z).2)]
      have h8 := mul_le_one₀ (h2 z).2 (k2 z).1 (k2 z).2
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith [pow_le_pow_left₀ (norm_nonneg _) h6 2, pow_le_pow_left₀ (sub_nonneg.2 h8) h7 2,
        sq_nonneg (‖fderiv ℝ θ₂ z‖ - ‖fderiv ℝ θ₁ z‖), sq_nonneg ((1 - θ₁ z) - (1 - θ₂ z))]
    have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
      ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have h7 : IntegrableOn (fun z => ‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2)
        (thickening s (insert q Q)) :=
      ((ha.continuous.norm.pow 2).add (((hd I).sub ((hd 1).const_smul I)).norm.pow
        2)).continuousOn.integrableOn_compact ((hQ'.insert q).isCompact.cthickening (r := s))
          |>.mono_set (thickening_subset_cthickening s _)
    have h8 := setIntegral_mono_set h7 (.of_forall fun z => by positivity) hsub.eventuallyLE
    have h9 := setIntegral_mono_set h7 (.of_forall fun z => by positivity) hsub'.eventuallyLE
    have h10 := integrable_cutoff hQ' h1 h4 ha
    have h11 := integrable_cutoff (finite_singleton q) k1 (by simpa using k4) ha
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
      ((h10.const_mul 2).add (h11.const_mul 2)) (.of_forall h6)).trans ?_
    rw [integral_add' (h10.const_mul 2) (h11.const_mul 2), integral_const_mul, integral_const_mul]
    nlinarith [h5 a ha, k5 a ha, mul_le_mul_of_nonneg_left h8 hη.le,
      mul_le_mul_of_nonneg_left h9 hη.le]

end SeibergWitten.DiscSurface
