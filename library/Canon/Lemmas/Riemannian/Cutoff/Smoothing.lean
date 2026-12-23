/-
Smooth approximation of functions that do not increase the distance of a Riemannian metric.
-/
import Canon.Lemmas.Riemannian.Cutoff.Chart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing a compactly supported Lipschitz function on a Riemannian manifold

* `Riemannian.exists_abs_fderiv_le_mul_sqrt_chartMetric`: the derivative of a smooth function with
  compact support is bounded by a multiple of the norm of the metric.
* `Riemannian.exists_contMDiff_approx_of_chart_lipschitz`: a function with compact support that
  is nearly `1`-Lipschitz in small coordinate balls is a uniform limit of smooth functions with
  `|dh| ≤ Λ`, for every `Λ > 1`.
* `Riemannian.exists_contMDiff_approx_of_lipschitz`: a function with compact support that does not
  increase the distance of the metric is a uniform limit of smooth functions with `|dh| ≤ 2`.
-/

open Bundle Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

omit [FiniteDimensional ℝ E] in
/-- A function smooth at a point is smooth at its coordinates in a chart of the atlas. -/
theorem contDiffAt_comp_chart_symm {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {y : E}
    (hy : y ∈ e.target) {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (e.symm y)) : ContDiffAt ℝ ∞ (f ∘ e.symm) y :=
  contMDiffAt_iff_contDiffAt.1 <| hf.comp y <|
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hy)

omit [FiniteDimensional ℝ E] in
/-- A transition map of the atlas is differentiable, and composing with it expresses a function
on the manifold in the coordinates of another chart near a point. -/
theorem fderiv_comp_chart_symm {e e' : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (he' : e' ∈ atlas E M) {y : E} (hy : y ∈ e.target) (hx : e.symm y ∈ e'.source) {h : E → ℝ}
    {f : M → ℝ} (hf : ∀ᶠ p in 𝓝 (e.symm y), f p = h (e' p))
    (hh : DifferentiableAt ℝ h (e' (e.symm y))) (v : E) :
    fderiv ℝ (f ∘ e.symm) y v =
      fderiv ℝ h (e' (e.symm y)) (fderiv ℝ (e' ∘ e.symm) y v) := by
  have hd : DifferentiableAt ℝ (e' ∘ e.symm) y :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas he' hx).comp y (mdifferentiableAt_atlas_symm he hy))
  have heq : f ∘ e.symm =ᶠ[𝓝 y] h ∘ (e' ∘ e.symm) := (e.symm.continuousAt hy).eventually hf
  rw [heq.fderiv_eq, fderiv_comp y hh hd]
  rfl

/-- The derivative of a smooth function with compact support is bounded in every chart of the
atlas by a multiple of the norm of the metric. -/
theorem exists_abs_fderiv_le_mul_sqrt_chartMetric {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ B, 0 ≤ B ∧ ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ v : E,
      |fderiv ℝ (f ∘ e.symm) y v| ≤ B * √(chartMetric g.inner e y v v) := by
  choose r hr a ha hsub hlow hcomp using fun p : M => exists_closedBall_chartMetric_comparable g
    (chart_mem_atlas E p) (mem_chart_target E p)
  let U : M → Set M := fun p =>
    (chartAt E p).source ∩ chartAt E p ⁻¹' ball (chartAt E p p) (r p)
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover U
    (fun p => (chartAt E p).continuousOn.isOpen_inter_preimage (chartAt E p).open_source isOpen_ball)
    fun p _ => mem_iUnion.2 ⟨p, mem_chart_source E p, mem_ball_self (hr p)⟩
  have hK : ∀ p : M, ∃ K, 0 ≤ K ∧ ∀ z ∈ closedBall (chartAt E p p) (r p),
      ‖fderiv ℝ (f ∘ (chartAt E p).symm) z‖ ≤ K := fun p => by
    have hc : ContinuousOn (fun z => ‖fderiv ℝ (f ∘ (chartAt E p).symm) z‖)
        (closedBall (chartAt E p p) (r p)) := fun z hz =>
      (((contDiffAt_comp_chart_symm (chart_mem_atlas E p) (hsub p hz) (hf _)).fderiv_right
        (m := 0) (by simp)).continuousAt.norm).continuousWithinAt
    obtain ⟨K, hK⟩ := (isCompact_closedBall _ _).bddAbove_image hc
    exact ⟨max K 0, le_max_right _ _, fun z hz =>
      (hK (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩
  choose K hK0 hK using hK
  refine ⟨∑ p ∈ t, K p / √(a p), Finset.sum_nonneg fun p _ => div_nonneg (hK0 p)
    (Real.sqrt_nonneg _), fun e he y hy v => ?_⟩
  by_cases hq : e.symm y ∈ tsupport f
  swap
  · have h0 : f ∘ e.symm =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      (e.symm.continuousAt hy).eventually (notMem_tsupport_iff_eventuallyEq.1 hq)
    rw [h0.fderiv_eq]
    simpa using mul_nonneg (Finset.sum_nonneg fun p _ => div_nonneg (hK0 p) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg (chartMetric g.inner e y v v))
  obtain ⟨p, hpt, hps, hpb⟩ := mem_iUnion₂.1 (ht hq)
  set e' := chartAt E p
  set z := e' (e.symm y)
  set w := fderiv ℝ (e' ∘ e.symm) y v
  have hzb : z ∈ closedBall (e' p) (r p) := ball_subset_closedBall hpb
  have hh : DifferentiableAt ℝ (f ∘ e'.symm) z :=
    (contDiffAt_comp_chart_symm (chart_mem_atlas E p) (hsub p hzb) (hf _)).differentiableAt
      (by simp)
  have hloc : ∀ᶠ q in 𝓝 (e.symm y), f q = (f ∘ e'.symm) (e' q) := by
    filter_upwards [e'.open_source.mem_nhds hps] with q hq
    exact congrArg f (e'.left_inv hq).symm
  rw [fderiv_comp_chart_symm he (chart_mem_atlas E p) hy hps hloc hh,
    ← chartMetric_apply_fderiv g he (chart_mem_atlas E p) hy hps v v]
  have h1 : √(a p) * ‖w‖ ≤ √(chartMetric g.inner e' z w w) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (ha p).le]
    exact Real.sqrt_le_sqrt (hlow p z hzb w)
  calc |fderiv ℝ (f ∘ e'.symm) z w| ≤ ‖fderiv ℝ (f ∘ e'.symm) z‖ * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ K p * ‖w‖ := mul_le_mul_of_nonneg_right (hK p z hzb) (norm_nonneg _)
    _ = K p / √(a p) * (√(a p) * ‖w‖) := by
        field_simp [(Real.sqrt_pos.2 (ha p)).ne']
    _ ≤ K p / √(a p) * √(chartMetric g.inner e' z w w) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (hK0 p) (Real.sqrt_nonneg _))
    _ ≤ (∑ q ∈ t, K q / √(a q)) * √(chartMetric g.inner e' z w w) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (fun q _ => div_nonneg (hK0 q) (Real.sqrt_nonneg _)) hpt) (Real.sqrt_nonneg _)

omit [FiniteDimensional ℝ E] in
/-- A function that does not increase the distance of a smooth Riemannian metric is continuous. -/
theorem continuous_of_lipschitz {f : M → ℝ}
    (hf : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ p q : M, ENNReal.ofReal |f p - f q| ≤ Manifold.riemannianEDist 𝓘(ℝ, E) p q) :
    Continuous f := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_riemannianEDist_lt 𝓘(ℝ, E) p (ENNReal.ofReal_pos.2 hε)] with q hq
  rw [Real.dist_eq, abs_sub_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 ((hf p q).trans_lt hq)

/-- **Smoothing.** A continuous function with compact support that near each point is Lipschitz
for the coordinate metrics at the nearby points, up to every factor above `1`, is uniformly close
to smooth functions `h` with `|dh(v)| ≤ Λ |v|`, for every `Λ > 1`. -/
theorem exists_contMDiff_approx_of_chart_lipschitz [SigmaCompactSpace M] [T2Space M] {f : M → ℝ}
    (hfc : Continuous f) (hc : HasCompactSupport f)
    (hf : ∀ κ > 1, ∀ p : M, ∃ r > 0, closedBall (chartAt E p p) r ⊆ (chartAt E p).target ∧
      ∀ y ∈ ball (chartAt E p p) (r / 2), ∀ u ∈ closedBall (chartAt E p p) r,
        ∀ w ∈ closedBall (chartAt E p p) r,
        |(f ∘ (chartAt E p).symm) w - (f ∘ (chartAt E p).symm) u| ≤
          √(κ * chartMetric g.inner (chartAt E p) y (w - u) (w - u)))
    {Λ : ℝ} (hΛ : 1 < Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ p, |h p - f p| ≤ ε) ∧
      ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ v : E,
        |fderiv ℝ (h ∘ e.symm) y v| ≤ Λ * √(chartMetric g.inner e y v v) := by
  set κ : ℝ := ((1 + Λ) / 2) ^ 2
  have hκ : 1 < κ := one_lt_pow₀ (by linarith) two_ne_zero
  choose r hr hsub hlip using hf κ hκ
  let U : M → Set M := fun p =>
    (chartAt E p).source ∩ chartAt E p ⁻¹' ball (chartAt E p p) (r p / 2)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨L, hL, hfL⟩ := exists_compact_superset hc.isCompact
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover U
    (fun p => (chartAt E p).continuousOn.isOpen_inter_preimage (chartAt E p).open_source isOpen_ball)
    fun p _ => mem_iUnion.2 ⟨p, mem_chart_source E p, mem_ball_self (half_pos (hr p))⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hL.isClosed
    (fun i : t => U i.1)
    (fun i => (chartAt E i.1).continuousOn.isOpen_inter_preimage (chartAt E i.1).open_source
      isOpen_ball)
    (fun q hq => by
      obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (ht hq)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hq⟩)
  have hχc : ∀ i : t, HasCompactSupport (χ i) := fun i => by
    refine (((isCompact_closedBall (chartAt E i.1 i.1) (r i.1)).image_of_continuousOn
      ((chartAt E i.1).continuousOn_symm.mono (hsub i.1)))).of_isClosed_subset
        (isClosed_tsupport _) fun q hq => ?_
    exact ⟨_, closedBall_subset_closedBall (half_le_self (hr i.1).le)
      (ball_subset_closedBall (hχ i hq).2), (chartAt E i.1).left_inv (hχ i hq).1⟩
  choose B hB0 hB using fun i : t =>
    exists_abs_fderiv_le_mul_sqrt_chartMetric g (χ i).contMDiff (hχc i)
  set ε' : ℝ := min ε ((Λ - 1) / (2 * (∑ i, B i + 1)))
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0 i
  have hε' : 0 < ε' := lt_min hε (div_pos (sub_pos.2 hΛ) (by positivity))
  choose h hh happ hder using fun i : t => exists_contDiff_approx_of_quadratic_bound (hr i.1)
    (hfc.comp_continuousOn ((chartAt E i.1).continuousOn_symm.mono (hsub i.1)))
    (fun y => (κ / 2) • chartMetric g.inner (chartAt E i.1) y)
    (fun y hy u hu w hw => (hlip i.1 y hy u hu w hw).trans_eq (by
      congr 1
      simp only [smul_apply, smul_eq_mul]
      ring)) hε'
  let F : M → ℝ := fun q => ∑ i : t, χ i q * h i (chartAt E i.1 q)
  have hsm : ∀ i : t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => χ i q * h i (chartAt E i.1 q) :=
    fun i => χ.contMDiff_smul (g := fun q => h i (chartAt E i.1 q)) fun q hq =>
      (hh i).contMDiff.contMDiffAt.comp q
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (hχ i hq).1)
  have hone : ∀ q ∈ L, ∑ i : t, χ i q = 1 := fun q hq => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one hq
  have hle : ∀ q, ∑ i : t, χ i q ≤ 1 := fun q => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_le_one q
  have hout : ∀ q ∉ interior L, f q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h => hq (hfL h)
  have happ' : ∀ (i : t), ∀ q ∈ tsupport (χ i), |h i (chartAt E i.1 q) - f q| ≤ ε' :=
    fun i q hq => by
      have := happ i _ (hχ i hq).2
      rwa [Function.comp_apply, (chartAt E i.1).left_inv (hχ i hq).1] at this
  refine ⟨F, ContMDiff.sum fun i _ => hsm i, fun q => ?_, fun e he y hy v => ?_⟩
  · have hq : F q - f q = ∑ i : t, χ i q * (h i (chartAt E i.1 q) - f q) := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      by_cases hqL : q ∈ L
      · rw [hone q hqL, one_mul]
      · rw [hout q fun h => hqL (interior_subset h), mul_zero, sub_zero]
    rw [hq]
    calc |∑ i : t, χ i q * (h i (chartAt E i.1 q) - f q)|
        ≤ ∑ i : t, |χ i q * (h i (chartAt E i.1 q) - f q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : t, χ i q * ε' := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (χ.nonneg i q)]
          by_cases hq : q ∈ tsupport (χ i)
          · exact mul_le_mul_of_nonneg_left (happ' i q hq) (χ.nonneg i q)
          · simp [image_eq_zero_of_notMem_tsupport hq]
      _ ≤ ε := by
          rw [← Finset.sum_mul]
          exact (mul_le_of_le_one_left hε'.le (hle q)).trans (min_le_left _ _)
  · set q := e.symm y with hq
    set S := √(chartMetric g.inner e y v v)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hdiff : ∀ i : t, DifferentiableAt ℝ ((fun p => χ i p * h i (chartAt E i.1 p)) ∘ e.symm) y :=
      fun i => (contDiffAt_comp_chart_symm he hy (hsm i q)).differentiableAt (by simp)
    have hdχ : ∀ i : t, DifferentiableAt ℝ (χ i ∘ e.symm) y :=
      fun i => (contDiffAt_comp_chart_symm he hy ((χ i).contMDiff q)).differentiableAt (by simp)
    have hzero : f q * ∑ i : t, fderiv ℝ (χ i ∘ e.symm) y v = 0 := by
      by_cases hqL : q ∈ interior L
      · have hev : (fun z => ∑ i : t, (χ i ∘ e.symm) z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
          ((e.symm.continuousAt hy).eventually (isOpen_interior.mem_nhds hqL)).mono
            fun z hz => hone _ (interior_subset hz)
        rw [← sum_apply, ← fderiv_fun_sum fun i _ => hdχ i, hev.fderiv_eq]
        simp
      · rw [hout q hqL, zero_mul]
    have hterm : ∀ i : t,
        |fderiv ℝ ((fun p => χ i p * h i (chartAt E i.1 p)) ∘ e.symm) y v -
          f q * fderiv ℝ (χ i ∘ e.symm) y v| ≤ χ i q * (√κ * S) + ε' * (B i * S) := by
      intro i
      by_cases hi : q ∈ tsupport (χ i)
      · set b : E → ℝ := fun z => h i (chartAt E i.1 (e.symm z))
        have hbd : DifferentiableAt ℝ b y :=
          ((hh i).differentiable (by simp) _).comp y <| mdifferentiableAt_iff_differentiableAt.1
            ((mdifferentiableAt_atlas (chart_mem_atlas E i.1) (hχ i hi).1).comp y
              (mdifferentiableAt_atlas_symm he hy))
        have hder' : |fderiv ℝ b y v| ≤ √κ * S := by
          have hb := fderiv_comp_chart_symm he (chart_mem_atlas E i.1) hy (hχ i hi).1
            (h := h i) (f := fun p => h i (chartAt E i.1 p)) (Eventually.of_forall fun _ => rfl)
            ((hh i).differentiable (by simp) _) v
          change |fderiv ℝ ((fun p => h i (chartAt E i.1 p)) ∘ e.symm) y v| ≤ _
          rw [hb]
          refine (hder i _ (hχ i hi).2 _).trans_eq ?_
          simp only [smul_apply, smul_eq_mul]
          rw [chartMetric_apply_fderiv g he (chart_mem_atlas E i.1) hy (hχ i hi).1 v v,
            ← mul_assoc, mul_div_cancel₀ κ two_ne_zero, Real.sqrt_mul (by linarith)]
        have hprod : fderiv ℝ ((fun p => χ i p * h i (chartAt E i.1 p)) ∘ e.symm) y v -
            f q * fderiv ℝ (χ i ∘ e.symm) y v = χ i q * fderiv ℝ b y v +
              (b y - f q) * fderiv ℝ (χ i ∘ e.symm) y v := by
          rw [show (fun p => χ i p * h i (chartAt E i.1 p)) ∘ e.symm =
            fun z => (χ i ∘ e.symm) z * b z from rfl, fderiv_fun_mul (hdχ i) hbd]
          simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply, hq]
          ring
        rw [hprod]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (χ.nonneg i q)]
          exact mul_le_mul_of_nonneg_left hder' (χ.nonneg i q)
        · rw [abs_mul]
          exact mul_le_mul (happ' i q hi) (hB i e he y hy v) (abs_nonneg _) hε'.le
      · have hloc : ∀ᶠ z in 𝓝 y, χ i (e.symm z) = 0 :=
          (e.symm.continuousAt hy).eventually (notMem_tsupport_iff_eventuallyEq.1 hi)
        have h1 : (fun p => χ i p * h i (chartAt E i.1 p)) ∘ e.symm =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          hloc.mono fun z hz => by simp [hz]
        have h2 : χ i ∘ e.symm =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hloc
        rw [h1.fderiv_eq, h2.fderiv_eq]
        simpa using add_nonneg (mul_nonneg (χ.nonneg i q) (mul_nonneg (Real.sqrt_nonneg κ) hS))
          (mul_nonneg hε'.le (mul_nonneg (hB0 i) hS))
    have hsplit : fderiv ℝ (F ∘ e.symm) y v =
        ∑ i : t, (fderiv ℝ ((fun p => χ i p * h i (chartAt E i.1 p)) ∘ e.symm) y v -
          f q * fderiv ℝ (χ i ∘ e.symm) y v) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, sub_zero,
        ← sum_apply, ← fderiv_fun_sum fun i _ => hdiff i]
      rfl
    rw [hsplit]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, ← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hS
    have h1 : √κ = (1 + Λ) / 2 := Real.sqrt_sq (by linarith)
    have h0 := mul_le_of_le_one_left (Real.sqrt_nonneg κ) (hle q)
    have h2 : ε' * ∑ i, B i ≤ (Λ - 1) / (2 * (∑ i, B i + 1)) * ∑ i, B i :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hsum
    have h3 : (Λ - 1) / (2 * (∑ i, B i + 1)) * ∑ i, B i ≤ (Λ - 1) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- A function with compact support that does not increase the distance of a smooth Riemannian
metric is uniformly close to smooth functions `h` with `|dh(v)| ≤ 2 |v|`. -/
theorem exists_contMDiff_approx_of_lipschitz [SigmaCompactSpace M] [T2Space M] {f : M → ℝ}
    (hf : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ p q : M, ENNReal.ofReal |f p - f q| ≤ Manifold.riemannianEDist 𝓘(ℝ, E) p q)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ p, |h p - f p| ≤ ε) ∧
      ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ v : E,
        |fderiv ℝ (h ∘ e.symm) y v| ≤ 2 * √(chartMetric g.inner e y v v) := by
  refine exists_contMDiff_approx_of_chart_lipschitz g (continuous_of_lipschitz g hf) hc
    (fun κ hκ p => ?_) one_lt_two hε
  obtain ⟨r, hr, a, -, hsub, -, hcomp⟩ := exists_closedBall_chartMetric_comparable_of_lt g
    (chart_mem_atlas E p) (mem_chart_target E p) hκ
  refine ⟨r, hr, hsub, fun y hy u hu w hw => ?_⟩
  have h1 := riemannianEDist_chart_symm_le g (chart_mem_atlas E p) (convex_closedBall _ _)
    hsub hu hw fun z hz => Real.sqrt_le_sqrt (hcomp y
      (closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hy)) z hz (w - u))
  rw [abs_sub_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 ((hf _ _).trans h1)

end Riemannian
