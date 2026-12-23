/-
Functions of slope at most one on a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Cutoff.Smoothing
import Canon.Lemmas.Riemannian.Entropy.Sobolev
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions of slope at most one

A function has slope at most one at a point if to first order it grows no faster than the length
of the metric there.  Nothing is asked uniformly, so the property passes to maxima and minima and
can be checked piece by piece; along a curve it gives the bound by the speed, and on a closed
manifold smoothing with any gradient bound above one.

* `Riemannian.HasSlopeLE`: the property.
* `Riemannian.HasSlopeLE.max`, `min`, `congr`, `of_abs_fderiv_le`, `of_gradInner_le`.
* `Riemannian.abs_sub_le_of_hasSlopeLE`: the bound along a curve.
* `Riemannian.exists_contMDiff_approx_of_hasSlopeLE`: smoothing.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The function `f` has slope at most one at `p`: in every chart at `p` it changes by at most the
length of the displacement for the metric at `p`, up to first order. -/
def HasSlopeLE (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (f : M → ℝ) (p : M) : Prop :=
  ∀ e ∈ atlas (Space n) M, p ∈ e.source → ∀ ε > 0, ∀ᶠ z in 𝓝 (e p),
    |f (e.symm z) - f p| ≤
      √(chartMetric g.inner e (e p) (z - e p) (z - e p)) + ε * ‖z - e p‖

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {f h : M → ℝ} {p : M}

namespace HasSlopeLE

/-- The property is local. -/
theorem congr (hf : HasSlopeLE g f p) (hfh : h =ᶠ[𝓝 p] f) : HasSlopeLE g h p := by
  intro e he hp ε hε
  have hev : ∀ᶠ z in 𝓝 (e p), h (e.symm z) = f (e.symm z) :=
    (e.tendsto_symm hp).eventually hfh
  filter_upwards [hf e he hp ε hε, hev] with z hz hz'
  rwa [hz', hfh.eq_of_nhds]

/-- Constants have slope at most one. -/
theorem const (c : ℝ) : HasSlopeLE g (fun _ => c) p := fun e he hp ε hε =>
  Eventually.of_forall fun z => by
    rw [sub_self, abs_zero]
    positivity

/-- Adding a constant keeps the property. -/
theorem const_add (hf : HasSlopeLE g f p) (c : ℝ) : HasSlopeLE g (fun x => c + f x) p := by
  intro e he hp ε hε
  filter_upwards [hf e he hp ε hε] with z hz
  rwa [add_sub_add_left_eq_sub]

/-- A constant minus the function has it as well. -/
theorem const_sub (hf : HasSlopeLE g f p) (c : ℝ) : HasSlopeLE g (fun x => c - f x) p := by
  intro e he hp ε hε
  filter_upwards [hf e he hp ε hε] with z hz
  rwa [sub_sub_sub_cancel_left, abs_sub_comm]

/-- The maximum of two functions of slope at most one has it. -/
theorem max (hf : HasSlopeLE g f p) (hh : HasSlopeLE g h p) :
    HasSlopeLE g (fun x => Max.max (f x) (h x)) p := by
  intro e he hp ε hε
  filter_upwards [hf e he hp ε hε, hh e he hp ε hε] with z hz hz'
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hz hz')

/-- The minimum of two functions of slope at most one has it. -/
theorem min (hf : HasSlopeLE g f p) (hh : HasSlopeLE g h p) :
    HasSlopeLE g (fun x => Min.min (f x) (h x)) p := by
  intro e he hp ε hε
  filter_upwards [hf e he hp ε hε, hh e he hp ε hε] with z hz hz'
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hz hz')

/-- Such a function is continuous at the point. -/
theorem continuousAt (hf : HasSlopeLE g f p) : ContinuousAt f p := by
  set e := chartAt (Space n) p
  have hp : p ∈ e.source := mem_chart_source _ p
  have h0 : Tendsto (fun z => √(chartMetric g.inner e (e p) (z - e p) (z - e p)) +
      1 * ‖z - e p‖) (𝓝 (e p)) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h1 : Tendsto (fun z => f (e.symm z) - f p) (𝓝 (e p)) (𝓝 0) :=
    squeeze_zero_norm' ((hf e (chart_mem_atlas _ p) hp 1 one_pos).mono fun z hz => hz) h0
  have h2 : Tendsto (fun q => f (e.symm (e q)) - f p) (𝓝 p) (𝓝 0) :=
    h1.comp (e.continuousAt hp)
  refine tendsto_sub_nhds_zero_iff.1 (h2.congr' ?_)
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  rw [e.left_inv hq]

/-- A differentiable function whose differential is at most the length has the property. -/
theorem of_abs_fderiv_le
    (hd : ∀ e ∈ atlas (Space n) M, p ∈ e.source → DifferentiableAt ℝ (f ∘ e.symm) (e p) ∧
      ∀ v, |fderiv ℝ (f ∘ e.symm) (e p) v| ≤ √(chartMetric g.inner e (e p) v v)) :
    HasSlopeLE g f p := by
  intro e he hp ε hε
  obtain ⟨hdiff, hle⟩ := hd e he hp
  filter_upwards [hdiff.hasFDerivAt.isLittleO.def hε] with z hz
  simp only [Function.comp_apply, e.left_inv hp, Real.norm_eq_abs] at hz
  linarith [hle (z - e p),
    abs_sub_abs_le_abs_sub (f (e.symm z) - f p) (fderiv ℝ (f ∘ e.symm) (e p) (z - e p))]

/-- A differentiable function with `|df|² ≤ 1` has the property. -/
theorem of_gradInner_le (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f p)
    (h1 : Global.gradInner g f f p ≤ 1) : HasSlopeLE g f p := by
  refine of_abs_fderiv_le fun e he hp => ?_
  have hy : e p ∈ e.target := e.map_source hp
  refine ⟨(contDiffAt_comp_chart_symm he hy (by rwa [e.left_inv hp])).differentiableAt (by simp),
    fun v => ?_⟩
  have hc := hf.of_le (WithTop.coe_le_coe.2 le_top : (1 : ℕ∞ω) ≤ ∞)
  rw [Global.gradInner_eq g he hp hc hc] at h1
  have hm := isMetricOn_chartMetric g he
  refine Real.abs_le_sqrt ((Coord.fderiv_sq_le_gradInner_mul hm hy _ v).trans
    (mul_le_of_le_one_left ?_ h1))
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hm.pos _ hy v hv).le

end HasSlopeLE

/-- **The bound along a curve.** A function of slope at most one along a curve of speed at most
`C` changes by at most `C` in time one. -/
theorem abs_sub_le_of_hasSlopeLE {γ : ℝ → M} {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasSlopeLE g f (γ t) ∧ ContinuousAt γ t ∧
      ∃ e ∈ atlas (Space n) M, γ t ∈ e.source ∧ ∃ d, HasDerivAt (e ∘ γ) d t ∧
        √(chartMetric g.inner e (e (γ t)) d d) ≤ C) :
    |f (γ 1) - f (γ 0)| ≤ C := by
  have hfγ : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) := fun t ht =>
    ((h t ht).1.continuousAt.comp (h t ht).2.1).continuousWithinAt
  suffices hs : |f (γ 1) - f (γ 0)| ≤ C * 1 by rwa [mul_one] at hs
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t => |f (γ t) - f (γ 0)|) (B := fun t => C * t) (B' := fun _ => C)
    (hfγ.sub continuousOn_const).abs (by simp) (by fun_prop)
    (fun t _ => ((hasDerivAt_id t).const_mul C).hasDerivWithinAt.congr_deriv (mul_one C))
    (fun t ht r hr => ?_) (right_mem_Icc.2 zero_le_one)
  obtain ⟨hsl, hγc, e, he, hes, d, hd, hdC⟩ := h t (Ico_subset_Icc_self ht)
  set ε := (r - C) / (2 * (‖d‖ + 1))
  have hε : 0 < ε := div_pos (sub_pos.2 hr) (by positivity)
  set G := chartMetric g.inner e (e (γ t))
  have hlt : √(G d d) + ε * ‖d‖ < r := by
    have h1 : ε * ‖d‖ ≤ ε * (‖d‖ + 1) := by linarith
    have h2 : ε * (‖d‖ + 1) = (r - C) / 2 := by
      simp only [ε]
      field_simp
    linarith
  have hlim : ∀ᶠ u in 𝓝[>] t,
      √(G (slope (e ∘ γ) t u) (slope (e ∘ γ) t u)) + ε * ‖slope (e ∘ γ) t u‖ < r :=
    ((Continuous.tendsto (by fun_prop : Continuous fun s => √(G s s) + ε * ‖s‖) d).comp
      (hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun u hu => ne_of_gt hu))).eventually
      (Iio_mem_nhds hlt)
  have hmove : ∀ᶠ u in 𝓝[>] t, |f (γ u) - f (γ t)| ≤
      √(G (e (γ u) - e (γ t)) (e (γ u) - e (γ t))) + ε * ‖e (γ u) - e (γ t)‖ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have hcomp : Tendsto (fun u => e (γ u)) (𝓝 t) (𝓝 (e (γ t))) :=
      (e.continuousAt hes).comp hγc
    filter_upwards [hcomp.eventually (hsl e he hes ε hε),
      hγc.preimage_mem_nhds (e.open_source.mem_nhds hes)] with u hu hu'
    rwa [e.left_inv hu'] at hu
  refine Eventually.frequently ?_
  filter_upwards [hlim, hmove, self_mem_nhdsWithin] with u hu hu' (htu : t < u)
  have h0 : 0 < u - t := sub_pos.2 htu
  have hs : e (γ u) - e (γ t) = (u - t) • slope (e ∘ γ) t u := by
    rw [slope_def_module, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rfl
  rw [hs, norm_smul, Real.norm_of_nonneg h0.le] at hu'
  simp only [map_smul, smul_apply, smul_eq_mul] at hu'
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le,
    ← mul_assoc ε, mul_comm ε (u - t), mul_assoc, ← mul_add] at hu'
  rw [slope_def_field, div_lt_iff₀ h0]
  have := abs_sub_abs_le_abs_sub (f (γ u) - f (γ 0)) (f (γ t) - f (γ 0))
  rw [sub_sub_sub_cancel_right] at this
  nlinarith [mul_lt_mul_of_pos_left hu h0]

/-- A function of slope at most one everywhere is Lipschitz in small coordinate balls, up to
every factor above one. -/
theorem exists_chart_lipschitz_of_hasSlopeLE (hf : ∀ x, HasSlopeLE g f x) {κ : ℝ} (hκ : 1 < κ)
    (p : M) :
    ∃ r > 0, closedBall (chartAt (Space n) p p) r ⊆ (chartAt (Space n) p).target ∧
      ∀ y ∈ Metric.ball (chartAt (Space n) p p) (r / 2), ∀ u ∈ closedBall (chartAt (Space n) p p) r,
        ∀ w ∈ closedBall (chartAt (Space n) p p) r,
        |(f ∘ (chartAt (Space n) p).symm) w - (f ∘ (chartAt (Space n) p).symm) u| ≤
          √(κ * chartMetric g.inner (chartAt (Space n) p) y (w - u) (w - u)) := by
  set e := chartAt (Space n) p
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ p
  obtain ⟨r, hr, a, -, hsub, -, hcomp⟩ :=
    exists_closedBall_chartMetric_comparable_of_lt g he (mem_chart_target (Space n) p) hκ
  refine ⟨r, hr, hsub, fun y hy u hu w hw => ?_⟩
  set η : ℝ → Space n := fun t => u + t • (w - u) with hη
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ closedBall (e p) r := fun t ht =>
    (convex_closedBall _ _).add_smul_sub_mem hu hw ht
  have hd : ∀ t : ℝ, HasDerivAt η (w - u) t := fun t => by
    simpa [hη] using ((hasDerivAt_id t).smul_const (w - u)).const_add u
  have hmain := abs_sub_le_of_hasSlopeLE (g := g) (f := f) (γ := fun t => e.symm (η t))
    (C := √(κ * chartMetric g.inner e y (w - u) (w - u))) fun t ht => by
      have hz : η t ∈ e.target := hsub (hmem t ht)
      refine ⟨hf _, (e.symm.continuousAt hz).comp (hd t).continuousAt, e, he, e.map_target hz,
        w - u, (hd t).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [(hd t).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hz)]
          with s hs
        exact e.right_inv hs
      · rw [e.right_inv hz]
        exact Real.sqrt_le_sqrt (hcomp y (closedBall_subset_closedBall (half_le_self hr.le)
          (ball_subset_closedBall hy)) _ (hmem t ht) (w - u))
  simpa [hη] using hmain

/-- **Smoothing.** On a closed manifold a function of slope at most one everywhere is uniformly
close to smooth functions `h` with `|dh(v)| ≤ Λ |v|`, for every `Λ > 1`. -/
theorem exists_contMDiff_approx_of_hasSlopeLE [CompactSpace M] [T2Space M]
    (hf : ∀ x, HasSlopeLE g f x) {Λ : ℝ} (hΛ : 1 < Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ x, |h x - f x| ≤ ε) ∧
      ∀ e ∈ atlas (Space n) M, ∀ y ∈ e.target, ∀ v : Space n,
        |fderiv ℝ (h ∘ e.symm) y v| ≤ Λ * √(chartMetric g.inner e y v v) :=
  exists_contMDiff_approx_of_chart_lipschitz g
    (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt) (HasCompactSupport.of_compactSpace f)
    (fun _ hκ x => exists_chart_lipschitz_of_hasSlopeLE hf hκ x) hΛ hε

end Riemannian
