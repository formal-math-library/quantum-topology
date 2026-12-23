/-
Functions on a Euclidean space with bounded or continuous weak derivatives.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.FiniteOrder

/-!
# Functions with bounded weak derivatives

A square integrable function whose weak derivatives are bounded is almost everywhere equal to a
Lipschitz function, since its mollifications have a common Lipschitz constant.  If the weak
derivatives are almost everywhere equal to functions of class `C^m` with compact support, then it is
of class `C^(m+1)`.

## Main results

* `Manifold.SobolevEmbedding.exists_lipschitzWith_ae_eq`: bounded weak derivatives.
* `Manifold.SobolevEmbedding.contDiff_succ_of_hasWeakDeriv`: weak derivatives of class `C^m`.
-/

open MeasureTheory Set Module Filter DiracSystem
open scoped ContDiff Topology NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The mollifications of a bounded function are bounded. -/
theorem norm_mollify_le {ε : ℝ} (hε : 0 < ε) {w : E → ℝ} {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (x : E) : ‖mollify μ ε w x‖ ≤ C := by
  have h1 : Integrable (fun t => mollifier μ ε t * C) μ :=
    ((contDiff_mollifier ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hε)).mul_const C
  refine (norm_integral_le_of_norm_le h1 ?_).trans_eq ?_
  · filter_upwards [(quasiMeasurePreserving_sub_left μ x).ae hC] with t ht
    rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε t)]
    exact mul_le_mul_of_nonneg_left ht (mollifier_nonneg hε t)
  · rw [integral_mul_const, integral_mollifier hε, one_mul]

/-- The mollifications of a uniformly continuous function converge uniformly. -/
theorem tendstoUniformly_mollify {u : E → ℝ} (hu : UniformContinuous u) :
    TendstoUniformly (fun (n : ℕ) x => mollify μ (1 / (n + 1)) u x) u atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (η / 2) (by positivity)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn x
  have hε : (0 : ℝ) < 1 / (n + 1) := by positivity
  rw [dist_comm]
  refine (dist_convolution_le (R := 1 / (n + 1)) (by positivity) (fun t ht => ?_)
    (mollifier_nonneg hε) (integral_mollifier hε) hu.continuous.aestronglyMeasurable
    fun y hy => (h (hy.trans hn)).le).trans_lt (half_lt_self hη)
  exact mem_ball_zero_iff.2 (not_le.1 fun h => ht (mollifier_eq_zero hε h))

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {w : E → ℝ} {g : ι → E → ℝ}
  (hw : MemLp w 2 μ) (hg2 : ∀ i, MemLp (g i) 2 μ) (hg : ∀ i, HasWeakDeriv μ w (b i) (g i))
include hw hg2 hg

/-- **A function with bounded weak derivatives** is almost everywhere equal to a Lipschitz
function. -/
theorem exists_lipschitzWith_ae_eq {C : ℝ} (hC : ∀ i, ∀ᵐ x ∂μ, ‖g i x‖ ≤ C) :
    ∃ (K : ℝ≥0) (u : E → ℝ), LipschitzWith K u ∧ w =ᵐ[μ] u := by
  obtain ⟨R, hR, hRb⟩ := b.exists_opNorm_le (F := ℝ)
  have hn (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hLip (n : ℕ) : LipschitzWith (R * |C|).toNNReal (mollify μ (1 / (n + 1)) w) :=
    lipschitzWith_of_nnnorm_fderiv_le ((contDiff_mollify (hn n)
      (hw.locallyIntegrable one_le_two)).differentiable (by simp)) fun x => by
        refine NNReal.coe_le_coe.1 ((hRb (abs_nonneg C) fun i => ?_).trans (Real.le_coe_toNNReal _))
        rw [(hg i).fderiv_mollify hw (hg2 i) (hn n)]
        exact (norm_mollify_le (hn n) (hC i) x).trans (le_abs_self C)
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (memLp_mollify (hn n) hw).1.1) hw.1
    (tendsto_eLpNorm_mollify_sub hw)).exists_seq_tendsto_ae
  set D := {x | Tendsto (fun n => mollify μ (1 / ((ns n : ℕ) + 1)) w x) atTop (𝓝 (w x))}
  have hD : LipschitzOnWith (R * |C|).toNNReal w D :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => le_of_tendsto (hx.dist hy)
      (Eventually.of_forall fun n => (hLip (ns n)).dist_le_mul x y)
  obtain ⟨u, hu, huw⟩ := hD.extend_real
  exact ⟨_, u, hu, hns.mono fun x hx => huw hx⟩

/-- **A function with weak derivatives of class `C^m`** is of class `C^(m+1)`. -/
theorem contDiff_succ_of_hasWeakDeriv {m : ℕ} {u : E → ℝ} (hu : UniformContinuous u)
    (hwu : w =ᵐ[μ] u) {γ : ι → E → ℝ} (hγ : ∀ i, ContDiff ℝ m (γ i))
    (hγc : ∀ i, HasCompactSupport (γ i)) (hgγ : ∀ i, g i =ᵐ[μ] γ i) : ContDiff ℝ (m + 1) u := by
  have hcongr {a c : E → ℝ} (h : a =ᵐ[μ] c) (ε : ℝ) : mollify μ ε a = mollify μ ε c :=
    funext fun x => integral_congr_ae (((quasiMeasurePreserving_sub_left μ x).ae_eq_comp h).mono
      fun t ht => congrArg (mollifier μ ε t • ·) ht)
  refine FurtherTheory.EmptyLink.contDiff_succ_of_tendstoUniformly b hw hg2 hg hγ ?_ fun i => ?_
  · simp only [hcongr hwu]
    exact tendstoUniformly_mollify hu
  · simp only [hcongr (hgγ i)]
    exact tendstoUniformly_mollify ((hγc i).uniformContinuous_of_continuous (hγ i).continuous)

end Manifold.SobolevEmbedding
