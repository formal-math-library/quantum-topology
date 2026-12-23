/-
Nearly conical coordinate flows have small curvature at the last time.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ChartLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.CurvatureConvergence
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.ManifoldFlows
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.ConeExclusion
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeChart
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeSmooth.Limit

/-!
# Blow-downs in one chart

A sequence of ancient flows with `Ric ≥ 0` on a coordinate Metric.ball, of bounded geometry, carries
functions that are asymptotically quadratic along geodesics of the last time.  A subsequence tends
to a flow whose last metric is a Hessian, and no cone arises at the last time, so the scalar
curvature at the centre cannot stay positive.

* `Riemannian.Coord.tendstoUniformlyOn_christoffelCLM`: the symbols of converging metrics.
* `Riemannian.Coord.not_eventually_le_scal_of_nearly_quadratic`: the conclusion.
-/

open Set Filter Metric
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- Converging functions converge uniformly near the point. -/
theorem exists_tendstoUniformlyOn_of_tendstoNear {ι : Type*} {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : ι → E → F}
    {g : E → F} {x : E} (h : TendstoNear l f g x) :
    ∃ V ∈ 𝓝 x, TendstoUniformlyOn f g l V := by
  obtain ⟨V, hV, hx, -, -, hd⟩ := h
  refine ⟨V, hV.mem_nhds hx, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [hd 0 0 le_rfl ε hε] with i hi y hy
  have := hi y hy
  rw [norm_iteratedFDeriv_zero, Pi.sub_apply] at this
  rwa [dist_comm, dist_eq_norm]

/-- The Christoffel symbols of smoothly converging metrics converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_christoffelCLM {ι : Type*} {l : Filter ι}
    {G : ι → Space n → Form n} {g : Space n → Form n} {U : Set (Space n)}
    (hG : ∀ᶠ k in l, IsMetricOn (G k) U) (hg : IsMetricOn g U)
    (h : ∀ y ∈ U, TendstoNear l G g y) {K : Set (Space n)} (hKU : K ⊆ U) (hK : IsCompact K) :
    TendstoUniformlyOn (fun k => christoffelCLM (G k)) (christoffelCLM g) l K := by
  have hcomp : ∀ a b c, TendstoUniformlyOn (fun k => gamma (G k) a b c) (gamma g a b c) l K := by
    intro a b c
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hg.isOpen).1 ?_ K hKU hK
    intro u hu y hy
    obtain ⟨V, hV, hVu⟩ := exists_tendstoUniformlyOn_of_tendstoNear
      (tendstoNear_gamma (h y hy) hG hg hy a b c)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hVu u hu⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  set B := ∑ a : Fin n, ∑ b, ∑ c, ‖bilinBasis (n := n) a b c‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hev : ∀ᶠ k in l, ∀ a b c, ∀ y ∈ K, dist (gamma g a b c y) (gamma (G k) a b c y) <
      ε / (B + 1) :=
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c =>
      Metric.tendstoUniformlyOn_iff.1 (hcomp a b c) _ (by positivity)
  filter_upwards [hev] with k hk y hy
  rw [dist_eq_norm, christoffelCLM_eq_sum, christoffelCLM_eq_sum]
  simp only [← Finset.sum_sub_distrib, ← sub_smul]
  calc ‖∑ a, ∑ b, ∑ c, (gamma g a b c y - gamma (G k) a b c y) • bilinBasis a b c‖
      ≤ ∑ a, ∑ b, ∑ c, ε / (B + 1) * ‖bilinBasis (n := n) a b c‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)))
        rw [norm_smul, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hk a b c y hy).le (norm_nonneg _)
    _ = ε / (B + 1) * B := by simp only [B, Finset.mul_sum]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith

/-- **No positive curvature at the centre of nearly conical flows.** -/
theorem not_eventually_le_scal_of_nearly_quadratic
    {G : ℕ → ℝ → Space 3 → Form 3} {F : ℕ → Space 3 → ℝ} {ρ ρ' η : ℝ} {C : ℕ → ℝ} {L B : ℝ}
    (hρ : 0 < ρ') (hρρ : ρ' ≤ ρ) (hη : 0 < η) (hG : ∀ k, IsFlowOn (G k) (Iic 0) (Metric.ball 0 ρ))
    (hlo : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ G k 0 y v v)
    (hb : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ j, ‖iteratedFDeriv ℝ j (G k 0) y‖ ≤ C j)
    (hR : ∀ j, ∃ D, ∀ k, ∀ t ≤ (0 : ℝ), ∀ y ∈ Metric.ball (0 : Space 3) ρ,
      compSq (G k t) (covIter (G k t) j (ricComp (G k t))) y ≤ D)
    (hpos : ∀ k, ∀ t ≤ (0 : ℝ), ∀ y ∈ Metric.ball (0 : Space 3) ρ, (ricMatrix (G k t) y).PosSemidef)
    (hLip : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) ρ', ∀ z ∈ Metric.ball (0 : Space 3) ρ',
      |F k y - F k z| ≤ L * dist y z)
    (hB : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) ρ', |F k y| ≤ B)
    (hq : ∀ ε > 0, ∀ᶠ k in atTop, ∀ c J, IsGeodesicOn (G k 0) (Metric.ball 0 ρ') c J →
      IsPreconnected J → Icc (0 : ℝ) 1 ⊆ J → ∀ t ∈ Icc (0 : ℝ) 1,
        |F k (c t) - ((1 - t) * F k (c 0) + t * F k (c 1) -
          t * (1 - t) / 2 * G k 0 (c 0) (deriv c 0) (deriv c 0))| ≤ ε) :
    ¬ ∀ᶠ k in atTop, η ≤ scal (G k 0) 0 := by
  intro hbad
  have hI : (Iic (0 : ℝ)).OrdConnected := ordConnected_Iic
  have hI' : (Iic (0 : ℝ)).Nontrivial := ⟨-1, by simp, 0, by simp, by norm_num⟩
  have hmem : (0 : Space 3) ∈ Metric.ball (0 : Space 3) ρ' := Metric.mem_ball_self hρ
  have hsub : Metric.ball (0 : Space 3) ρ' ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball hρρ
  have hflow : ∀ b T, b < T → Icc b T ⊆ Iic (0 : ℝ) →
      ∀ᶠ k in atTop, IsFlowOn (G k) (Icc b T) (Metric.ball 0 ρ) := fun b T _ h =>
    Eventually.of_forall fun k => (hG k).mono h
  -- the limit flow
  obtain ⟨φ, H, hφ, hH, hlim⟩ := IsFlowOn.exists_subseq_tendsto hI hI' Metric.isOpen_ball hflow
    (mem_Iic.2 le_rfl)
    (fun K hKU _ => ⟨1 / 2, by norm_num, Eventually.of_forall fun k y hy => hlo k y (hKU hy)⟩)
    (fun K hKU _ j => ⟨C j, Eventually.of_forall fun k y hy => hb k y (hKU hy) j⟩)
    fun b T h K hKU _ j => by
      obtain ⟨D, hD⟩ := hR j
      exact ⟨D, Eventually.of_forall fun k t ht y hy => hD k t (mem_Iic.1 (h ht)) y (hKU hy)⟩
  have hm : ∀ t, ∀ᶠ k in atTop, IsMetricOn (G (φ k) t) (Metric.ball 0 ρ) := fun t =>
    Eventually.of_forall fun k => (hG (φ k)).isMetricOn t
  have hnear : ∀ t ≤ (0 : ℝ), ∀ y ∈ Metric.ball (0 : Space 3) ρ,
      TendstoNear atTop (fun k => G (φ k) t) (H t) y := fun t ht y hy =>
    (SmoothLimit.tendstoNear_slices (f := fun k => G (φ k)) hI hI' Metric.isOpen_ball
      (fun b T hbT h => Eventually.of_forall fun k => ((hG (φ k)).mono h).contDiffOn)
      (fun s _ => (hH.isMetricOn s).contDiffOn)
      (fun l => (SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Iic 0) Metric.isOpen_ball
        hH.contDiffOn l).continuousOn)
      hlim (mem_Iic.2 ht) hy).1.comp_tendsto
        (σ := fun k : ℕ => (k, t)) (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
          ⟨tendsto_const_nhds, Eventually.of_forall fun _ => mem_Iic.2 ht⟩))
        (Eventually.of_forall fun _ => rfl)
  -- the limit function
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hptw : ∀ y ∈ Metric.ball (0 : Space 3) ρ', ∃ a, Tendsto (fun k => F (φ k) y) (𝒰 : Filter ℕ) (𝓝 a) :=
    fun y hy => by
      obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds
        (𝒰.map fun k => F (φ k) y) (le_principal_iff.2 (Filter.mem_map.2
          (Eventually.of_forall fun k => mem_closedBall_zero_iff.2 (hB (φ k) y hy))))
      exact ⟨a, ha⟩
  choose! f hf using hptw
  set L' := max L 0
  have hfL : ∀ y ∈ Metric.ball (0 : Space 3) ρ', ∀ z ∈ Metric.ball (0 : Space 3) ρ',
      |f y - f z| ≤ L' * dist y z := fun y hy z hz =>
    le_of_tendsto ((hf y hy).sub (hf z hz)).abs (Eventually.of_forall fun k =>
      (hLip (φ k) y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  have hfc : ContinuousOn f (Metric.ball (0 : Space 3) ρ') :=
    (LipschitzOnWith.of_dist_le_mul (K := L'.toNNReal) fun y hy z hz => by
      rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
      exact hfL y hy z hz).continuousOn
  have hFu : ∀ K ⊆ Metric.ball (0 : Space 3) ρ', IsCompact K →
      TendstoUniformlyOn (fun k => F (φ k)) f (𝒰 : Filter ℕ) K := fun K hKU hK =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
      have hδ : 0 < ε / (3 * (L' + 1)) := by positivity
      obtain ⟨T, hT, hfin, hcov⟩ := finite_cover_balls_of_compact hK hδ
      filter_upwards [(eventually_all_finite hfin).2 fun a ha =>
        Metric.tendsto_nhds.1 (hf a (hKU (hT ha))) (ε / 3) (by positivity)] with k hk y hy
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hcov hy)
      have h1 := hfL y (hKU hy) a (hKU (hT ha))
      have h2 := (hLip (φ k) y (hKU hy) a (hKU (hT ha))).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) dist_nonneg)
      have h3 : L' * dist y a < ε / 3 := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hya).le (le_max_right L 0)) ?_
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      have h4 := hk a ha
      rw [Real.dist_eq] at h4 ⊢
      rw [abs_le] at h1 h2
      rw [abs_lt] at h4 ⊢
      constructor <;> linarith
  -- the limit is quadratic along geodesics, so its Hessian is the metric
  have hHm := hH.isMetricOn 0
  have hH' : IsMetricOn (H 0) (Metric.ball 0 ρ') :=
    ⟨Metric.isOpen_ball, hHm.contDiffOn.mono hsub, hHm.symm, fun y hy => hHm.pos y (hsub hy)⟩
  have hquad : IsQuadraticAlongGeodesics (H 0) (Metric.ball 0 ρ') f := by
    refine IsQuadraticAlongGeodesics.of_tendsto (G := fun k => G (φ k) 0) hH'
      (Eventually.of_forall fun k => ⟨Metric.isOpen_ball, ((hG (φ k)).isMetricOn 0).contDiffOn.mono hsub,
        ((hG (φ k)).isMetricOn 0).symm, fun y hy => ((hG (φ k)).isMetricOn 0).pos y (hsub hy)⟩)
      (fun K hKU hK => tendstoUniformlyOn_christoffelCLM (U := Metric.ball 0 ρ)
        (Filter.Eventually.filter_mono h𝒰 (hm 0)) hHm (fun y hy => (hnear 0 le_rfl y hy).comp_tendsto
          (σ := id) h𝒰 (Eventually.of_forall fun _ => rfl)) (hKU.trans hsub) hK)
      (fun y hy => by
        obtain ⟨V, hV, hVu⟩ := exists_tendstoUniformlyOn_of_tendstoNear (hnear 0 le_rfl y (hsub hy))
        exact (hVu.tendsto_at (mem_of_mem_nhds hV)).mono_left h𝒰)
      hFu hfc fun ε hε => Filter.Eventually.filter_mono h𝒰 (hφ.tendsto_atTop.eventually (hq ε hε))
  have hfs : ContDiffOn ℝ ∞ f (Metric.ball 0 ρ') := hquad.contDiffOn hH' hfc
  have hhess : ∀ z ∈ Metric.ball (0 : Space 3) ρ', ∀ i j, hess (H 0) f i j z = gram (H 0) z i j := by
    intro z hz i j
    have h2 := hquad.fderiv_fderiv hH' hfc hz (vec i) (vec j)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      ((hfs.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)
    have e : pd i (pd j f) z = fderiv ℝ (fderiv ℝ f) z (vec i) (vec j) := by
      show fderiv ℝ (fun w => fderiv ℝ f w (vec j)) z (vec i) = _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e' : ∑ k, gamma (H 0) k i j z * pd k f z =
        fderiv ℝ f z (christoffel (H 0) z (vec i) (vec j)) := (fderiv_apply_eq_sum f z _).symm
    rw [hess, cov1, e, e', h2]
    simp [gram]
  -- the curvature at the centre
  have hscal : Tendsto (fun k => scal (G (φ k) 0) 0) atTop (𝓝 (scal (H 0) 0)) := by
    obtain ⟨V, hV, hVu⟩ := exists_tendstoUniformlyOn_of_tendstoNear
      (tendstoNear_scal (hnear 0 le_rfl 0 (hsub hmem)) (hm 0) hHm (hsub hmem))
    exact hVu.tendsto_at (mem_of_mem_nhds hV)
  have hHpos : ∀ t ∈ Icc (-1 : ℝ) 0, (ricMatrix (H t) 0).PosSemidef := by
    intro t ht
    have hlimr : ∀ i j, Tendsto (fun k => ric (G (φ k) t) i j 0) atTop (𝓝 (ric (H t) i j 0)) :=
      fun i j => by
        obtain ⟨V, hV, hVu⟩ := exists_tendstoUniformlyOn_of_tendstoNear
          (tendstoNear_ric (hm t) (hH.isMetricOn t) (hsub hmem) (hnear t ht.2 0 (hsub hmem)) i j)
        exact hVu.tendsto_at (mem_of_mem_nhds hV)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]
        using isSymm_ricMatrix (hH.isMetricOn t) (hsub hmem)
    · refine ge_of_tendsto (x := atTop) (f := fun k => star u ⬝ᵥ (ricMatrix (G (φ k) t) 0).mulVec u) ?_
        (Eventually.of_forall fun k =>
          (hpos (φ k) t ht.2 0 (hsub hmem)).dotProduct_mulVec_nonneg u)
      simp only [dotProduct, Matrix.mulVec, ricMatrix, Matrix.of_apply]
      exact tendsto_finsetSum _ fun i _ =>
        (tendsto_finsetSum _ fun j _ => (hlimr i j).mul_const _).const_mul _
  have hle := IsFlowOn.scal_nonpos_of_hess_eq_gram
    ((hH.mono fun t (ht : t ∈ Icc (-1 : ℝ) 0) => mem_Iic.2 ht.2).restrict Metric.isOpen_ball hsub)
    (by norm_num) hmem hHpos hfs hhess
  have := ge_of_tendsto hscal (hφ.tendsto_atTop.eventually hbad)
  linarith

end Coord

end Riemannian
