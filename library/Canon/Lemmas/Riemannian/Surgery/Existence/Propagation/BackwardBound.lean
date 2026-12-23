/-
The curvature of an open-ended limit flow is bounded uniformly in time.
-/
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitBound
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution

/-!
# The curvature of a limit is bounded uniformly in time

A limit of blow-ups on `(-T, 0]` is complete, of non-negative curvature and has bounded curvature
on every compact interval of times, so it obeys the trace Harnack inequality. Then it has bounded
curvature on all of `(-T, 0]`: on a non-compact manifold by the bound that depends only on the
slice at the time `0`, on a compact one because the minimum of `R` does not decrease and the
diameter is bounded backwards.

* `Riemannian.Surgery.exists_scal_le_backward_of_compactSpace`: the compact case.
* `Riemannian.Surgery.exists_scal_le_of_limitFlow`: the bound.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open KappaSolutions

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The hypothesis of the Harnack inequality holds for a flow on `[-T, 0]` of complete metrics of
nonnegative curvature with bounded scalar curvature. -/
theorem harnack_of_bounded {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T B : ℝ} (hg : IsRicciFlowOn g (Icc (-T) 0))
    (hc : ∀ t ∈ Icc (-T) 0, IsComplete (g t))
    (hnn : ∀ t ∈ Icc (-T) 0, HasNonnegSectionalCurvature (g t))
    (hB : ∀ t ∈ Icc (-T) 0, ∀ x, Global.scal (g t) x ≤ B) (x : M) :
    ∀ t ∈ Ioo (-T) 0, 0 ≤ Global.lap (g t) (Global.scal (g t)) x +
      2 * Global.ricNormSq (g t) x + Global.scal (g t) x / (t + T) := fun t ht => by
  simpa only [sub_neg_eq_add] using rate_add_div_nonneg hg hc hnn hB (Ioo_subset_Ioc_self ht) x

/-- **The curvature at earlier times on a compact manifold.** -/
theorem exists_scal_le_backward_of_compactSpace [CompactSpace M]
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {K₀ : ℝ} (hK₀0 : 0 ≤ K₀) (hK₀ : ∀ x, Global.scal g₀ x ≤ K₀) {T : ℝ} (hT : 0 < T)
    (K : ℝ → ℝ → ℝ) :
    ∃ B : ℝ, ∀ T' ∈ Ioc 0 T, ∀ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞
        (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x),
      IsRicciFlowOn g (Icc (-T') 0) → g 0 = g₀ → (∀ t ∈ Icc (-T') 0, IsComplete (g t)) →
      (∀ t ∈ Icc (-T') 0, HasNonnegSectionalCurvature (g t)) →
      (∀ x, ∀ t ∈ Ioo (-T') 0, 0 ≤ Global.lap (g t) (Global.scal (g t)) x +
        2 * Global.ricNormSq (g t) x + Global.scal (g t) x / (t + T')) →
      (∀ t ∈ Icc (-T') 0, ∀ y A B', Global.scal (g t) y ≤ B' →
        ∀ z ∈ Riemannian.ball (g t) y A, Global.scal (g t) z ≤ K B' A) →
      ∀ t ∈ Ioc (-T') 0, ∀ x, Global.scal (g t) x ≤ B := by
  obtain ⟨m₀, htop₀, hd₀⟩ := exists_metricSpace g₀
  subst htop₀
  set D := 12 * (3 * √3 / 2 * (K₀ * T) + 1) * √T
  refine ⟨K (K₀ + 1) (Metric.diam (univ : Set M) + D + 1),
    fun T' hT' g hg hg0 hc hnn hH hK t ht x => ?_⟩
  have htI := Ioc_subset_Icc_self ht
  have : Nonempty M := ⟨x⟩
  -- at some point the curvature is small
  obtain ⟨y, hy⟩ : ∃ y, Global.scal (g t) y < K₀ + 1 := by
    by_contra! hbig
    have hsub : Icc t 0 ⊆ Icc (-T') 0 := Icc_subset_Icc_left htI.1
    have h1 := MaximumPrinciple.le_of_nonneg (u := fun s z => Global.scal (g s) z)
      (u' := fun s z => Global.lap (g s) (Global.scal (g s)) z + 2 * Global.ricNormSq (g s) z)
      (hg.continuousOn_scal.mono (prod_mono hsub subset_rfl))
      (fun s hs z => (hg.hasDerivWithinAt_scal (hsub (Ioc_subset_Icc_self hs)) z).mono
        fun r hr => hsub ⟨hr.1, hr.2.trans hs.2⟩)
      (fun s _ z hz => le_trans (mul_nonneg (by norm_num) (sq_nonneg _))
        (Global.le_deriv_scal_of_isMin (g s) (n := 3) (by norm_num)
          ((Global.contMDiff_scal (g s) z).of_le (WithTop.coe_le_coe.2 le_top)) hz))
      hbig (right_mem_Icc.2 ht.2) x
    rw [hg0] at h1
    linarith [hK₀ x]
  -- the diameter is bounded
  have hKT : ∀ u ∈ Ioc (-T') 0, ∀ z, Global.scal (g u) z * (u - -T') ≤ K₀ * T := fun u hu z => by
    have h1 := scal_mul_sub_le hg (fun v hv => by
      simpa only [sub_neg_eq_add] using hH z v hv) (Ioc_subset_Icc_self hu)
    refine h1.trans ?_
    rw [hg0, zero_sub, neg_neg]
    exact mul_le_mul (hK₀ z) hT'.2 hT'.1.le hK₀0
  have hdist := riemannianEDist_le_add_of_scal_mul_le hg
    (fun u hu => hc u (Ioc_subset_Icc_self hu)) (fun u hu => hnn u (Ioc_subset_Icc_self hu))
    (mul_nonneg hK₀0 hT.le) hKT ht y x
  rw [hg0, hd₀, zero_sub, neg_neg] at hdist
  refine hK t htI y _ (K₀ + 1) hy.le x ?_
  rw [Riemannian.ball, mem_ofPred_eq]
  refine hdist.trans_lt ?_
  rw [← ENNReal.ofReal_add dist_nonneg (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  have h1 : dist y x ≤ Metric.diam (univ : Set M) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ x)
  have h2 : 12 * (3 * √3 / 2 * (K₀ * T) + 1) * √T' ≤ D :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT'.2) (by positivity)
  linarith

/-- **The uniform bound of a limit flow.** -/
theorem exists_scal_le_of_limitFlow
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T : ℝ} (hT : 0 < T)
    (hg : IsRicciFlowOn g (Ioc (-T) 0)) (hc : ∀ t ∈ Ioc (-T) 0, IsComplete (g t))
    (hnn : ∀ t ∈ Ioc (-T) 0, HasNonnegSectionalCurvature (g t))
    (hbdd : ∀ T' < T, ∃ B, ∀ t ∈ Icc (-T') 0, ∀ x, Global.scal (g t) x ≤ B)
    (c Q₀ : ℝ) (K : ℝ → ℝ → ℝ)
    (hK : ∀ t ∈ Ioc (-T) 0, ∀ y A B', Global.scal (g t) y ≤ B' →
      ∀ z ∈ Riemannian.ball (g t) y A, Global.scal (g t) z ≤ K B' A)
    (hsep : NoncompactSpace M → ∀ t ∈ Ioc (-T) 0, ∀ x, Q₀ ≤ Global.scal (g t) x →
      ∃ (S A A' : Set M) (δ : ℝ), IsOpen A ∧
      IsOpen A' ∧ Disjoint A A' ∧ A ∪ A' = Sᶜ ∧ δ ≤ c / √(Global.scal (g t) x) ∧
      (∀ p ∈ S, ∀ q ∈ S, q ∈ Riemannian.ball (g t) p δ) ∧
      (∃ q ∈ S, x ∈ Riemannian.ball (g t) q (c / √(Global.scal (g t) x))) ∧
      (∃ a ∈ A, ∀ q ∈ S, a ∉ Riemannian.ball (g t) q (2 * δ)) ∧
      ∃ b ∈ A', ∀ q ∈ S, b ∉ Riemannian.ball (g t) q (2 * δ)) :
    ∃ B, ∀ t ∈ Ioc (-T) 0, ∀ x, Global.scal (g t) x ≤ B := by
  have h0 : (0 : ℝ) ∈ Ioc (-T) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨K₀, hK₀⟩ := hbdd 0 hT
  have hK₀' : ∀ x, Global.scal (g 0) x ≤ max K₀ 0 := fun x =>
    (hK₀ 0 (by simp) x).trans (le_max_left _ _)
  have hsub : ∀ T' < T, Icc (-T') 0 ⊆ Ioc (-T) 0 := fun T' hT' s hs =>
    ⟨by linarith [hs.1], hs.2⟩
  have hflow : ∀ T' ∈ Ioo 0 T, IsRicciFlowOn g (Icc (-T') 0) := fun T' hT' =>
    hg.mono (hsub T' hT'.2) ordConnected_Icc (nontrivial_of_mem_mem_ne
      (left_mem_Icc.2 (by linarith [hT'.1])) (right_mem_Icc.2 (by linarith [hT'.1]))
      (by linarith [hT'.1]))
  have hharn : ∀ T' ∈ Ioo 0 T, ∀ x, ∀ t ∈ Ioo (-T') 0,
      0 ≤ Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x +
        Global.scal (g t) x / (t + T') := fun T' hT' x =>
    let ⟨_, hB⟩ := hbdd T' hT'.2
    harnack_of_bounded (hflow T' hT') (fun s hs => hc s (hsub T' hT'.2 hs))
      (fun s hs => hnn s (hsub T' hT'.2 hs)) hB x
  have hmid : ∀ t ∈ Ioc (-T) 0, ∃ T' ∈ Ioo 0 T, t ∈ Ioc (-T') 0 := fun t ht => by
    obtain ⟨T', h1, h2⟩ := exists_between (show max 0 (-t) < T from max_lt hT (by linarith [ht.1]))
    exact ⟨T', ⟨(le_max_left _ _).trans_lt h1, h2⟩,
      by linarith [(le_max_right 0 (-t)).trans_lt h1], ht.2⟩
  by_cases hM : CompactSpace M
  · obtain ⟨B, hB⟩ :=
      exists_scal_le_backward_of_compactSpace (g 0) (le_max_right _ _) hK₀' hT K
    refine ⟨B, fun t ht x => ?_⟩
    obtain ⟨T', hT', htT⟩ := hmid t ht
    exact hB T' (Ioo_subset_Ioc_self hT') g (hflow T' hT') rfl
      (fun s hs => hc s (hsub T' hT'.2 hs)) (fun s hs => hnn s (hsub T' hT'.2 hs))
      (hharn T' hT') (fun s hs => hK s (hsub T' hT'.2 hs)) t htT x
  · have hM' : NoncompactSpace M := not_compactSpace_iff.1 hM
    obtain ⟨B, hB⟩ := exists_scal_le_backward (g 0) (hc 0 h0) (hnn 0 h0) (le_max_right _ _)
      hK₀' hT c Q₀ K
    refine ⟨B, fun t ht x => ?_⟩
    obtain ⟨T', hT', htT⟩ := hmid t ht
    exact hB T' (Ioo_subset_Ioc_self hT') g (hflow T' hT') rfl
      (fun s hs => hc s (hsub T' hT'.2 hs)) (fun s hs => hnn s (hsub T' hT'.2 hs))
      (hharn T' hT') (fun s hs => hK s (hsub T' hT'.2 hs))
      (fun s hs => hsep hM' s (hsub T' hT'.2 hs)) t (Ioc_subset_Icc_self htT) x

end Riemannian.Surgery
