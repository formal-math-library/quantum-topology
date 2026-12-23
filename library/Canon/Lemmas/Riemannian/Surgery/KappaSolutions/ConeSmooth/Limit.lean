/-
Limits of functions that are nearly quadratic along geodesics.
-/
import Canon.Lemmas.Riemannian.Geodesic.Perturbation
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeSmooth.Coordinate

/-!
# A limit of nearly conical charts is conical

If functions on converging metrics interpolate along geodesics as half squared distances in a
plane, up to errors that tend to zero, then their limit does so exactly along the geodesics of the
limit metric.  The geodesics of the metrics with the initial data of a given one of the limit
converge to it, so the law passes to the limit.

* `Riemannian.IsQuadraticAlongGeodesics.of_tendsto`: the limit function is quadratic along
  geodesics, hence smooth with the limit metric as Hessian.
-/

open Set Filter Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The interpolation law passes to limits.** The functions `F k` converge uniformly on compact
sets, the metrics `G k` in value and with their Christoffel symbols; along each geodesic of `G k`
in `V` the law holds up to an error that tends to zero. -/
theorem IsQuadraticAlongGeodesics.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {G : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {V : Set E}
    {F : ι → E → ℝ} {f : E → ℝ} (hg : IsMetricOn g V) (hG : ∀ᶠ k in l, IsMetricOn (G k) V)
    (hΓ : ∀ K ⊆ V, IsCompact K →
      TendstoUniformlyOn (fun k => christoffelCLM (G k)) (christoffelCLM g) l K)
    (hval : ∀ y ∈ V, Tendsto (fun k => G k y) l (𝓝 (g y)))
    (hF : ∀ K ⊆ V, IsCompact K → TendstoUniformlyOn F f l K) (hf : ContinuousOn f V)
    (hq : ∀ ε > 0, ∀ᶠ k in l, ∀ c J, IsGeodesicOn (G k) V c J → IsPreconnected J →
      Icc (0 : ℝ) 1 ⊆ J → ∀ t ∈ Icc (0 : ℝ) 1, |F k (c t) - ((1 - t) * F k (c 0) +
        t * F k (c 1) - t * (1 - t) / 2 * G k (c 0) (deriv c 0) (deriv c 0))| ≤ ε) :
    IsQuadraticAlongGeodesics g V f := by
  intro c J hc hJp hJ t ht
  -- a compact interval of times around `[0, 1]`
  obtain ⟨a, ha, hb⟩ : ∃ a > 0, Icc (-a) (1 + a) ⊆ J := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_cthickening_subset_open
      hc.isOpen hJ
    refine ⟨δ, hδ, fun s hs => hsub ?_⟩
    rcases le_total s 0 with h | h
    · exact mem_cthickening_of_dist_le s 0 δ _ (left_mem_Icc.2 zero_le_one)
        (by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hs.1], by linarith⟩)
    rcases le_total s 1 with h1 | h1
    · exact self_subset_cthickening _ ⟨h, h1⟩
    · exact mem_cthickening_of_dist_le s 1 δ _ (right_mem_Icc.2 zero_le_one)
        (by rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith [hs.2]⟩)
  have hcK : IsCompact (c '' Icc (-a) (1 + a)) := isCompact_Icc.image_of_continuousOn fun s hs =>
    (hc.hasDerivAt s (hb hs)).continuousAt.continuousWithinAt
  have hcV : c '' Icc (-a) (1 + a) ⊆ V := by
    rintro _ ⟨s, hs, rfl⟩
    exact hc.mem s (hb hs)
  obtain ⟨δ, hδ, hδV⟩ := hcK.exists_cthickening_subset_open hg.isOpen hcV
  set P := cthickening δ (c '' Icc (-a) (1 + a))
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  set η := ε / 8
  have hη : 0 < η := by positivity
  have hIcc : Icc (0 : ℝ) 1 ⊆ Icc (-a) (1 + a) := Icc_subset_Icc (by linarith) (by linarith)
  -- continuity of the limit on the compact neighbourhood
  obtain ⟨ρ, hρ, hρf⟩ := Metric.uniformContinuousOn_iff.1
    (hcK.cthickening.uniformContinuousOn_of_continuous (hf.mono hδV)) η hη
  have h0 : ∀ᶠ k in l, |G k (c 0) (deriv c 0) (deriv c 0) - g (c 0) (deriv c 0) (deriv c 0)| ≤ η := by
    have h : Tendsto (fun k => G k (c 0) (deriv c 0) (deriv c 0)) l
        (𝓝 (g (c 0) (deriv c 0) (deriv c 0))) :=
      (((ContinuousLinearMap.apply ℝ ℝ (deriv c 0)).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (deriv c 0)).continuous).tendsto _).comp
          (hval (c 0) (hc.mem 0 (hJ (left_mem_Icc.2 zero_le_one))))
    exact (Metric.tendsto_nhds.1 h η hη).mono fun k hk => by rw [← Real.dist_eq]; exact hk.le
  obtain ⟨k, hkq, hkG, hkF, c', hc', hc0, hd0, hnear⟩ := ((hq η hη).and (h0.and
    ((Metric.tendstoUniformlyOn_iff.1 (hF P hδV hcK.cthickening) η hη).and
      (hc.eventually_exists_near hg hG hΓ (neg_nonpos.2 ha.le) (by linarith) hb
        (lt_min hδ (half_pos hρ)))))).exists
  have hmem : ∀ s ∈ Icc (-a) (1 + a), c' s ∈ P ∧ |F k (c' s) - f (c s)| ≤ 2 * η := fun s hs => by
    have h1 : c' s ∈ P := mem_cthickening_of_dist_le _ (c s) _ _ ⟨s, hs, rfl⟩
      ((hnear s hs).trans (min_le_left _ _))
    refine ⟨h1, ?_⟩
    have h2 := hkF _ h1
    have h3 := hρf _ h1 _ (self_subset_cthickening _ ⟨s, hs, rfl⟩)
      (lt_of_le_of_lt ((hnear s hs).trans (min_le_right _ _)) (half_lt_self hρ))
    rw [Real.dist_eq] at h2 h3
    rw [abs_sub_comm] at h2
    exact le_trans (abs_sub_le _ (f (c' s)) _) (by linarith)
  have h := hkq c' (Ioo (-a) (1 + a)) hc' isPreconnected_Ioo
    (Icc_subset_Ioo (by linarith) (by linarith)) t ht
  rw [hc0, hd0 ⟨by linarith, by linarith⟩] at h
  have e0 := (hmem 0 (hIcc (left_mem_Icc.2 zero_le_one))).2
  rw [hc0] at e0
  have e1 := (hmem 1 (hIcc (right_mem_Icc.2 zero_le_one))).2
  have et := (hmem t (hIcc ht)).2
  rw [abs_le] at h hkG e0 e1 et ⊢
  have m0 := mul_le_mul_of_nonneg_left e0.2 (sub_nonneg.2 ht.2)
  have m0' := mul_le_mul_of_nonneg_left e0.1 (sub_nonneg.2 ht.2)
  have m1 := mul_le_mul_of_nonneg_left e1.2 ht.1
  have m1' := mul_le_mul_of_nonneg_left e1.1 ht.1
  have hw : 0 ≤ t * (1 - t) / 2 := div_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) zero_le_two
  have hw1 : t * (1 - t) / 2 ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  have mv := mul_le_mul_of_nonneg_left hkG.2 hw
  have mv' := mul_le_mul_of_nonneg_left hkG.1 hw
  have mw := mul_le_mul_of_nonneg_right hw1 hη.le
  have he : ε = 8 * η := by simp only [η]; ring
  constructor <;> linarith

end Riemannian
