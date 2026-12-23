/-
Geodesics of nearby metrics with the same initial data.
-/
import Canon.Lemmas.Riemannian.Geodesic.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Geodesics depend continuously on the metric

`Riemannian.IsGeodesicOn.eventually_exists_near`: if the Christoffel symbols of the metrics `G k`
tend to those of `g` uniformly on compact sets, then a geodesic of `g` on a compact interval is
approximated, uniformly, by geodesics of the `G k` with the same initial data.

The geodesic field of `G k` is cut off outside a compact neighbourhood of the given trajectory, so
that it has a flow, and Grönwall's inequality compares the flow lines with the trajectory.
-/

open Set Filter Metric
open scoped ContDiff Topology Manifold NNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A field that is smooth on an open set, cut off by a function supported in it, is smooth. -/
theorem contDiff_smul_geodesicField {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : IsMetricOn g U)
    {χ : E × E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U ×ˢ univ) :
    ContDiff ℝ ∞ fun z => χ z • geodesicField g z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ U ×ˢ (univ : Set E)
  · exact hχ.contDiffAt.smul
      ((contDiffOn_geodesicField hg).contDiffAt ((hg.isOpen.prod isOpen_univ).mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hz (hs h)] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]

/-- **Geodesics depend continuously on the metric.** -/
theorem IsGeodesicOn.eventually_exists_near {ι : Type*} {l : Filter ι}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {G : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {c : ℝ → E}
    {J : Set ℝ} (hc : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hG : ∀ᶠ k in l, IsMetricOn (G k) U)
    (hΓ : ∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun k => christoffelCLM (G k)) (christoffelCLM g) l K)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hJ : Icc a b ⊆ J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∃ c' : ℝ → E, IsGeodesicOn (G k) U c' (Ioo a b) ∧ c' 0 = c 0 ∧
      (0 ∈ Ioo a b → deriv c' 0 = deriv c 0) ∧ ∀ t ∈ Icc a b, dist (c' t) (c t) ≤ ε := by
  have hcc : ContinuousOn c J := fun t ht => (hc.hasDerivAt t ht).continuousAt.continuousWithinAt
  have hcd : ContinuousOn (deriv c) J :=
    fun t ht => (hc.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt
  set z : ℝ → E × E := fun t => (c t, deriv c t)
  have hz : ∀ t ∈ J, HasDerivAt z (geodesicField g (z t)) t := fun t ht => by
    simpa [geodesicField, z] using (hc.hasDerivAt t ht).prodMk (hc.hasDerivAt_deriv t ht)
  -- a cut-off around the trajectory
  set A := z '' Icc a b
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn ((hcc.prodMk hcd).mono hJ)
  have hAU : A ⊆ U ×ˢ (univ : Set E) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hc.mem t (hJ ht), trivial⟩
  obtain ⟨L, hL, hAL, hLU⟩ := exists_compact_between hA (hg.isOpen.prod isOpen_univ) hAU
  obtain ⟨δ, hδ, hδL⟩ := hA.exists_cthickening_subset_open isOpen_interior hAL
  have hA' : IsCompact (cthickening δ A) := hA.cthickening
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) 𝓘(ℝ, E × E)
    isOpen_interior hA'.isClosed hδL
  have hts : tsupport χ ⊆ L := closure_minimal (hχs.trans_subset interior_subset) hL.isClosed
  have hsupp : HasCompactSupport χ := hL.of_isClosed_subset (isClosed_tsupport χ) hts
  set X : E × E → E × E := fun w => χ w • geodesicField g w
  have hXs : ContDiff ℝ ∞ X := contDiff_smul_geodesicField hg hχ.contDiff (hts.trans hLU)
  obtain ⟨K, hK⟩ := (hXs.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)
    ).lipschitzWith_of_hasCompactSupport hsupp.smul_right one_ne_zero
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (f := fun w : E × E => ‖w.2‖ ^ 2)
    (Continuous.continuousOn (by fun_prop))
  set P := Prod.fst '' L
  have hP : IsCompact P := hL.image continuous_fst
  have hPU : P ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hLU hw).1
  -- the tolerance of the fields
  set T := max (-a) b
  have hlim : Tendsto (fun η => gronwallBound 0 K (η + 0) T) (𝓝 0) (𝓝 0) := by
    have := (gronwallBound_continuous_ε 0 K T).tendsto 0
    rw [gronwallBound_ε0, zero_mul] at this
    simpa using this
  obtain ⟨η, hη, hηε⟩ := ((Filter.Eventually.exists_gt
    (hlim.eventually (Iio_mem_nhds (lt_min hε hδ)))))
  filter_upwards [hG, Metric.tendstoUniformlyOn_iff.1 (hΓ P hPU hP) (η / (max C 0 + 1))
    (by positivity)] with k hk hkΓ
  set Y : E × E → E × E := fun w => χ w • geodesicField (G k) w
  obtain ⟨Θ, -, hΘ0, hΘd, -, -⟩ := SmoothFlow.exists_contDiff_flow
    (contDiff_smul_geodesicField hk hχ.contDiff (hts.trans hLU)) hsupp.smul_right
  set u : ℝ → E × E := fun t => Θ t (c 0, deriv c 0)
  have hu : ∀ t, HasDerivAt u (Y (u t)) t := fun t => hΘd t _
  have herr : ∀ w, dist (Y w) (X w) ≤ η := fun w => by
    by_cases hw : w ∈ L
    · rw [dist_eq_norm, show Y w - X w = χ w • (geodesicField (G k) w - geodesicField g w) from
        (smul_sub _ _ _).symm, norm_smul]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
      · have := hχr (mem_range_self w)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]
        exact this.2
      simp only [geodesicField, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
      rw [max_eq_right (norm_nonneg _), show -christoffelCLM (G k) w.1 w.2 w.2 -
        -christoffelCLM g w.1 w.2 w.2 = (christoffelCLM g w.1 - christoffelCLM (G k) w.1) w.2 w.2
        from by simp [neg_add_eq_sub]]
      have h1 := (hkΓ w.1 ⟨w, hw, rfl⟩).le
      rw [dist_eq_norm] at h1
      have h2 : ‖w.2‖ ^ 2 ≤ max C 0 + 1 := by
        have := hC w hw
        rw [norm_pow, norm_norm] at this
        linarith [le_max_left C 0]
      calc ‖(christoffelCLM g w.1 - christoffelCLM (G k) w.1) w.2 w.2‖
          ≤ ‖christoffelCLM g w.1 - christoffelCLM (G k) w.1‖ * ‖w.2‖ * ‖w.2‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ η / (max C 0 + 1) * (max C 0 + 1) := by
            rw [mul_assoc, ← sq]
            exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = η := by field_simp
    · simp [Y, X, image_eq_zero_of_notMem_tsupport fun h => hw (hts h), hη.le]
  -- on the trajectory the cut-off field is the geodesic field
  have hone : ∀ w ∈ cthickening δ A, χ w = 1 := fun w hw => (hχ1 w).1 hw
  have hzA : ∀ t ∈ Icc a b, X (z t) = geodesicField g (z t) := fun t ht => by
    simp [X, hone (z t) (self_subset_cthickening _ ⟨t, ht, rfl⟩)]
  have hbound : ∀ t, gronwallBound 0 K (η + 0) t ≤ gronwallBound 0 K (η + 0) T ∨ T < t :=
    fun t => (le_or_gt t T).imp (gronwallBound_mono le_rfl (by linarith) K.coe_nonneg ·) id
  have hclose : ∀ t ∈ Icc a b, dist (u t) (z t) ≤ min ε δ := fun t ht => by
    refine le_trans ?_ (show gronwallBound 0 K (η + 0) T ≤ min ε δ from le_of_lt hηε)
    rcases le_total 0 t with h | h
    · refine (dist_le_of_approx_trajectories_ODE (v := fun _ => X) (K := K) (fun _ => hK)
        (fun s _ => (hu s).continuousAt.continuousWithinAt)
        (fun s _ => (hu s).hasDerivWithinAt) (fun s _ => herr (u s))
        (fun s hs => (hz s (hJ ⟨ha.trans hs.1, hs.2⟩)).continuousAt.continuousWithinAt)
        (fun s hs => (hz s (hJ ⟨ha.trans hs.1, hs.2.le⟩)).hasDerivWithinAt)
        (fun s hs => (dist_eq_zero.2 (hzA s ⟨ha.trans hs.1, hs.2.le⟩).symm).le)
        (by simp [u, z, hΘ0]) t ⟨h, ht.2⟩).trans ((hbound _).resolve_right ?_)
      rw [sub_zero]
      exact not_lt.2 (ht.2.trans (le_max_right _ _))
    · have hneg : ∀ {γ : ℝ → E × E} {d : E × E} {s : ℝ}, HasDerivAt γ d (-s) →
          HasDerivAt (fun r => γ (-r)) (-d) s := fun {γ d s} hd => by
        simpa [Function.comp_def] using hd.scomp s (hasDerivAt_neg s)
      have := (dist_le_of_approx_trajectories_ODE (v := fun _ w => -X w) (K := K)
        (fun _ => hK.neg) (f := fun r => u (-r)) (g := fun r => z (-r)) (δ := 0) (a := 0) (b := -a)
        (fun s _ => (hneg (hu _)).continuousAt.continuousWithinAt)
        (fun s _ => (hneg (hu _)).hasDerivWithinAt)
        (fun s _ => by rw [dist_neg_neg]; exact herr _)
        (fun s hs => (hneg (hz _ (hJ ⟨by linarith [hs.2], by linarith [hs.1]⟩))).continuousAt.continuousWithinAt)
        (fun s hs => (hneg (hz _ (hJ ⟨by linarith [hs.2], by linarith [hs.1]⟩))).hasDerivWithinAt)
        (fun s hs => by
          rw [dist_neg_neg]
          exact (dist_eq_zero.2 (hzA _ ⟨by linarith [hs.2], by linarith [hs.1]⟩).symm).le)
        (by simp [u, z, hΘ0]) (-t) ⟨by linarith, by linarith [ht.1]⟩)
      simp only [neg_neg, sub_zero] at this
      exact this.trans ((hbound _).resolve_right (not_lt.2 (le_trans (by linarith [ht.1])
        (le_max_left _ _))))
  have huA : ∀ t ∈ Icc a b, u t ∈ cthickening δ A := fun t ht =>
    mem_cthickening_of_dist_le _ (z t) _ _ ⟨t, ht, rfl⟩ ((hclose t ht).trans (min_le_right _ _))
  set c' : ℝ → E := fun t => (u t).1
  have hc' : ∀ t ∈ Icc a b, HasDerivAt c' (u t).2 t ∧
      HasDerivAt (fun t => (u t).2) (-christoffel (G k) (c' t) (u t).2 (u t).2) t := fun t ht => by
    have h := hu t
    simp only [Y, hone _ (huA t ht), one_smul] at h
    exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h⟩
  have hd : ∀ t ∈ Ioo a b, deriv c' t = (u t).2 := fun t ht =>
    (hc' t (Ioo_subset_Icc_self ht)).1.deriv
  refine ⟨c', ⟨isOpen_Ioo, fun t ht => ?_, fun t ht =>
    (hc' t (Ioo_subset_Icc_self ht)).1.differentiableAt.hasDerivAt, fun t ht => ?_⟩,
    by simp [c', u, hΘ0], fun h0 => by rw [hd 0 h0]; simp [u, hΘ0],
    fun t ht => (le_max_left _ _).trans ((hclose t ht).trans (min_le_left _ _))⟩
  · exact (hLU (interior_subset (hδL (huA t (Ioo_subset_Icc_self ht))))).1
  · rw [hd t ht]
    exact (hc' t (Ioo_subset_Icc_self ht)).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hd)

end Riemannian
