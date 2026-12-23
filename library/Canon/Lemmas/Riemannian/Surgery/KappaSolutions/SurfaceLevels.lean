/-
The distribution of volume over the levels of a function whose gradient and Laplacian depend on
the level alone.
-/
import Canon.Lemmas.Riemannian.Global.CompactSupport
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volume between levels

Let `L` be a smooth function on a Riemannian manifold, `J` an open interval over which `L` is
proper, and `y` a smooth positive function on `J` with `|dL|² = y(L)` and `ΔL = y'(L)` over `J`.

* `Riemannian.Global.integral_deriv_comp_eq_zero`: `∫ ψ'(L) = 0` for every `ψ` with compact
  support in `J`.
* `Riemannian.Global.exists_measure_levels_eq`: the volume between two levels in `J` is a constant
  times their difference.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {L : M → ℝ} {y : ℝ → ℝ} {J : Set ℝ}

/-- If `|dL|² = y(L)` and `ΔL = y'(L)` over `J`, then `∫ ψ'(L) = 0` for every `ψ` with compact
support in `J`. -/
theorem integral_deriv_comp_eq_zero (hJ : IsOpen J) (hL : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ L)
    (hy : ContDiffOn ℝ ∞ y J) (hpos : ∀ s ∈ J, 0 < y s)
    (hgrad : ∀ x, L x ∈ J → gradInner g L L x = y (L x))
    (hlap : ∀ x, L x ∈ J → lap g L x = deriv y (L x))
    (hproper : ∀ K : Set ℝ, IsCompact K → K ⊆ J → IsCompact (L ⁻¹' K))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψJ : tsupport ψ ⊆ J) :
    ∫ x, deriv ψ (L x) ∂(Riemannian.volumeMeasure g) = 0 := by
  set F : ℝ → ℝ := fun s => ψ s / y s
  have hF0 : ∀ s ∉ tsupport ψ, F =ᶠ[𝓝 s] fun _ => 0 := fun s hs =>
    (notMem_tsupport_iff_eventuallyEq.1 hs).mono fun r hr => by simp [F, hr]
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ tsupport ψ
    · exact hψ.contDiffAt.div (hy.contDiffAt (hJ.mem_nhds (hψJ hs))) (hpos s (hψJ hs)).ne'
    · exact contDiffAt_const.congr_of_eventuallyEq (hF0 s hs)
  have hFL : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F ∘ L) := hF.contMDiff.comp hL
  have hFc : HasCompactSupport (F ∘ L) :=
    HasCompactSupport.intro (hproper _ hψc hψJ) fun x hx => (hF0 (L x) hx).self_of_nhds
  -- the differential of `F ∘ L`
  have hd : ∀ x, gradInner g (F ∘ L) L x = deriv F (L x) * gradInner g L L x := fun x => by
    have hLd := contDiffAt_comp_symm (k := ∞) le_rfl (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
      (mem_chart_source _ x) (hL x)
    have hval : (L ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) = L x := by
      simp [chartPt]
    have hG : HasDerivAt F (deriv F (L x))
        ((L ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x)) := by
      rw [hval]
      exact (hF.differentiable (by simp) (L x)).hasDerivAt
    exact Coord.gradInner_comp_left (hLd.differentiableAt (by simp)) hG
  have hgreen := integral_mul_lap_of_hasCompactSupport g hFL hFc hL
  have hpt : ∀ x, deriv ψ (L x) = (F ∘ L) x * lap g L x + gradInner g (F ∘ L) L x := fun x => by
    rw [hd]
    by_cases hx : L x ∈ tsupport ψ
    · have hm := hψJ hx
      have hyd : DifferentiableAt ℝ y (L x) :=
        (hy.contDiffAt (hJ.mem_nhds hm)).differentiableAt (by simp)
      have hFy : ψ =ᶠ[𝓝 (L x)] fun s => F s * y s :=
        (hJ.eventually_mem hm).mono fun s hs => by simp [F, (hpos s hs).ne']
      rw [hgrad x hm, hlap x hm, hFy.deriv_eq,
        deriv_fun_mul (hF.differentiable (by simp) _) hyd, Function.comp_apply]
      ring
    · have e1 : deriv ψ (L x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_deriv_subset h)
      have e2 : deriv F (L x) = 0 := by rw [(hF0 _ hx).deriv_eq, deriv_const]
      rw [e1, e2, Function.comp_apply, (hF0 _ hx).self_of_nhds]
      ring
  have hi1 := integrable_of_hasCompactSupport g
    (hFL.continuous.mul (contMDiff_lap g hL).continuous) hFc.mul_right
  have hi2 := integrable_of_hasCompactSupport g (contMDiff_gradInner g hFL hL).continuous
    (HasCompactSupport.intro hFc.isCompact fun x hx => gradInner_eq_zero_of_notMem_tsupport g L hx)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add (f := fun x => (F ∘ L) x * lap g L x)
    hi1 hi2, hgreen]
  ring

/-- **Volume between levels.** If `|dL|² = y(L)` and `ΔL = y'(L)` over `J`, the volume between two
levels in `J` is a constant times their difference. -/
theorem exists_measure_levels_eq (hJ : IsOpen J) (hJc : J.OrdConnected) (hJne : J.Nonempty)
    (hL : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ L) (hy : ContDiffOn ℝ ∞ y J) (hpos : ∀ s ∈ J, 0 < y s)
    (hgrad : ∀ x, L x ∈ J → gradInner g L L x = y (L x))
    (hlap : ∀ x, L x ∈ J → lap g L x = deriv y (L x))
    (hproper : ∀ K : Set ℝ, IsCompact K → K ⊆ J → IsCompact (L ⁻¹' K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, s ≤ t → Icc s t ⊆ J →
      (Riemannian.volumeMeasure g).real (L ⁻¹' Icc s t) = C * (t - s) := by
  set μ := Riemannian.volumeMeasure g
  obtain ⟨c₀, hc₀⟩ := hJne
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds hc₀)
  set b₀ : ContDiffBump c₀ := ⟨r₀ / 2, r₀, half_pos hr₀, half_lt_self hr₀⟩
  set C := ∫ x, b₀.normed volume (L x) ∂μ
  have hb₀J : tsupport (b₀.normed volume) ⊆ J := by
    rw [b₀.tsupport_normed_eq]
    exact hball
  -- every test function sees `C` times Lebesgue measure
  have hkey : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
      ∫ x, φ (L x) ∂μ = C * ∫ s, φ s := by
    intro φ hφ hφc hφJ
    set A := ∫ s, φ s
    set h : ℝ → ℝ := fun s => φ s - A * b₀.normed volume s with hh
    have hhs : ContDiff ℝ ∞ h := hφ.sub (contDiff_const.mul b₀.contDiff_normed)
    set K := tsupport φ ∪ tsupport (b₀.normed volume)
    have hK : IsCompact K := hφc.isCompact.union b₀.hasCompactSupport_normed.isCompact
    have hKJ : K ⊆ J := union_subset hφJ hb₀J
    have hh0 : ∀ s ∉ K, h s = 0 := fun s hs => by
      simp [hh, image_eq_zero_of_notMem_tsupport fun hm => hs (Or.inl hm),
        image_eq_zero_of_notMem_tsupport fun hm => hs (Or.inr hm)]
    -- an interval in `J` around `K`
    obtain ⟨p, q, hpq, hIJ, hKI⟩ : ∃ p q, p ≤ q ∧ Icc p q ⊆ J ∧ K ⊆ Icc p q := by
      have hne : K.Nonempty := ⟨c₀, Or.inr (subset_tsupport _ (by
        rw [b₀.support_normed_eq]
        exact Metric.mem_ball_self hr₀))⟩
      obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne continuousOn_id
      obtain ⟨q, hq, hqmax⟩ := hK.exists_isMaxOn hne continuousOn_id
      exact ⟨p, q, hpmin hq, hJc.out (hKJ hp) (hKJ hq), fun s hs => ⟨hpmin hs, hqmax hs⟩⟩
    have hhi : Integrable h :=
      hhs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hh0)
    have htot : ∫ s, h s = 0 := by
      simp only [hh]
      rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφc)
        (b₀.integrable_normed.const_mul A), integral_const_mul, b₀.integral_normed]
      simp [A]
    have hp0 : h p = 0 :=
      closure_minimal (s := Iio p) (fun r hr => hh0 r fun hm => (hKI hm).1.not_gt hr)
        (isClosed_eq hhs.continuous continuous_const) (by rw [closure_Iio]; exact self_mem_Iic)
    set ψ : ℝ → ℝ := fun s => ∫ r in p..s, h r
    have hψd : ∀ s, HasDerivAt ψ (h s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right (hhs.continuous.intervalIntegrable _ _)
        hhs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hhs.continuous.continuousAt
    have hψ0 : ∀ s ∉ Icc p q, ψ s = 0 := by
      intro s hs
      rcases not_and_or.1 hs with hs | hs
      · have : ∀ r ∈ uIcc p s, h r = 0 ∨ r = p := fun r hr => by
          rw [uIcc_of_ge (not_le.1 hs).le] at hr
          rcases hr.2.eq_or_lt with e | e
          · exact Or.inr e
          · exact Or.inl (hh0 r fun hm => (hKI hm).1.not_gt e)
        refine intervalIntegral.integral_zero_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with r hr hr'
        exact (this r (uIoc_subset_uIcc hr')).resolve_right hr
      · have e : ψ s = ∫ r, h r := by
          refine intervalIntegral.integral_eq_integral_of_support_subset fun r hr => ?_
          have hr' : r ∈ K := by_contra fun hm => hr (hh0 r hm)
          refine ⟨lt_of_le_of_ne (hKI hr').1 ?_, (hKI hr').2.trans (not_le.1 hs).le⟩
          rintro rfl
          exact hr hp0
        rw [e, htot]
    have hψ : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.2 ⟨fun s => (hψd s).differentiableAt, by
      rw [show deriv ψ = h from funext fun s => (hψd s).deriv]
      exact hhs⟩
    have hψsub : tsupport ψ ⊆ Icc p q :=
      closure_minimal (fun s hs => by_contra fun hm => hs (hψ0 s hm)) isClosed_Icc
    have hzero := integral_deriv_comp_eq_zero g hJ hL hy hpos hgrad hlap hproper hψ
      (HasCompactSupport.intro isCompact_Icc hψ0) (hψsub.trans hIJ)
    simp only [fun s => (hψd s).deriv, hh] at hzero
    have hic : ∀ {u : ℝ → ℝ}, Continuous u → HasCompactSupport u → tsupport u ⊆ J →
        Integrable (fun x => u (L x)) μ := fun {u} hu huc huJ =>
      integrable_of_hasCompactSupport g (hu.comp hL.continuous)
        (HasCompactSupport.intro (hproper _ huc huJ) fun x hx =>
          image_eq_zero_of_notMem_tsupport (f := u) hx)
    rw [integral_sub (hic hφ.continuous hφc hφJ)
      ((hic b₀.continuous_normed b₀.hasCompactSupport_normed hb₀J).const_mul A),
      integral_const_mul] at hzero
    linarith
  refine ⟨C, integral_nonneg fun x => b₀.nonneg_normed _, fun s t hst hIJ => ?_⟩
  have hmeas : MeasurableSet (L ⁻¹' Icc s t) := hL.continuous.measurable measurableSet_Icc
  have hfin : ∀ K : Set ℝ, IsCompact K → K ⊆ J → μ (L ⁻¹' K) < ⊤ := fun K hK hKJ =>
    volumeMeasure_compact_lt_top g (hproper K hK hKJ)
  set m := (s + t) / 2 with hm
  set w := (t - s) / 2 with hw
  obtain ⟨δ, hδ, hδJ⟩ : ∃ δ > 0, Icc (s - δ) (t + δ) ⊆ J := by
    obtain ⟨δ₁, h1, h1'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds (hIJ ⟨le_rfl, hst⟩))
    obtain ⟨δ₂, h2, h2'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds (hIJ ⟨hst, le_rfl⟩))
    refine ⟨min δ₁ δ₂, lt_min h1 h2, fun r hr => ?_⟩
    have hs' : s - min δ₁ δ₂ ∈ J := h1' (by simp [abs_of_pos (lt_min h1 h2)])
    have ht' : t + min δ₁ δ₂ ∈ J := h2' (by simp [abs_of_pos (lt_min h1 h2)])
    exact hJc.out hs' ht' hr
  have hupper : ∀ ε, 0 < ε → ε ≤ δ → μ.real (L ⁻¹' Icc s t) ≤ C * (t - s + 2 * ε) := by
    intro ε hε hεδ
    set b : ContDiffBump m := ⟨w + ε / 2, w + ε, by linarith, by linarith⟩
    have hbJ : tsupport b ⊆ J := by
      rw [b.tsupport_eq, Real.closedBall_eq_Icc]
      exact (Icc_subset_Icc (by simp [b, hm, hw]; linarith) (by simp [b, hm, hw]; linarith)).trans hδJ
    have hle : ∀ x, (L ⁻¹' Icc s t).indicator (fun _ => (1 : ℝ)) x ≤ b (L x) := fun x => by
      by_cases hx : x ∈ L ⁻¹' Icc s t
      · rw [indicator_of_mem hx, b.one_of_mem_closedBall]
        rw [Real.closedBall_eq_Icc]
        obtain ⟨h1, h2⟩ := hx
        constructor <;> simp [b, hm, hw] <;> linarith
      · rw [indicator_of_notMem hx]
        exact b.nonneg
    have h1 : μ.real (L ⁻¹' Icc s t) ≤ ∫ x, b (L x) ∂μ := by
      rw [← integral_indicator_one hmeas]
      exact integral_mono ((integrable_indicator_iff hmeas).2
        (integrableOn_const (hfin _ isCompact_Icc hIJ).ne))
        (integrable_of_hasCompactSupport g (b.continuous.comp hL.continuous)
          (HasCompactSupport.intro (hproper _ b.hasCompactSupport hbJ) fun x hx =>
            image_eq_zero_of_notMem_tsupport (f := (b : ℝ → ℝ)) hx)) hle
    rw [hkey b b.contDiff b.hasCompactSupport hbJ] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ((b.integral_le_measure_closedBall volume).trans ?_)
      (integral_nonneg fun x => b₀.nonneg_normed _))
    simp [measureReal_def, Real.volume_closedBall, b, hw]
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hlower : ∀ ε, 0 < ε → ε < w → C * (t - s - 2 * ε) ≤ μ.real (L ⁻¹' Icc s t) := by
    intro ε hε hεw
    set b : ContDiffBump m := ⟨w - ε, w, by linarith, by linarith⟩
    have hsub : Metric.closedBall m b.rOut ⊆ Icc s t := by
      rw [Real.closedBall_eq_Icc]
      exact Icc_subset_Icc (by simp [b, hm, hw]; linarith) (by simp [b, hm, hw]; linarith)
    have hbJ : tsupport b ⊆ J := b.tsupport_eq.le.trans (hsub.trans hIJ)
    have hle : ∀ x, b (L x) ≤ (L ⁻¹' Icc s t).indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hx : x ∈ L ⁻¹' Icc s t
      · rw [indicator_of_mem hx]
        exact b.le_one
      · rw [indicator_of_notMem hx]
        exact le_of_eq (image_eq_zero_of_notMem_tsupport fun h => hx (hsub (b.tsupport_eq.le h)))
    have h1 : ∫ x, b (L x) ∂μ ≤ μ.real (L ⁻¹' Icc s t) := by
      rw [← integral_indicator_one hmeas]
      exact integral_mono (integrable_of_hasCompactSupport g (b.continuous.comp hL.continuous)
        (HasCompactSupport.intro (hproper _ b.hasCompactSupport hbJ) fun x hx =>
          image_eq_zero_of_notMem_tsupport (f := (b : ℝ → ℝ)) hx))
        ((integrable_indicator_iff hmeas).2 (integrableOn_const (hfin _ isCompact_Icc hIJ).ne)) hle
    rw [hkey b b.contDiff b.hasCompactSupport hbJ] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (b.measure_closedBall_le_integral volume))
      (integral_nonneg fun x => b₀.nonneg_normed _)) h1
    simp [measureReal_def, Real.volume_closedBall, b, hw]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have hC : (0 : ℝ) ≤ C := integral_nonneg fun x => b₀.nonneg_normed _
  have hub : μ.real (L ⁻¹' Icc s t) ≤ C * (t - s) := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε' : 0 < min δ (ε / (2 * C + 1) / 2) := lt_min hδ (by positivity)
    have := hupper _ hε' (min_le_left _ _)
    have h2 : min δ (ε / (2 * C + 1) / 2) * (2 * C + 1) < ε := by
      calc _ ≤ ε / (2 * C + 1) / 2 * (2 * C + 1) := by gcongr; exact min_le_right _ _
        _ < ε := by field_simp; norm_num
    nlinarith [hε'.le]
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [sub_self, mul_zero] at hub ⊢
    exact le_antisymm hub measureReal_nonneg
  refine le_antisymm hub (le_of_forall_pos_lt_add fun ε hε => ?_)
  have hε' : 0 < min (w / 2) (ε / (2 * C + 1) / 2) := lt_min (by simp [hw]; linarith) (by positivity)
  have := hlower _ hε' (lt_of_le_of_lt (min_le_left _ _) (by simp [hw]; linarith))
  have h2 : min (w / 2) (ε / (2 * C + 1) / 2) * (2 * C + 1) < ε := by
    calc _ ≤ ε / (2 * C + 1) / 2 * (2 * C + 1) := by gcongr; exact min_le_right _ _
      _ < ε := by field_simp; norm_num
  nlinarith [hε'.le]

end Global

end Riemannian
