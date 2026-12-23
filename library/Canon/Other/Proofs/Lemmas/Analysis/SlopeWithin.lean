import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dividing a smooth function by a coordinate, up to the edge

An integral over the unit interval of a family which is smooth within a convex set is smooth
within that set. So a function which is smooth within a strip `0 ≤ t < ε` and vanishes on the
line `t = 0` is `t` times a function which is smooth within the strip, whose value on the line is
the derivative in `t`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative within a closed convex set of an integral over the unit interval is the
integral of the derivative. -/
theorem hasFDerivWithinAt_integral_unitInterval {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {K : Set E} (hK : Convex ℝ K) {F : E × ℝ → G} {F' : E × ℝ → E →L[ℝ] G}
    (hF : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1)) (hF' : ContinuousOn F' (K ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ K, ∀ u ∈ Icc (0 : ℝ) 1,
      HasFDerivWithinAt (fun y => F (y, u)) (F' (x, u)) K x) {x : E} (hx : x ∈ K) :
    HasFDerivWithinAt (fun y => ∫ u in (0 : ℝ)..1, F (y, u))
      (∫ u in (0 : ℝ)..1, F' (x, u)) K x := by
  have hsub : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hint : ∀ y ∈ K, IntervalIntegrable (fun u => F (y, u)) volume 0 1 := fun y hy =>
    ContinuousOn.intervalIntegrable (hsub ▸ hF.comp (Continuous.prodMk_right y).continuousOn
      fun u hu => ⟨hy, hu⟩)
  have hint' : IntervalIntegrable (fun u => F' (x, u)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (hsub ▸ hF'.comp (Continuous.prodMk_right x).continuousOn
      fun u hu => ⟨hx, hu⟩)
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have hu : ∀ᶠ y in 𝓝[K] x, ∀ u ∈ Icc (0 : ℝ) 1, ‖F' (y, u) - F' (x, u)‖ ≤ c := by
    have h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ z : E × ℝ in 𝓝 x ×ˢ 𝓝 u,
        z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) 1 → ‖F' z - F' (x, z.2)‖ ≤ c := by
      intro u hu
      have h1 : ∀ᶠ z in 𝓝 ((x, u) : E × ℝ), z ∈ K ×ˢ Icc (0 : ℝ) 1 →
          ‖F' z - F' (x, u)‖ ≤ c / 2 := by
        refine eventually_nhdsWithin_iff.1
          (((hF' (x, u) ⟨hx, hu⟩).sub continuousWithinAt_const).norm.eventually
            (eventually_le_nhds (by simpa using half_pos hc)))
      have h2 : ∀ᶠ z in 𝓝 ((x, u) : E × ℝ), (x, z.2) ∈ K ×ˢ Icc (0 : ℝ) 1 →
          ‖F' (x, z.2) - F' (x, u)‖ ≤ c / 2 :=
        ((continuous_const.prodMk continuous_snd).tendsto' ((x, u) : E × ℝ) (x, u) rfl).eventually
          h1
      rw [nhds_prod_eq] at h1 h2
      filter_upwards [h1, h2] with z h1 h2 hz1 hz2
      have := norm_sub_le_norm_sub_add_norm_sub (F' z) (F' (x, u)) (F' (x, z.2))
      rw [norm_sub_rev (F' (x, u))] at this
      linarith [h1 ⟨hz1, hz2⟩, h2 ⟨hx, hz2⟩]
    have h' := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := x)
      (P := fun y u => y ∈ K → u ∈ Icc (0 : ℝ) 1 → ‖F' (y, u) - F' (x, u)‖ ≤ c)
      fun u hu => by simpa only [nhds_prod_eq] using h u hu
    filter_upwards [self_mem_nhdsWithin, h'.filter_mono nhdsWithin_le_nhds] with y hy hy' u hu
    exact hy' u hu hy hu
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hu
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hyb
  have hL : (∫ u in (0 : ℝ)..1, F' (x, u)) (y - x) = ∫ u in (0 : ℝ)..1, F' (x, u) (y - x) :=
    (ContinuousLinearMap.intervalIntegral_apply hint' _)
  have hint'' : IntervalIntegrable (fun u => F' (x, u) (y - x)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (hsub ▸ (hF'.comp (Continuous.prodMk_right x).continuousOn
      fun u hu => ⟨hx, hu⟩).clm_apply continuousOn_const)
  rw [hL, ← intervalIntegral.integral_sub (hint y hy) (hint x hx),
    ← intervalIntegral.integral_sub ((hint y hy).sub (hint x hx)) hint'']
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c * ‖y - x‖)
    fun u hu => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hu
  have hu' := Ioc_subset_Icc_self hu
  exact ((hK.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := F' (x, u)) (fun z hz => (hd z hz.1 u hu').mono inter_subset_left)
    (fun z hz => hball ⟨hz.2, hz.1⟩ u hu') ⟨hx, Metric.mem_ball_self hδ⟩ ⟨hy, hyb⟩)

/-- The integral over the unit interval of a family which is smooth within a convex set is smooth
within that set. -/
theorem contDiffOn_integral_unitInterval {K : Set E} (hK : Convex ℝ K) (hKd : UniqueDiffOn ℝ K)
    (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E × ℝ → G},
      ContDiffOn ℝ ∞ F (K ×ˢ Icc (0 : ℝ) 1) →
        ContDiffOn ℝ n (fun x => ∫ u in (0 : ℝ)..1, F (x, u)) K := by
  induction n with
  | zero =>
    intro G _ _ F hF
    refine contDiffOn_zero.2 ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (x : K) u => F (x.1, projIcc 0 1 zero_le_one u))
      (hF.continuousOn.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
        fun p => ⟨p.1.2, (projIcc 0 1 zero_le_one p.2).2⟩) 0 1
    refine h.congr fun x => intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp [projIcc_of_mem _ hu]
  | succ n ih =>
    intro G _ _ F hF
    have hKI : UniqueDiffOn ℝ (K ×ˢ Icc (0 : ℝ) 1) := hKd.prod (uniqueDiffOn_Icc zero_lt_one)
    set F' : E × ℝ → E →L[ℝ] G := fun q =>
      (fderivWithin ℝ F (K ×ˢ Icc (0 : ℝ) 1) q).comp (ContinuousLinearMap.inl ℝ E ℝ) with hF'_def
    have hF' : ContDiffOn ℝ ∞ F' (K ×ˢ Icc (0 : ℝ) 1) :=
      (hF.fderivWithin hKI (by simp)).clm_comp contDiffOn_const
    have key : ∀ x ∈ K, HasFDerivWithinAt (fun x => ∫ u in (0 : ℝ)..1, F (x, u))
        (∫ u in (0 : ℝ)..1, F' (x, u)) K x := fun x hx => by
      refine hasFDerivWithinAt_integral_unitInterval hK hF.continuousOn hF'.continuousOn
        (fun y hy u hu => ?_) hx
      exact ((hF.differentiableOn (by simp) (y, u) ⟨hy, hu⟩).hasFDerivWithinAt).comp y
        ((hasFDerivWithinAt_id y K).prodMk (hasFDerivWithinAt_const u y K))
        (show MapsTo (fun z => (z, u)) K (K ×ˢ Icc (0 : ℝ) 1) from fun z hz => ⟨hz, hu⟩)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_fderivWithin hKd]
    exact ⟨fun x hx => (key x hx).differentiableWithinAt, fun h => absurd h (by simp),
      (ih hF').congr fun x hx => (key x hx).fderivWithin (hKd x hx)⟩

/-- A function which is smooth within a strip `0 ≤ t < ε` and vanishes on the line `t = 0` is `t`
times a function which is smooth within the strip and whose value on the line is the derivative
in `t`. -/
theorem exists_eq_smul_slope {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {J : Set P} (hJ : Convex ℝ J)
    (hJd : UniqueDiffOn ℝ J) {ε : ℝ} (hε : 0 < ε) {f : P × ℝ → G}
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ Ico 0 ε)) (h0 : ∀ s ∈ J, f (s, 0) = 0) :
    ∃ g : P × ℝ → G, ContDiffOn ℝ ∞ g (J ×ˢ Ico 0 ε) ∧
      (∀ s ∈ J, ∀ t ∈ Ico 0 ε, f (s, t) = t • g (s, t)) ∧
      ∀ s ∈ J, g (s, 0) = derivWithin (fun t => f (s, t)) (Ico 0 ε) 0 := by
  set K : Set (P × ℝ) := J ×ˢ Ico 0 ε
  have hK : Convex ℝ K := hJ.prod (convex_Ico 0 ε)
  have hKd : UniqueDiffOn ℝ K := hJd.prod (uniqueDiffOn_Ico 0 ε)
  have hm : ∀ s ∈ J, ∀ t ∈ Ico 0 ε, ∀ u ∈ Icc (0 : ℝ) 1, ((s, u * t) : P × ℝ) ∈ K :=
    fun s hs t ht u hu => ⟨hs, mul_nonneg hu.1 ht.1,
      lt_of_le_of_lt (mul_le_of_le_one_left ht.1 hu.2) ht.2⟩
  have hD : ∀ s ∈ J, ∀ t ∈ Ico 0 ε, HasDerivWithinAt (fun t => f (s, t))
      (fderivWithin ℝ f K (s, t) (0, 1)) (Ico 0 ε) t := by
    intro s hs t ht
    exact ((hf.differentiableOn (by simp) (s, t) ⟨hs, ht⟩).hasFDerivWithinAt).comp_hasDerivWithinAt
      t ((hasDerivWithinAt_const t _ s).prodMk (hasDerivWithinAt_id t _))
      fun z hz => ⟨hs, hz⟩
  set Φ : (P × ℝ) × ℝ → G := fun q =>
    fderivWithin ℝ f K (q.1.1, q.2 * q.1.2) ((0 : P), (1 : ℝ))
  have hΦ : ContDiffOn ℝ ∞ Φ (K ×ˢ Icc (0 : ℝ) 1) :=
    ((hf.fderivWithin hKd (by simp)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn
      fun q hq => hm _ hq.1.1 _ hq.1.2 _ hq.2).clm_apply contDiffOn_const
  refine ⟨fun q => ∫ u in (0 : ℝ)..1, Φ (q, u),
    contDiffOn_infty.2 fun n => contDiffOn_integral_unitInterval hK hKd n hΦ,
    fun s hs t ht => ?_, fun s hs => ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [h0 s hs, zero_smul]
    have hc : ContinuousOn (fun u => t • Φ ((s, t), u)) (Icc (0 : ℝ) 1) :=
      (hΦ.continuousOn.comp (Continuous.prodMk_right (s, t)).continuousOn
        fun u hu => ⟨⟨hs, ht⟩, hu⟩).const_smul t
    rw [← intervalIntegral.integral_smul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (f := fun u => f (s, u * t)) ?_ (fun u hu => ?_)
        (ContinuousOn.intervalIntegrable ((uIcc_of_le (zero_le_one' ℝ)).symm ▸ hc))]
    · simp [h0 s hs]
    · exact hf.continuousOn.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
        fun u hu => hm s hs t ht u hu
    · have hu' : u * t ∈ Ioo 0 ε := ⟨mul_pos hu.1 ht0,
        lt_of_le_of_lt (mul_le_of_le_one_left ht0.le hu.2.le) ht.2⟩
      exact ((hD s hs _ (Ioo_subset_Ico_self hu')).hasDerivAt
        (Ico_mem_nhds hu'.1 hu'.2)).scomp u (by simpa using (hasDerivAt_id u).mul_const t)
  · simp only [Φ, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    exact ((hD s hs 0 ⟨le_rfl, hε⟩).derivWithin
      (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩)).symm

end Canon
