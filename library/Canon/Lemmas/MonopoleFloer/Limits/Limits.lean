/-
Limits of lines for the gradient.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingGreen
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.Limits.GradientLimits
import Canon.Lemmas.MonopoleFloer.Limits.SecondOrder

/-!
# Limits of lines

Let the perturbations tend to a tame one, with hills whose radii tend to zero.  A sequence of lines
for their gradients with one bound for the energies and the norms has a subsequence which converges
in the second order to a line for the limit of the perturbations.  The perturbations may have a
weight, which depends on the time and on a parameter that converges.

## Main results

* `MonopoleFloer.TendsToPerturbation.exists_isSmoothLine`: limits of lines are smooth lines.
* `MonopoleFloer.TendsToPerturbation.isFiniteLine_of_tendsto`: limits have the same bounds.
* `MonopoleFloer.exists_subseq_isFiniteLine_smul`: lines subconverge to lines.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice
  hasDerivAt_timePartial)
open FarTopology.InstantonClosed.Cylinder (eq_of_inner_eq exists_eigenBasis)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (h : TendsToPerturbation Q k q ε δ q')
include hu hu0 hq h

section Weight

variable {q₀ : Field Y → Field Y} (hq₀ : IsTame e.isFrame u q₀) {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {l : ℕ → Λ} {l₀ : Λ}
  (hl : Tendsto l atTop (𝓝 l₀))
include hq₀ hβ hl

/-- **Limits of lines are smooth lines.** -/
theorem TendsToPerturbation.exists_isSmoothLine {D : ℕ → Set ℝ}
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsSmoothLine (fun t => pairField e.isFrame u (q₀ + β (l n, t) • q' n)) (D n) (v n))
    {I J : Set ℝ} (hI : IsClosed I) (hJ : IsOpen J) (hIJ : I ⊆ J)
    (hD : ∀ t ∈ J, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, p.2 ∈ D p.1)
    {y : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hy : ContinuousOn y J)
    (hlim : ∀ t ∈ J, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (y t))) :
    ∃ w, IsSmoothLine (fun t => pairField e.isFrame u (q₀ + β (l₀, t) • q)) I w ∧
      ∀ t ∈ I, hT.embed 2 (w t) = y t := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨N, hN⟩ := exists_isPairFlow_smul hu hu0 hq₀ hq Q (hT := hT)
  obtain ⟨ι, b, x, lam, hb', hlam, -⟩ := exists_eigenBasis hT.toRegularOperator
  have hb : ∀ k, ∃ v : FrameFields e.isFrame SpinorPair, b k = v ∧
      freeOperator hn v = -(-lam k) • v := fun i => ⟨x i, (hb' i).symm, by simpa using hlam i⟩
  obtain ⟨K, hK⟩ := h.exists_isSolution hu0 hj hN (lam := fun i => -lam i) hb
  choose f hf hfs hfz using fun n => hK n _ (D n) (v n) (hv n)
  have hN0 : Continuous fun p : (ℝ × E) × Completion (FrameFields e.isFrame SpinorPair) =>
      N 0 p.1 p.2 := (hN.contDiff 0).continuous
  have hβ0 : ContDiff ℝ ∞ fun t => (β (l₀, t), (0 : E)) :=
    (hβ.comp (contDiff_prodMk_right l₀)).prodMk contDiff_const
  have hs (k : ι) (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun t => ⟪b k, y t⟫)
      (⟪b k, -N 0 (β (l₀, t), 0) (y t)⟫ - -lam k * ⟪b k, y t⟫) t := by
    refine SemilinearFlow.hasDerivAt_of_tendsto (lam := fun i => -lam i) hfs hJ
      (hN0.comp_continuousOn (hβ0.continuous.continuousOn.prodMk hy)).neg hy hlim
        (fun t ht => ?_) ht
    have h0 : Tendsto (fun p : ℕ × ℝ => β (l p.1, p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (β (l₀, t))) :=
      (hβ.continuous.tendsto (l₀, t)).comp ((hl.comp tendsto_fst).prodMk_nhds tendsto_snd)
    have h1 : Tendsto (fun p : ℕ × ℝ =>
        ⟪b k, -N 0 (β (l p.1, p.2), ε p.1) (hT.embed 2 (v p.1 p.2))⟫)
          (atTop ×ˢ 𝓝 t) (𝓝 ⟪b k, -N 0 (β (l₀, t), 0) (y t)⟫) := tendsto_const_nhds.inner
      ((hN0.tendsto ((β (l₀, t), 0), y t)).comp ((h0.prodMk_nhds
        (h.tendsto_parameter.comp tendsto_fst)).prodMk_nhds (hlim t ht))).neg
    set c := |(-(-lam k) - hT.shiftConst) ^ 2|
    have h2 : Tendsto (fun p : ℕ × ℝ => c * (|β (l p.1, p.2)| * (K * δ p.1))) (atTop ×ˢ 𝓝 t)
        (𝓝 0) := by
      simpa using (h0.abs.mul ((h.tendsto_radius.comp tendsto_fst).const_mul K)).const_mul c
    refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2)).1 h1
    filter_upwards [hD t ht] with p hp
    obtain ⟨z, hz, -, hfz⟩ := hfz p.1 p.2 hp
    rw [hfz, neg_add, inner_add_right, dist_self_add_right, inner_neg_right, norm_neg,
      SemilinearFlow.inner_embed_basis hb, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_) (abs_nonneg _)
    rwa [b.orthonormal.1, one_mul, Completion.norm_coe]
  obtain ⟨w₀, hw₀, hw₀'⟩ := SemilinearFlow.exists_section (U := univ)
    (N := fun n t => N n (β (l₀, t), 0)) (fun t => hN.isScaleField hb _)
    (fun n => ((hN.contDiff n).comp ((hβ0.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn)
    hc hJ hy hs (fun _ _ => mem_univ _) 2
  obtain ⟨w, hw, hww⟩ := SemilinearFlow.exists_contDiff_embed hT hI hJ hIJ hw₀'
  have hws := (hj.isSmoothFamily_iff hc).2 hw
  have hws' := contMDiff_timeDeriv hws
  let w' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hws' t)
  have hd (t : ℝ) (z : Y) : HasDerivAt (fun s => w s z) (w' t z) t :=
    hasDerivAt_timePartial hws t z
  refine ⟨w, ⟨hws, fun t z ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨W, hW, hNW⟩ := hN.exists_value (β (l₀, t), 0) (w t)
    have h1 : (fun s => hT.embed 2 (w s)) =ᶠ[𝓝 t] y := by
      filter_upwards [hww t ht, hJ.mem_nhds (hIJ ht)] with s hs hsJ
      rw [hs, hw₀ s hsJ]
    have h2 : hT.embed 2 (w' t - freeOperator hn (w t)) =
        -N 0 (β (l₀, t), 0) (hT.embed 2 (w t)) := by
      refine eq_of_inner_eq (b := b) fun k => ?_
      have h3 := SemilinearFlow.isSolution_embed (lam := fun i => -lam i) hb
        (fun t => hj.hasDerivAt_embed hws (hd t) 2) k t
      have h4 := h3.unique ((hs k t (hIJ ht)).congr_of_eventuallyEq
        (h1.mono fun s hs => congrArg (fun x => ⟪b k, x⟫) hs))
      rw [← h1.eq_of_nhds] at h4
      exact sub_left_injective h4
    have h3 : w' t = -W := by
      rw [hNW 0, ← map_neg] at h2
      have h4 := hT.embed_injective 2 h2
      rw [neg_add, ← sub_eq_add_neg] at h4
      exact sub_left_injective h4
    refine (hd t z).congr_deriv ?_
    rw [h3]
    refine (congrArg (fun f => -f z) hW).trans ?_
    rw [map_zero, add_zero]
  · rw [(hww t ht).eq_of_nhds, hw₀ t (hIJ ht)]

/-- **Limits of lines with bounds** have the bounds. -/
theorem TendsToPerturbation.isFiniteLine_of_tendsto {A : ℝ} {D : ℕ → Set ℝ} {I : Set ℝ}
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsFiniteLine u (fun t => q₀ + β (l n, t) • q' n) A (D n) (v n))
    (hD : ∀ t ∈ I, ∀ᶠ n in atTop, t ∈ D n)
    (hw : IsSmoothLine (fun t => pairField e.isFrame u (q₀ + β (l₀, t) • q)) I w)
    (hlim : ∀ s ∈ I, ∀ t ∈ I, TendstoUniformlyOn (fun n t => hT.embed 2 (v n t))
      (fun t => hT.embed 2 (w t)) atTop (uIcc s t)) :
    IsFiniteLine u (fun t => q₀ + β (l₀, t) • q) A I w := by
  have h1 (t : ℝ) (ht : t ∈ I) : Tendsto
      (fun n => (v n t : Completion (FrameFields e.isFrame SpinorPair))) atTop (𝓝 (w t)) := by
    have h2 := ((hT.inclusion ^ 2).continuous.tendsto _).comp
      ((hlim t ht t ht).tendsto_at left_mem_uIcc)
    have h3 (x : FrameFields e.isFrame SpinorPair) : (hT.inclusion ^ 2) (hT.embed 2 x) = x :=
      hT.inclusion_pow_embed 0 2 x
    simp only [Function.comp_def, h3] at h2
    exact h2
  have h2 (t : ℝ) (ht : t ∈ I) : Tendsto (fun n => ‖v n t‖) atTop (𝓝 ‖w t‖) := by
    simpa only [Completion.norm_coe] using (h1 t ht).norm
  refine ⟨hw, fun t ht => ?_, fun s t hs ht => ?_, fun s t hs ht => ?_⟩
  · let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
    have h3 (x : FrameFields e.isFrame SpinorPair) :
        ⟪(k : Completion (FrameFields e.isFrame SpinorPair)), x⟫ =
          ∫ y, (extendedSection.symm ⇑x).1 y ∂frameVolume e.toFun := by
      rw [Completion.inner_coe, inner_eq_integral_add (v := k) rfl]
      simp [fieldInner]
    have h4 := tendsto_const_nhds.inner (𝕜 := ℝ) (h1 t ht)
      (f := fun _ => (k : Completion (FrameFields e.isFrame SpinorPair)))
    simp only [h3] at h4
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hD t ht] with n hn using ((hv n).integral_eq_zero t hn).symm
  · refine le_of_tendsto (h.tendsto_integral_gradient_smul hu hu0 hq
      (fun n => (hv n).isSmoothFamily) hw.isSmoothFamily (hlim s hs t ht) hq₀ hβ hl) ?_
    filter_upwards [hD s hs, hD t ht] with n hs ht using (hv n).integral_le s t hs ht
  · refine le_of_tendsto_of_tendsto (h2 t ht) ((h2 s hs).add_const _) ?_
    filter_upwards [hD s hs, hD t ht] with n hs ht using (hv n).norm_le_add s t hs ht

/-- **Lines subconverge to lines**, in the second order, if they live a little longer. -/
theorem exists_subseq_isFiniteLine_smul {A M : ℝ} {I : Set ℝ}
    (hI : I = univ ∨ ∃ R, I = Icc (-R) R) {T : ℕ → ℝ} (hTI : ∀ t ∈ I, ∀ᶠ n in atTop, |t| + 1 ≤ T n)
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsFiniteLine u (fun t => q₀ + β (l n, t) • q' n) A (Icc (-T n) (T n)) (v n))
    (hM : ∀ n, ‖v n 0‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w,
      IsFiniteLine u (fun t => q₀ + β (l₀, t) • q) A I w ∧ ∀ R, Icc (-R) R ⊆ I →
        TendstoUniformlyOn (fun n t => hT.embed 2 (v (φ n) t)) (fun t => hT.embed 2 (w t)) atTop
          (Icc (-R) R) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain rfl | hI0 := I.eq_empty_or_nonempty
  · refine ⟨id, strictMono_id, 0, ⟨⟨?_, by simp⟩, by simp, by simp, by simp⟩, fun R hR => ?_⟩
    · exact contMDiff_const
    · rw [subset_eq_empty hR rfl]
      exact tendstoUniformlyOn_empty
  -- a sequence of windows which cover the times
  obtain ⟨R, hR0, hR, hIR⟩ : ∃ R : ℕ → ℝ, (∀ i, 0 ≤ R i) ∧
      (∀ i, ∃ r > R i, ∀ᶠ n in atTop, r ≤ T n) ∧ ∀ t ∈ I, ∃ i, |t| < R i := by
    obtain rfl | ⟨r, rfl⟩ := hI
    · exact ⟨fun i => i, fun i => i.cast_nonneg, fun i => ⟨i + 1, lt_add_one _,
        (hTI i (mem_univ _)).mono fun n hn => by rwa [abs_of_nonneg i.cast_nonneg] at hn⟩,
        fun t _ => exists_nat_gt |t|⟩
    · have hr : 0 ≤ r := by linarith [nonempty_Icc.1 hI0]
      exact ⟨fun _ => r + 1 / 2, fun _ => by positivity, fun _ => ⟨r + 1, by linarith,
        (hTI r ⟨by linarith, le_rfl⟩).mono fun n hn => by rwa [abs_of_nonneg hr] at hn⟩,
        fun t ht => ⟨0, by linarith [abs_le.2 ht]⟩⟩
  have hIc : IsClosed I ∧ I.OrdConnected := by
    obtain rfl | ⟨R, rfl⟩ := hI
    · exact ⟨isClosed_univ, ordConnected_univ⟩
    · exact ⟨isClosed_Icc, ordConnected_Icc⟩
  obtain ⟨φ, hφ, y, hy⟩ := h.exists_subseq_windows hu hu0 hq₀ hq hβ hl (hT := hT) hR0 hR hv hM
  have hyc (i : ℕ) : ContinuousOn y (Icc (-R i) (R i)) := (hy i).continuousOn
    (.of_forall fun n => (hj.continuous_embed (hv _).isSmoothFamily 2).continuousOn)
  set J := ⋃ i, {t : ℝ | |t| < R i}
  have hJ : IsOpen J := isOpen_iUnion fun i => isOpen_lt continuous_abs continuous_const
  have hJn (t : ℝ) (ht : t ∈ J) : ∃ i, Icc (-R i) (R i) ∈ 𝓝 t :=
    (mem_iUnion.1 ht).imp fun i hi => Icc_mem_nhds (neg_lt_of_abs_lt hi) (lt_of_abs_lt hi)
  have hD (t : ℝ) (ht : t ∈ J) :
      ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, p.2 ∈ Icc (-T (φ p.1)) (T (φ p.1)) := by
    obtain ⟨i, hi⟩ := hJn t ht
    obtain ⟨r, hr, hrT⟩ := hR i
    filter_upwards [(hφ.tendsto_atTop.eventually hrT).prod_mk hi] with p hp
    exact ⟨by linarith [hp.1, hp.2.1], by linarith [hp.1, hp.2.2]⟩
  have hlφ := hl.comp hφ.tendsto_atTop
  obtain ⟨w, hw, hwy⟩ := (h.comp hφ.tendsto_atTop).exists_isSmoothLine hu hu0 hq hq₀ hβ hlφ
    (hT := hT) (fun n => (hv (φ n)).toIsSmoothLine) hIc.1 hJ (fun t ht => mem_iUnion.2 (hIR t ht))
    hD (fun t ht => by
      obtain ⟨i, hi⟩ := hJn t ht
      exact ((hyc i).continuousAt hi).continuousWithinAt) fun t ht => by
      obtain ⟨i, hi⟩ := hJn t ht
      rw [← nhdsWithin_univ] at hi ⊢
      exact FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hi
        ((hyc i).continuousAt (by rwa [nhdsWithin_univ] at hi)).continuousWithinAt (hy i)
  have hlim (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) : TendstoUniformlyOn
      (fun n t => hT.embed 2 (v (φ n) t)) (fun t => hT.embed 2 (w t)) atTop (uIcc s t) := by
    obtain ⟨i, hi⟩ : ∃ i, |s| < R i ∧ |t| < R i := by
      obtain ⟨i, hi⟩ := hIR s hs
      obtain ⟨j, hj⟩ := hIR t ht
      obtain h1 | h1 := le_total (R i) (R j)
      · exact ⟨j, hi.trans_le h1, hj⟩
      · exact ⟨i, hi, hj.trans_le h1⟩
    exact ((hy i).mono (ordConnected_Icc.uIcc_subset (abs_le.1 hi.1.le)
      (abs_le.1 hi.2.le))).congr_right fun τ hτ => (hwy τ (hIc.2.uIcc_subset hs ht hτ)).symm
  refine ⟨φ, hφ, w, (h.comp hφ.tendsto_atTop).isFiniteLine_of_tendsto hu hu0 hq hq₀ hβ hlφ
    (hT := hT) (fun n => hv (φ n)) (fun t ht => ?_) hw hlim, fun r hr => ?_⟩
  · filter_upwards [hφ.tendsto_atTop.eventually (hTI t ht)] with n hn
    exact abs_le.1 (by linarith)
  · obtain h1 | h1 := lt_or_ge r 0
    · rw [Icc_eq_empty (by linarith)]
      exact tendstoUniformlyOn_empty
    · have h2 : -r ≤ r := by linarith
      rw [← uIcc_of_le h2]
      exact hlim _ (hr (left_mem_Icc.2 h2)) _ (hr (right_mem_Icc.2 h2))

end Weight

/-- Lines subconverge to lines, in the second order, if they live a little longer. -/
theorem exists_subseq_isFiniteLine {A M : ℝ} {I : Set ℝ} (hI : I = univ ∨ ∃ R, I = Icc (-R) R)
    {T : ℕ → ℝ} (hTI : ∀ t ∈ I, ∀ᶠ n in atTop, |t| + 1 ≤ T n)
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsFiniteLine u (fun _ => q' n) A (Icc (-T n) (T n)) (v n)) (hM : ∀ n, ‖v n 0‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, IsFiniteLine u (fun _ => q) A I w ∧ ∀ R, Icc (-R) R ⊆ I →
      TendstoUniformlyOn (fun n t => hT.embed 2 (v (φ n) t)) (fun t => hT.embed 2 (w t)) atTop
        (Icc (-R) R) := by
  simpa only [one_smul, zero_add] using exists_subseq_isFiniteLine_smul hu hu0 hq h
    (isTame_zero_of_frame hu hu0) (β := fun _ : ℝ × ℝ => 1) contDiff_const
      (tendsto_const_nhds (x := 0)) hI hTI (by simpa only [one_smul, zero_add]) hM

end MonopoleFloer
