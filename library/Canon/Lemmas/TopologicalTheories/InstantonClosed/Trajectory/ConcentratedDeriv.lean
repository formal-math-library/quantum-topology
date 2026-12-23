/-
The derivative of the gradient of a perturbation does not concentrate at finitely many points.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.InstantonFloer.Closed.GradientFormBounds
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeightBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth

/-!
# The derivative of the gradient does not concentrate

The loops of cylinder data are immersed, so a small neighbourhood of finitely many points of the
manifold is met by every loop in a short time only.  The weights of the gradient of the cylinder
function move by at most the integrals round the loops of the change of the connection, so, by the
inequality of Cauchy and Schwarz, a change supported in that neighbourhood moves the gradient by a
small multiple of its norm in square mean.  The weights allow summing over the sequence of a
perturbation, so the derivative of the gradient is small in square mean on forms supported there.

## Main results

* `FarTopology.InstantonClosed.exists_isOpen_measureReal_preimage_le`: short times in a small set.
* `FarTopology.InstantonClosed.exists_isOpen_abs_l2Inner_gradient_sub_le`: one cylinder function.
* `FarTopology.InstantonClosed.exists_isOpen_l2_gradientDeriv_le`: the derivative of the gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory Metric InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth map near a point at which it is an immersion takes its value there only there. -/
theorem eventually_ne_of_immersion {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {z : ℝ × EuclideanSpace ℝ (Fin 2)}
    (himm : Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q z)) :
    ∀ᶠ w in 𝓝[≠] z, q w ≠ q z := by
  set f' : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q z
  have hd : HasFDerivAt (extChartAt (𝓡 3) (q z) ∘ q) f' z := by
    have h := ((hq z).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id, ModelWithCorners.range_eq_univ] at h
    exact h.hasFDerivAt univ_mem
  obtain ⟨K, -, hK⟩ := (f' : (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 himm)
  filter_upwards [hd.eventually_ne (c := extChartAt (𝓡 3) (q z) (q z)) ⟨K, hK⟩] with w hw h
  exact hw (congrArg (extChartAt (𝓡 3) (q z)) h)

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Short times in a small set.**  Along an immersed solid torus a small neighbourhood of
finitely many points is met by every loop in a short time only. -/
theorem exists_isOpen_measureReal_preimage_le {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q) {T : ℝ}
    (himm : ∀ z ∈ Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q z))
    {S : Set M} (hS : S.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      volume.real {τ ∈ Icc (-T) T | q (τ, y) ∈ U} ≤ δ := by
  set K := Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hfib : (K ∩ q ⁻¹' S).Finite := by
    refine Finite.subset (hS.biUnion (t := fun x => K ∩ q ⁻¹' {x}) fun x _ => ?_)
      fun z hz => mem_biUnion hz.2 ⟨hz.1, rfl⟩
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ :=
      Infinite.exists_accPt_of_subset_isCompact hinf hK inter_subset_left
    have hzx : q z = x := ((hK.isClosed.inter (isClosed_singleton.preimage hq.continuous))
      |>.closure_subset (mem_closure_iff_clusterPt.2 hacc.clusterPt)).2
    obtain ⟨w, hw, hne⟩ := ((accPt_iff_frequently.1 hacc).and_eventually
      (eventually_nhdsWithin_iff.1 (eventually_ne_of_immersion hq (himm z hz)))).exists
    exact hne hw.1 (hw.2.2.trans hzx.symm)
  set F := hfib.toFinset
  set r : ℝ := δ / (2 * (F.card + 1))
  have hr : 0 < r := by positivity
  set V : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := ⋃ p ∈ F, ball p r
  have hV : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  refine ⟨(q '' (K \ V))ᶜ, ((hK.diff hV).image hq.continuous).isClosed.isOpen_compl,
    fun x hx => ?_, fun y hy => ?_⟩
  · rintro ⟨z, ⟨hzK, hzV⟩, rfl⟩
    exact hzV (mem_biUnion (hfib.mem_toFinset.2 ⟨hzK, hx⟩) (mem_ball_self hr))
  · have hsub : {τ ∈ Icc (-T) T | q (τ, y) ∈ (q '' (K \ V))ᶜ} ⊆
        ⋃ p ∈ F, Icc (p.1 - r) (p.1 + r) := by
      rintro τ ⟨hτ, hτU⟩
      have hτV : (τ, y) ∈ V := by
        by_contra h
        exact hτU ⟨(τ, y), ⟨⟨hτ, hy⟩, h⟩, rfl⟩
      obtain ⟨p, hp, hd⟩ := mem_iUnion₂.1 hτV
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hd
      exact mem_biUnion hp ⟨by linarith [hd.1.1], by linarith [hd.1.2]⟩
    refine (measureReal_mono hsub (F.isCompact_biUnion fun _ _ => isCompact_Icc).measure_lt_top.ne
      ).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    simp only [Real.volume_real_Icc_of_le (show ∀ {c : ℝ}, c - r ≤ c + r by intro c; linarith),
      add_sub_sub_cancel, Finset.sum_const, nsmul_eq_mul]
    calc (F.card : ℝ) * (r + r) ≤ (F.card + 1) * (r + r) := by gcongr; linarith
      _ = δ := by
        simp only [r]
        field_simp
        ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The pull-back of a form along a solid torus has square integral at most a multiple of that of
the form, and its loop integrals have small square integral if the form is supported where the
loops stay a short time. -/
theorem exists_integral_sq_loop_le {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q) {L : ℝ} (hL : 0 ≤ L)
    (himm : ∀ z ∈ Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q z)) :
    ∃ C, 0 ≤ C ∧
      (∀ b, IsConnection b →
        ∫ z in Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖loopPullback e q b z‖ ^ 2 ≤
            C * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun) ∧
      ∀ b (U : Set M) (δ : ℝ), IsConnection b → IsOpen U → (∀ a, ∀ x ∉ U, b a x = 0) →
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          volume.real {τ ∈ Icc (-L) L | q (τ, y) ∈ U} ≤ δ) →
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          LinearTransport.loopIntegral L 0 (loopPullback e q b) y ^ 2 ≤
            δ * (C * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun) := by
  obtain ⟨C, -, hC⟩ := exists_integral_loopPullback_le e hq L himm 0
  have hbound : ∀ b, IsConnection b →
      ∫ z in Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖loopPullback e q b z‖ ^ 2 ≤
          C ^ 2 * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := fun b hb => by
    have h := hC 2 b one_le_two hb
    simp only [zero_add, Finset.sum_range_one, norm_iteratedFDeriv_zero, sobolevNorm_zero_order,
      Real.rpow_two] at h
    rwa [mul_pow, ← Real.rpow_two (_ ^ (1 / (2 : ℝ))),
      ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      one_div_mul_cancel two_ne_zero, Real.rpow_one] at h
  refine ⟨C ^ 2, sq_nonneg C, hbound, fun b U δ hb hU hbU hδU => ?_⟩
  set K := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hKc : IsCompact K := isCompact_closedBall _ _
  set β := loopPullback e q b with hβdef
  have hβ : Continuous β := (contDiff_loopPullback e hq hb).continuous
  have hδ : 0 ≤ δ := measureReal_nonneg.trans (hδU 0 (mem_closedBall_self zero_le_one))
  have hzero : ∀ z, q z ∉ U → β z = 0 := fun z hz => by
    simp [hβdef, loopPullback, hbU _ _ hz]
  have hi : Continuous fun y => ∫ τ in Icc (-L) L, ‖β (τ, y)‖ ^ 2 :=
    continuous_parametric_integral_of_continuous (f := fun y τ => ‖β (τ, y)‖ ^ 2)
      (show Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖β (p.2, p.1)‖ ^ 2 by fun_prop)
      isCompact_Icc
  have hpt : ∀ y ∈ K, LinearTransport.loopIntegral L 0 β y ^ 2 ≤
      δ * ∫ τ in Icc (-L) L, ‖β (τ, y)‖ ^ 2 := by
    intro y hy
    set s : Set ℝ := {τ | q (τ, y) ∈ U}
    have hs : MeasurableSet s :=
      (hU.preimage (hq.continuous.comp (Continuous.prodMk_left y))).measurableSet
    have hβy : Continuous fun τ => ‖β (τ, y)‖ := (hβ.comp (Continuous.prodMk_left y)).norm
    have hmul : ∀ (n : ℕ), n ≠ 0 → ∀ τ,
        s.indicator (1 : ℝ → ℝ) τ * ‖β (τ, y)‖ ^ n = ‖β (τ, y)‖ ^ n := fun n hn τ => by
      by_cases h : τ ∈ s
      · simp [h]
      · simp [h, hzero (τ, y) h, hn]
    have hone : IntegrableOn (s.indicator (1 : ℝ → ℝ)) (Icc (-L) L) :=
      (integrableOn_const measure_Icc_lt_top.ne).indicator hs
    have h := DiracSystem.sq_integral_mul_le (ν := volume.restrict (Icc (-L) L))
      (h := s.indicator (1 : ℝ → ℝ)) (f := fun τ => ‖β (τ, y)‖)
      (fun τ => indicator_nonneg (fun _ _ => zero_le_one) τ) hone
      ((hβy.continuousOn.integrableOn_compact isCompact_Icc).congr_fun
        (fun τ _ => by simpa using (hmul 1 one_ne_zero τ).symm) measurableSet_Icc)
      (((hβy.pow 2).continuousOn.integrableOn_compact isCompact_Icc).congr_fun
        (fun τ _ => (hmul 2 two_ne_zero τ).symm) measurableSet_Icc)
    simp only [hmul 2 two_ne_zero] at h
    simp only [LinearTransport.loopIntegral, norm_iteratedFDeriv_zero,
      intervalIntegral.integral_of_le (by linarith : -L ≤ L), ← integral_Icc_eq_integral_Ioc]
    refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun _ => by positivity)))
    · congr 1
      exact integral_congr_ae (ae_of_all _ fun τ => by simpa using (hmul 1 one_ne_zero τ).symm)
    · rw [integral_indicator_one hs, measureReal_restrict_apply hs, inter_comm]
      exact hδU y hy
  calc ∫ y in K, LinearTransport.loopIntegral L 0 β y ^ 2
      ≤ ∫ y in K, δ * ∫ τ in Icc (-L) L, ‖β (τ, y)‖ ^ 2 :=
        setIntegral_mono_on
          (((continuous_loopIntegral_loopPullback e hq hb L 0).pow 2).continuousOn
            |>.integrableOn_compact hKc)
          ((continuous_const.mul hi).continuousOn.integrableOn_compact hKc) hKc.measurableSet hpt
    _ = δ * ∫ z in Icc (-L) L ×ˢ K, ‖β z‖ ^ 2 := by
        rw [integral_const_mul, ← LoopSobolev.setIntegral_swap volume volume
          (G := fun τ y => ‖β (τ, y)‖ ^ 2)
          (show Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖β (p.1, p.2)‖ ^ 2 by fun_prop)
          isCompact_Icc hKc,
          Measure.volume_eq_prod, setIntegral_prod (fun z => ‖β z‖ ^ 2)
            ((hβ.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod hKc))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound b hb) hδ

/-- **One cylinder function.**  Near finitely many points the gradient of a cylinder function is
Lipschitz with a small constant in square mean, tested against every form. -/
theorem exists_isOpen_abs_l2Inner_gradient_sub_le (D : CylinderData M) {G : Form M → Form M}
    (hG : ∀ A, IsConnection A → IsGradient e (D.eval e) A (G A)) {S : Set M} (hS : S.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ A b c (r : ℝ), IsConnection A → IsConnection b → IsConnection c →
      (∀ a, ∀ x ∉ U, b a x = 0) →
        |l2Inner e (G (A + r • b)) c - l2Inner e (G A) c| ≤
          ε * |r| * ((∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun) +
            ∫ x, ∑ a, ‖c a x‖ ^ 2 ∂Manifold.frameVolume e.toFun) := by
  obtain ⟨η₀, hη₀, hbase₀⟩ := D.base_q
  set η := min (η₀ / 2) 1
  have hη : 0 < η := lt_min (half_pos hη₀) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hbase : ∀ j j' τ y, |τ| ≤ 2 * η → ‖y‖ ≤ 1 → D.q j τ y = D.q j' τ y := fun j j' τ y hτ =>
    hbase₀ j j' τ y (hτ.trans (by linarith [min_le_left (η₀ / 2) 1]))
  have hπ := Real.pi_gt_three
  set L := 2 * Real.pi + 2
  have hL : 2 * Real.pi + 1 ≤ L := by linarith
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k t => D.q k t.1 t.2
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := D.contMDiff_q
  have himm : ∀ k, ∀ z ∈ Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (q k) z) :=
    fun k z hz => D.immersion_q k z.1 z.2 (mem_closedBall_zero_iff.1 hz.2)
  set W : Fin D.l → Form M → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun j A z =>
    weightFun D.h j (loopArg e L q j A z)
  have hW : ∀ j A b, IsConnection A → IsConnection b →
      ContDiff ℝ ∞ fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => W j (A + z.1 • b) z.2 :=
    fun j A b hA hb => (contDiff_weightFun D.contDiff_h j).comp
      (contDiff_loopArg_line e hq L j hA hb)
  have hWc : ∀ j {A}, IsConnection A → Continuous (W j A) := fun j A hA => by
    have h := ((hW j A A hA hA).comp (contDiff_prodMk_right (0 : ℝ))).continuous
    simpa [Function.comp_def] using h
  choose C₁ hC₁ hlip using exists_norm_weight_sub_le e hW (by linarith : 1 ≤ L) fun j m n B =>
    exists_norm_iteratedFDeriv_comp_loopArg_le e (contDiff_weightFun D.contDiff_h j) hq hL j m n B
  choose C₂ hC₂ hpull hsmall using fun k =>
    exists_integral_sq_loop_le (e := e) (hq k) (by linarith : 0 ≤ L) (himm k)
  obtain ⟨m₀, hm₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_bound_of_continuousOn D.contDiff_μ.continuous.continuousOn
  set Λ : ℝ := ∑ k, |m₀| * C₁ k * ∑ j, (2 * L * C₂ j + C₂ k)
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun k _ => mul_nonneg
    (mul_nonneg (abs_nonneg _) (hC₁ k))
    (Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (by linarith) (hC₂ j)) (hC₂ k))
  set t : ℝ := ε / (Λ + 1)
  have ht : 0 < t := by positivity
  choose U hUo hSU hUδ using fun k =>
    exists_isOpen_measureReal_preimage_le (hq k) (himm k) hS (sq_pos_of_pos ht)
  refine ⟨⋂ k, U k, isOpen_iInter_of_finite hUo, subset_iInter hSU,
    fun A b c r hA hb hc hbU => ?_⟩
  set Nb := ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun
  set Nc := ∫ x, ∑ a, ‖c a x‖ ^ 2 ∂Manifold.frameVolume e.toFun
  have hNb : 0 ≤ Nb := integral_nonneg fun _ => by positivity
  have hNc : 0 ≤ Nc := integral_nonneg fun _ => by positivity
  set K := Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  set f : Fin D.l → Form M → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun k B z =>
    timeCut η z.1 * D.μ z.2 * ⟪W k B z, loopPullback e (q k) c z⟫
  have hfc : ∀ k {B}, IsConnection B → Continuous (f k B) := fun k B hB =>
    (((contDiff_timeCut η).continuous.comp continuous_fst).mul
      (D.contDiff_μ.continuous.comp continuous_snd)).mul
        ((hWc k hB).inner (contDiff_loopPullback e (hq k) hc).continuous)
  have hval : ∀ {B}, IsConnection B → l2Inner e (G B) c = ∑ k, ∫ z in K, f k B z :=
    fun {B} hB => by
    rw [((hG B hB).2 c hc fun _ => .of_compactSpace _).unique
      (hasDerivAt_eval_eq_integral e D hη (by linarith) hbase (L := L) (by linarith) hB hc)]
    refine Finset.sum_congr rfl fun k _ =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [mem_prod, not_and_or, mem_closedBall_zero_iff, not_le] at hz
    rcases hz with hz | hz
    · simp [timeCut_eq_zero hη fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩]
    · obtain ⟨s, hs, hμ⟩ := D.support_μ
      simp [hμ z.2 (by linarith)]
  have hAb : IsConnection (A + r • b) := hA.add (hb.smul r)
  rw [hval hAb, hval hA, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun k => |r| * (t * (|m₀| * C₁ k *
      ∑ j, (2 * L * C₂ j + C₂ k))) * (Nb + Nc)) fun k _ => ?_).trans ?_)
  · rw [← integral_sub ((hfc k hAb).continuousOn.integrableOn_compact hK)
      ((hfc k hA).continuousOn.integrableOn_compact hK)]
    set γ := loopPullback e (q k) c
    set I : Fin D.l → EuclideanSpace ℝ (Fin 2) → ℝ := fun j y =>
      LinearTransport.loopIntegral L 0 (loopPullback e (q j) b) y
    have hIc : ∀ j, Continuous (I j) := fun j =>
      continuous_loopIntegral_loopPullback e (hq j) hb L 0
    have hγc : Continuous γ := (contDiff_loopPullback e (hq k) hc).continuous
    set g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
      ∑ j, (I j z.2 ^ 2 / t + t * ‖γ z‖ ^ 2) with hg
    have hgc : Continuous g := continuous_finsetSum _ fun j _ =>
      ((((hIc j).comp continuous_snd).pow 2).div_const t).add
        (continuous_const.mul (hγc.norm.pow 2))
    have hpt : ∀ z ∈ K, ‖f k (A + r • b) z - f k A z‖ ≤ |r| * (|m₀| * C₁ k) * g z := by
      intro z hz
      have hcut : |timeCut η z.1| ≤ 1 := by
        rw [timeCut, abs_le]
        constructor <;>
          linarith [Real.smoothTransition.nonneg ((z.1 + η) / η),
            Real.smoothTransition.le_one ((z.1 + η) / η),
            Real.smoothTransition.nonneg ((z.1 - 2 * Real.pi + η) / η),
            Real.smoothTransition.le_one ((z.1 - 2 * Real.pi + η) / η)]
      have hμ : |D.μ z.2| ≤ |m₀| := (hm₀ _ hz.2).trans (le_abs_self _)
      have hdW : ‖W k (A + r • b) z - W k A z‖ ≤ C₁ k * (|r| * ∑ j, I j z.2) := by
        refine (hlip k _ _ z hAb hA (abs_le.2 hz.1)).trans_eq ?_
        simp [I, LinearTransport.loopIntegral, norm_iteratedFDeriv_zero, loopPullback_smul,
          norm_smul, intervalIntegral.integral_const_mul, Finset.mul_sum]
      simp only [f, ← mul_sub, ← inner_sub_left, Real.norm_eq_abs, abs_mul]
      calc |timeCut η z.1| * |D.μ z.2| * |⟪W k (A + r • b) z - W k A z, γ z⟫|
          ≤ 1 * |m₀| * (C₁ k * (|r| * ∑ j, I j z.2) * ‖γ z‖) := by
            refine mul_le_mul (mul_le_mul hcut hμ (abs_nonneg _) zero_le_one)
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdW (norm_nonneg _)))
              (abs_nonneg _) (by positivity)
        _ = |r| * (|m₀| * C₁ k) * ∑ j, I j z.2 * ‖γ z‖ := by rw [← Finset.sum_mul]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
              (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hC₁ k)))
            rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
            nlinarith [sq_nonneg (I j z.2 - t * ‖γ z‖), sq_nonneg (I j z.2),
              sq_nonneg (t * ‖γ z‖)]
    have hI : ∀ j, ∫ z in K, I j z.2 ^ 2 ≤ t ^ 2 * (2 * L * C₂ j * Nb) := by
      intro j
      have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (fun _ => (1 : ℝ))
        (fun y => I j y ^ 2) (Icc (-(L - 1)) (L - 1)) (closedBall 0 1)
      simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by linarith : -(L - 1) ≤ L - 1),
        ← Measure.volume_eq_prod] at h1
      rw [h1]
      refine (mul_le_mul (show L - 1 - -(L - 1) ≤ 2 * L by linarith)
        (hsmall j b (U j) (t ^ 2) hb (hUo j) (fun a x hx => hbU a x fun h => hx (mem_iInter.1 h j))
          (hUδ j)) (integral_nonneg fun _ => sq_nonneg _) (by linarith)).trans_eq (by ring)
    have hγ : ∫ z in K, ‖γ z‖ ^ 2 ≤ C₂ k * Nc :=
      (setIntegral_mono_set ((hγc.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _))) (ae_of_all _ fun _ => sq_nonneg _)
        (Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith)) Subset.rfl).eventuallyLE).trans
        (hpull k c hc)
    have hg' : ∫ z in K, g z ≤ t * (∑ j, (2 * L * C₂ j + C₂ k)) * (Nb + Nc) := by
      have hi : ∀ j, IntegrableOn (fun z => I j z.2 ^ 2 / t) K := fun j =>
        ((((hIc j).comp continuous_snd).pow 2).div_const t).continuousOn.integrableOn_compact hK
      have hj : IntegrableOn (fun z => t * ‖γ z‖ ^ 2) K :=
        (continuous_const.mul (hγc.norm.pow 2)).continuousOn.integrableOn_compact hK
      simp only [hg]
      rw [integral_finsetSum (μ := volume.restrict K)
        (f := fun j z => I j z.2 ^ 2 / t + t * ‖γ z‖ ^ 2) _ fun j _ => Integrable.fun_add (hi j) hj,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_add (hi j) hj, integral_div, integral_const_mul]
      calc (∫ z in K, I j z.2 ^ 2) / t + t * ∫ z in K, ‖γ z‖ ^ 2
          ≤ t ^ 2 * (2 * L * C₂ j * Nb) / t + t * (C₂ k * Nc) :=
            add_le_add ((div_le_div_iff_of_pos_right ht).2 (hI j))
              (mul_le_mul_of_nonneg_left hγ ht.le)
        _ ≤ _ := by
            field_simp
            nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * L) (hC₂ j)) hNc,
              mul_nonneg (hC₂ k) hNb]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun z => |r| * (|m₀| * C₁ k) * g z)
      ((continuous_const.mul hgc).continuousOn.integrableOn_compact hK)
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hpt))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hg'
      (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hC₁ k)))).trans_eq (by ring)
  · rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, mul_comm ε |r|]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg r))
      (add_nonneg hNb hNc)
    calc t * Λ ≤ t * (Λ + 1) := by nlinarith
      _ = ε := div_mul_cancel₀ ε (by positivity)

variable (P : PerturbationFamily e)

omit [T2Space M] in
/-- The inner product with one gradient has as derivative along a line the inner product with
the derivative of the gradient. -/
theorem hasDerivAt_l2Inner_grad (i : ℕ) {A b c : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hc : IsConnection c) :
    HasDerivAt (fun s : ℝ => l2Inner e (P.grad i (A + s • b)) c)
      (l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) c) 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨R', hR', hcR⟩ := hc.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  have hcont : ∀ s : ℝ, Continuous fun x => ∑ a, ⟪P.grad i (A + s • b) a x, c a x⟫ := fun s =>
    continuous_finsetSum _ fun a _ => ((P.isGradient i _ (hA.add (hb.smul s))).1 a).1.continuous
      |>.inner (hc a).1.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ)) (s := univ)
    (F := fun s x => ∑ a, ⟪P.grad i (A + s • b) a x, c a x⟫)
    (F' := fun s x => ∑ a, ⟪_root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) s, c a x⟫)
    (bound := fun _ => ∑ _a : Fin 3, K * R * P.weight i * R') univ_mem
    (.of_forall fun s => (hcont s).aestronglyMeasurable)
    ((hcont 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    (continuous_sum_inner_deriv_grad P hA hb hc i).aestronglyMeasurable
    (ae_of_all _ fun x s _ => ?_) (integrable_const _) (ae_of_all _ fun x s _ => ?_)).2
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_inner_le_norm _ _).trans ?_)
    have h := hK i A b R hA hb hR hbR s a x
    rw [iteratedDeriv_one, pow_one] at h
    exact mul_le_mul h (hcR a x) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hK0 hR.le) (P.weight_pos i).le)
  · refine HasDerivAt.fun_sum fun a _ => ?_
    simpa using ((((P.smooth_along i A b hA hb).2 a x).differentiable (by simp) s).hasDerivAt).inner
      ℝ (hasDerivAt_const s (c a x))

/-- **The derivative of the gradient does not concentrate.**  Near finitely many points it is
bounded in square mean by any small multiple of the form it is applied to. -/
theorem exists_isOpen_l2_gradientDeriv_le (π : P.Element) {S : Set M} (hS : S.Finite) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ A b, IsConnection A → IsConnection b →
      (∀ a, ∀ x ∉ U, b a x = 0) →
        ∫ x, ∑ a, ‖P.gradientDeriv π A b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
          ε ^ 2 * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  -- the terms after the first `N` are small by the weights
  obtain ⟨N, hN⟩ := ((π.summable P).hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show P.norm π - ε / (4 * (K + 1)) < P.norm π by
      linarith [show 0 < ε / (4 * (K + 1)) by positivity]))).exists
  have hmem : (fun i => if i < N then 0 else π.1 i) ∈ P.sequences := (π.summable P).of_nonneg_of_le
    (fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) fun i => by
      dsimp only
      split_ifs
      · simp only [abs_zero, mul_zero]; exact mul_nonneg (P.weight_pos i).le (abs_nonneg _)
      · exact le_rfl
  set π' : P.Element := ⟨_, hmem⟩
  have hπ' : P.norm π' ≤ ε / (4 * (K + 1)) := by
    have h : HasSum (fun i => P.weight i * |π'.1 i|)
        (P.norm π - ∑ i ∈ Finset.range N, P.weight i * |π.1 i|) := by
      have h2 := (π.summable P).hasSum.sub (hasSum_sum_of_ne_finset_zero
        (f := fun i => if i < N then P.weight i * |π.1 i| else 0) (s := Finset.range N)
        (L := SummationFilter.unconditional ℕ) fun i hi => by simp_all)
      rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)] at h2
      refine h2.congr_fun fun i => ?_
      change P.weight i * |if i < N then 0 else π.1 i| = _
      split_ifs <;> simp
    rw [show P.norm π' = _ from h.tsum_eq]
    linarith
  -- the first `N` are small near the points
  set ε₁ : ℝ := ε / (4 * (∑ i ∈ Finset.range N, |π.1 i| + 1))
  have hε₁ : 0 < ε₁ := by positivity
  choose U hUo hSU hU using fun i =>
    exists_isOpen_abs_l2Inner_gradient_sub_le (P.data i) (P.isGradient i) hS hε₁
  refine ⟨⋂ i ∈ Finset.range N, U i, isOpen_biInter_finset fun i _ => hUo i,
    subset_iInter₂ fun i _ => hSU i, fun A b hA hb hbU => ?_⟩
  set Nb := ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν
  have hkey : ∀ c, IsConnection c → |l2Inner e (P.gradientDeriv π A b) c| ≤
      ε / 2 * (Nb + ∫ x, ∑ a, ‖c a x‖ ^ 2 ∂ν) := by
    intro c hc
    set Nc := ∫ x, ∑ a, ‖c a x‖ ^ 2 ∂ν
    have hN0 : 0 ≤ Nb + Nc :=
      add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
    set d : ℕ → ℝ := fun i =>
      l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) c
    have hd : ∀ i < N, |d i| ≤ ε₁ * (Nb + Nc) := fun i hi =>
      (hasDerivAt_l2Inner_grad P i hA hb hc).le_of_lip' (by positivity) (.of_forall fun r => by
        rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm]
        exact hU i A b c r hA hb hc fun a x hx =>
          hbU a x fun h => hx (mem_iInter₂.1 h i (Finset.mem_range.2 hi)))
    have hhead : l2Inner e (P.gradientDeriv π A b) c - l2Inner e (P.gradientDeriv π' A b) c =
        ∑ i ∈ Finset.range N, π.1 i * d i := by
      refine ((hasSum_l2Inner_gradientDeriv P π hA hb hc).sub
        (hasSum_l2Inner_gradientDeriv P π' hA hb hc)).unique ?_
      rw [Finset.sum_congr rfl fun i hi =>
        show π.1 i * d i = π.1 i * d i - π'.1 i * d i by simp [π', Finset.mem_range.1 hi]]
      refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
      simp [π', Finset.mem_range.not.1 hi]
    have h1 : |∑ i ∈ Finset.range N, π.1 i * d i| ≤ ε / 4 * (Nb + Nc) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi =>
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hd i (Finset.mem_range.1 hi))
          (abs_nonneg _))).trans ?_)
      rw [← Finset.sum_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hN0
      calc (∑ i ∈ Finset.range N, |π.1 i|) * ε₁
          ≤ (∑ i ∈ Finset.range N, |π.1 i| + 1) * ε₁ := by nlinarith
        _ = ε / 4 := by simp only [ε₁]; field_simp
    have h2 : |l2Inner e (P.gradientDeriv π' A b) c| ≤ ε / 4 * (Nb + Nc) := by
      set w := P.gradientDeriv π' A b
      have hw : IsConnection w := isConnection_gradientDeriv P π' hA hb
      have hint : ∀ {u : Form M}, IsConnection u → Integrable (fun x => ∑ a, ‖u a x‖ ^ 2) ν :=
        fun hu => (continuous_finsetSum _ fun a _ => (hu a).1.continuous.norm.pow 2)
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hs : 0 < ε / 4 := by positivity
      have hKn : K * P.norm π' ≤ ε / 4 := by
        refine (mul_le_mul_of_nonneg_left hπ' hK0).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [l2Inner, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (g := fun x =>
        (ε / 4)⁻¹ * ∑ a, ‖w a x‖ ^ 2 + ε / 4 * ∑ a, ‖c a x‖ ^ 2)
        (((hint hw).const_mul _).add ((hint hc).const_mul _)) (ae_of_all _ fun x => ?_)).trans ?_
      · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_inner_le_norm _ _).trans
          ?_)
        rw [inv_mul_eq_div, div_add' _ _ _ hs.ne', le_div_iff₀ hs]
        nlinarith [sq_nonneg (‖w a x‖ - ε / 4 * ‖c a x‖), sq_nonneg ‖w a x‖,
          sq_nonneg (ε / 4 * ‖c a x‖)]
      · rw [integral_add ((hint hw).const_mul _) ((hint hc).const_mul _), integral_const_mul,
          integral_const_mul, mul_add]
        refine add_le_add ?_ le_rfl
        rw [inv_mul_le_iff₀ hs, ← mul_assoc, ← sq]
        exact (hK π' A b hA hb).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hK0 (tsum_nonneg fun i =>
            mul_nonneg (P.weight_pos i).le (abs_nonneg _))) hKn 2)
          (integral_nonneg fun _ => by positivity))
    rw [sub_eq_iff_eq_add.1 hhead]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  -- test against a multiple of itself
  set u := P.gradientDeriv π A b
  have hu : IsConnection u := isConnection_gradientDeriv P π hA hb
  set X := ∫ x, ∑ a, ‖u a x‖ ^ 2 ∂ν
  have h := hkey (ε⁻¹ • u) (hu.smul _)
  have h1 : l2Inner e u (ε⁻¹ • u) = ε⁻¹ * X := by
    simp only [l2Inner, X, Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← Finset.mul_sum, integral_const_mul, ν]
  have h2 : ∫ x, ∑ a, ‖(ε⁻¹ • u) a x‖ ^ 2 ∂ν = ε⁻¹ ^ 2 * X := by
    simp only [X, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum,
      integral_const_mul]
  rw [h1, h2] at h
  have h3 : ε⁻¹ * X ≤ ε / 2 * (Nb + ε⁻¹ ^ 2 * X) := (le_abs_self _).trans h
  field_simp at h3
  nlinarith

end FarTopology.InstantonClosed
