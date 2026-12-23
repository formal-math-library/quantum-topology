/-
The clock of a rigid disc sees how the disc moves in the time.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.TranslationNonzero
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeanEnds
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.TestFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans

/-!
# Clocks of rigid discs

The linearised equation of a rigid disc has a kernel of dimension one, which contains the velocity
of the disc in the time. So its clock sees this velocity: the mean position of a point of the disc,
as a function of the time, is not constant in the mean.

## Main results

* `SeibergWitten.HeegaardPlug.discMeans_velocity`: the clock and the velocity.
* `SeibergWitten.HeegaardPlug.discMeans_ne_zero`: the clock sees the velocity.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory Metric
open FurtherProofs.MonopoleKnot Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {K : Set S}

/-- The sum over the points of a tuple of the function of a clock. -/
private theorem sum_weight (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K) {ζ : ℂ}
    (hre : ζ.re ∈ tsupport C.re) (him : ζ.im ∈ tsupport C.im) :
    ((points (stripForm u (ζ.re, ζ.im))).map C.weight).sum = ⟪C.direction,
      C.center + coordinate C.chart C.center C.radius (stripForm u (ζ.re, ζ.im))⟫ := by
  obtain ⟨s, hs⟩ : ∃ s, s = C.chart.symm (C.center +
    coordinate C.chart C.center C.radius (stripForm u (ζ.re, ζ.im))) := ⟨_, rfl⟩
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate
    (C.isStripClock.mem_onePoint ζ hre him) hs
  have h5 := (C.weight_eq ζ hre him).self_of_nhds
  rw [← hs] at h5
  rw [h1, Multiset.map_cons, Multiset.sum_cons, h5, coordinate_eq h1 h2 h3 h4, add_sub_cancel,
    Multiset.sum_eq_zero, add_zero]
  intro w hw
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hw
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := C.tsupport_subset_diff h
  have h6 := C.isStripClock.closedBall_subset (ball_subset_closedBall hz)
  refine (h4 _ hq (C.chart.map_target h6)).not_gt ?_
  rw [C.chart.right_inv h6]
  exact mem_ball_iff_norm.1 hz

/-- Means with the velocity of a weight. -/
private theorem integral_velocity {β m : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β)
    (hm : Continuous m) (A B : ℝ) : ∫ t, -deriv (fun t => β (-t)) t * (A - B * m (-(t + 0))) =
      -(B * ∫ t, deriv β t * m t) := by
  have h1 : Continuous (deriv β) := hβ.continuous_deriv (by simp)
  have h2 := h1.integrable_of_hasCompactSupport (μ := volume) hc.deriv
  have h3 : ∫ t, deriv β t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hβ.differentiable (by simp) t).hasDerivAt) h2
      (hβ.continuous.integrable_of_hasCompactSupport hc)
  have h4 : Integrable fun t => B * (deriv β t * m t) :=
    ((h1.mul hm).integrable_of_hasCompactSupport hc.deriv.mul_right).const_mul B
  have h5 := integral_neg_eq_self (fun t => deriv β t * A - B * (deriv β t * m t)) volume
  rw [integral_sub (h2.mul_const A) h4, integral_mul_const, h3, zero_mul, zero_sub,
    integral_const_mul] at h5
  refine (integral_congr_ae (.of_forall fun t => ?_)).trans h5
  simp only [deriv_comp_neg β, add_zero]
  ring

variable [RiemannSurface S] [Nonempty S]

/-- The mean velocity of the point that a clock sees. -/
private theorem integral_deriv_mul_discMean {z : S} {n : ℕ} (D : RegularDisc p a b z x y u n)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K) {v : ℝ × ℝ → Fin g → ℂ}
    (hv : EqOn v (GLUB.chartVelocity D.inverse (stripForm u)) (Ioo 0 1 ×ˢ univ)) {h : S × ℝ → ℝ}
    (hh : ∀ q, h q = -(C.re (2 - q.2) * C.weight q.1)) :
    ∫ t, deriv C.im t * discMean u h t =
      ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
        pointVelocity D.chart C.chart C.center C.radius
          ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im)) (v (ζ.re, ζ.im))⟫ := by
  have hC := C.isStripClock
  -- the clock sees the tuples in an open set, where it is smooth
  obtain ⟨O, hO⟩ : ∃ O, O = verticalStrip 0 1 ∩
    (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ⁻¹' onePoint C.chart C.center C.radius g := ⟨_, rfl⟩
  have h1 : IsOpen O := by
    rw [hO]
    exact ContinuousOn.isOpen_inter_preimage (fun ζ hζ =>
      (contMDiffAt_stripForm D.isHolomorphicDisk hζ).continuousAt.continuousWithinAt)
        (isOpen_Ioo.preimage continuous_re) (isOpen_onePoint hC.closedBall_subset)
  have h2 : tsupport C.re ×ℂ tsupport C.im ⊆ O := fun ζ hζ => by
    rw [hO]
    exact ⟨hC.tsupport_subset hζ.1, hC.mem_onePoint ζ hζ.1 hζ.2⟩
  have hre : IsCompact (tsupport C.re) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport C.re) (hC.tsupport_subset.trans Ioo_subset_Icc_self)
  have h3 := hre.reProdIm hC.hasCompactSupport
  let f (ζ : ℂ) : ℝ := C.re ζ.re * C.im ζ.im
  let G (ζ : ℂ) : ℝ :=
    ⟪C.direction, C.center + coordinate C.chart C.center C.radius (stripForm u (ζ.re, ζ.im))⟫
  have h4 : ContDiff ℝ ∞ f :=
    (hC.contDiff_re.comp reCLM.contDiff).mul (hC.contDiff_im.comp imCLM.contDiff)
  have h5 : ContDiffOn ℝ 1 G O := fun ζ hζ => by
    rw [hO] at hζ
    have h5 := ((contMDiffOn_coordinate hC.mem_maximalAtlas hC.closedBall_subset).contMDiffAt
      ((isOpen_onePoint hC.closedBall_subset).mem_nhds hζ.2)).comp ζ
        (contMDiffAt_stripForm D.isHolomorphicDisk hζ.1)
    exact ((innerSL ℝ C.direction).contDiff.contDiffAt.comp ζ (contDiffAt_const.add
      ((h5.contDiffAt.restrict_scalars ℝ).of_le le_top))).contDiffWithinAt
  have h6 (ζ : ℂ) (hζ : ζ ∉ tsupport C.re ×ℂ tsupport C.im) : f ζ = 0 := by
    by_contra h
    exact hζ ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  have key := Gauge.AxelrodSinger.integral_fderiv_mul_eq_neg (μ := volume) h1 h4 h3 h2 h6 h5 I
  have hI {F : ℂ → ℝ} {ζ : ℂ} (hF : DifferentiableAt ℝ F ζ) :
      HasDerivAt (fun t => F ⟨ζ.re, t⟩) (fderiv ℝ F ζ I) ζ.im := by
    have h1 : HasDerivAt (fun t : ℝ => (⟨ζ.re, t⟩ : ℂ)) I ζ.im := by
      simpa [mk_eq_add_mul_I] using (ofRealCLM.hasDerivAt.mul_const I).const_add (ζ.re : ℂ)
    exact HasFDerivAt.comp_hasDerivAt ζ.im hF.hasFDerivAt h1
  have h7 : ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
      pointVelocity D.chart C.chart C.center C.radius
        ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im)) (v (ζ.re, ζ.im))⟫ =
      ∫ ζ in tsupport C.re ×ℂ tsupport C.im, f ζ * fderiv ℝ G ζ I := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
      rw [show C.re ζ.re * C.im ζ.im = 0 from h6 ζ hζ, zero_smul, inner_zero_left]]
    refine setIntegral_congr_fun h3.isClosed.measurableSet fun ζ hζ => ?_
    have h9 : (ζ.re, ζ.im) ∈ Ioo 0 1 ×ˢ univ := ⟨hC.tsupport_subset hζ.1, trivial⟩
    have h7 : (ζ.re, ζ.im) ∈ strip := prod_mono_left Ioo_subset_Icc_self h9
    have h8 := (innerSL ℝ C.direction).hasFDerivAt.comp_hasDerivAt ζ.im (HasDerivAt.const_add
      C.center (hasDerivAt_coordinate D.isDiscChart D.isSmoothUpToBoundary D.isSectionOf
        hC.mem_maximalAtlas hC.closedBall_subset h7 (hC.mem_onePoint ζ hζ.1 hζ.2)))
    beta_reduce
    rw [real_inner_smul_left, hv h9]
    exact congrArg (f ζ * ·) (h8.unique
      (hI ((h5.contDiffAt (h1.mem_nhds (h2 hζ))).differentiableAt one_ne_zero)))
  rw [h7, ← neg_eq_iff_eq_neg.2 key]
  have h8 (ζ : ℂ) : fderiv ℝ f ζ I = C.re ζ.re * deriv C.im ζ.im :=
    (hI (h4.differentiable (by simp) ζ)).unique
      ((hC.contDiff_im.differentiable (by simp) ζ.im).hasDerivAt.const_mul (C.re ζ.re))
  let P (q : ℝ × ℝ) : ℝ :=
    deriv C.im q.2 * (C.re q.1 * ((points (stripForm u q)).map C.weight).sum)
  have h9 {q : ℝ × ℝ} (hq : q ∈ tsupport C.re ×ˢ tsupport C.im) :
      P q = fderiv ℝ f ⟨q.1, q.2⟩ I * G ⟨q.1, q.2⟩ := by
    rw [h8, mul_comm (C.re _), mul_assoc]
    exact congrArg (fun w => deriv C.im q.2 * (C.re q.1 * w))
      (sum_weight C (ζ := ⟨q.1, q.2⟩) hq.1 hq.2)
  have h10 : Function.support P ⊆ tsupport C.re ×ˢ tsupport C.im := fun q hq =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hq)),
      support_deriv_subset (left_ne_zero_of_mul hq)⟩
  have h11 : Integrable P := by
    have h12 : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) := by
      simpa [mk_eq_add_mul_I] using by fun_prop
    refine (integrableOn_iff_integrable_of_support_subset h10).1 (ContinuousOn.integrableOn_compact
      (hre.prod hC.hasCompactSupport) (ContinuousOn.congr ?_ fun q hq => h9 hq))
    exact (((h4.continuous_fderiv (by simp)).comp h12).clm_apply continuous_const).continuousOn.mul
      (h5.continuousOn.comp h12.continuousOn fun q hq => h2 hq)
  have h12 (t : ℝ) : discMean u h t =
      -∫ s, C.re s * ((points (stripForm u (s, t))).map C.weight).sum := by
    rw [discMean, ← intervalIntegral.integral_eq_integral_of_support_subset (a := 0) (b := 1)
      fun s hs => Ioo_subset_Ioc_self (hC.tsupport_subset (subset_tsupport _
        (left_ne_zero_of_mul hs))), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [hh, Multiset.sum_map_mul_left]
  calc
    _ = -∫ t, ∫ s, P (s, t) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun t => ?_)
      beta_reduce
      rw [h12, mul_neg]
      exact congrArg Neg.neg (integral_const_mul _ _).symm
    _ = -∫ ζ : ℂ, P (ζ.re, ζ.im) := by
      rw [← integral_prod_symm P h11]
      exact congrArg _ (volume_preserving_equiv_real_prod.integral_comp' P).symm
    _ = _ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun ζ : ℂ => P (ζ.re, ζ.im))
        fun ζ hζ => by_contra fun h => hζ (h10 h)]
      exact congrArg Neg.neg (setIntegral_congr_fun h3.isClosed.measurableSet fun ζ hζ => h9 hζ)

variable [CompactSpace S] {c : OpenPartialHomeomorph S ℂ}

/-- **The clock of a disc and its velocity.** The means along the disc, as functions of the time,
change by the product of the clock with the velocity of the disc. -/
theorem discMeans_velocity {z : S} {n : ℕ} (D : RegularDisc p a b z x y u n)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K) {k : Weight × PageFunction c}
    (hk : ∀ t, k.1.1 t = C.im (-t)) (hk' : ∀ q, k.2.1 q = -(C.re (2 - q.2) * C.weight q.1))
    (B : PageFunction c → ℝ) {v : ℝ × ℝ → Fin g → ℂ}
    (hv : EqOn v (GLUB.chartVelocity D.inverse (stripForm u)) (Ioo 0 1 ×ˢ univ)) :
    discMeans B u 0 (Prod.map Weight.velocity id k) =
      -(4 * Real.pi * ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
        pointVelocity D.chart C.chart C.center C.radius
          ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im)) (v (ζ.re, ζ.im))⟫) := by
  have hC := C.isStripClock
  obtain ⟨⟨ρ, hρ⟩, q⟩ := k
  obtain rfl : ρ = fun t => C.im (-t) := funext hk
  rw [← integral_deriv_mul_discMean D C hv hk']
  exact integral_velocity hC.contDiff_im hC.hasCompactSupport
    (continuous_discMean D.isWhitneyDisk q.2.1.continuous).1 (B q) (4 * Real.pi)

/-- **The clock of a rigid disc** sees how the disc moves in the time. -/
theorem discMeans_ne_zero (hxy : x ≠ y) (D : RegularDisc p a b (c.symm 0) y x u 1)
    {H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (h : D.AreClocks H) : ∃ k : Weight × PageFunction c, (∀ t, k.1.1 t = (H 0).im (-t)) ∧
      (∀ q, k.2.1 q = -((H 0).re (2 - q.2) * (H 0).weight q.1)) ∧
      ∀ C : PageFunction c → ℝ, discMeans C u 0 (Prod.map Weight.velocity id k) ≠ 0 := by
  have hC := (H 0).isStripClock
  -- the velocity of the disc is not zero
  obtain ⟨η, h1, h2⟩ := exists_velocity_of_disc D.isDiscChart D.two_lt D.ne_top
    D.isWhitneyDisk D.isHolomorphicDisk D.isSmoothUpToBoundary D.hasExponentialEnds D.isSectionOf
  obtain ⟨q, hq, h3⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc D.isDiscChart D.isWhitneyDisk
    ⟨⟨I, by simp⟩, (D.isWhitneyDisk.2.1 _ rfl).trans_ne hxy⟩
    (StripDisc.contMDiffOn_stripForm D.isHolomorphicDisk.1) fun q hq =>
      (D.isSectionOf.eq_inverse D.isDiscChart ⟨Ioo_subset_Icc_self hq, trivial⟩).1
  have h4 : η ≠ 0 := fun h4 => h3 (by
    rw [← h2 ⟨Ioo_subset_Icc_self hq, trivial⟩, h4]
    simp)
  obtain ⟨k, hk⟩ : ∃ k : PageFunction c,
      ∀ q, k.1 q = -((H 0).re (2 - q.2) * (H 0).weight q.1) := by
    have h5 : tsupport (fun q : S × ℝ => -((H 0).re (2 - q.2) * (H 0).weight q.1)) ⊆
        tsupport (H 0).weight ×ˢ ((2 - ·) ⁻¹' tsupport (H 0).re) := closure_minimal (fun q hq =>
      have h5 := neg_ne_zero.1 hq
      ⟨subset_tsupport _ (right_ne_zero_of_mul h5), subset_tsupport _ (left_ne_zero_of_mul h5)⟩)
        ((isClosed_tsupport _).prod ((isClosed_tsupport _).preimage (by fun_prop)))
    refine ⟨⟨_, ((hC.contDiff_re.contMDiff.comp (contMDiff_const.sub contMDiff_snd)).mul
      ((H 0).contMDiff_weight.comp contMDiff_fst)).neg, ?_, h5.trans (prod_mono (fun s hs =>
        ((H 0).tsupport_subset_diff hs).2) fun s hs => ?_)⟩, fun _ => rfl⟩
    · exact ((isClosed_tsupport _).isCompact.prod ((Homeomorph.subLeft 2).isCompact_preimage.2
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hC.tsupport_subset.trans
          Ioo_subset_Icc_self)))).of_isClosed_subset (isClosed_tsupport _) h5
    · have h6 := hC.tsupport_subset hs
      exact ⟨by linarith [h6.2], by linarith [h6.1]⟩
  refine ⟨(⟨fun t => (H 0).im (-t), hC.contDiff_im.comp contDiff_neg,
    hC.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)⟩, k), fun _ => rfl, hk, fun C h5 => ?_⟩
  rw [discMeans_velocity D (H 0) (fun _ => rfl) hk C (h2.mono (prod_mono_left Ioo_subset_Icc_self)),
    neg_eq_zero] at h5
  exact h4 (h η h1 (Fin.forall_fin_one.2
    ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero four_ne_zero Real.pi_ne_zero))))

end SeibergWitten.HeegaardPlug
