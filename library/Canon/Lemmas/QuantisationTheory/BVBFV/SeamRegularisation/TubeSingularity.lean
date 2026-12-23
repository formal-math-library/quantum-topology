/-
An inverse power of the distance of two retracted points on a tube.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.NearLimit

/-!
# Singular functions on a tube

Next to an embedded closed manifold of dimension `k` with a smooth retraction, the inverse power
`k - 1` of the distance of the retractions of two points is integrable on pairs, and for `k ≥ 1`
the retractions differ almost everywhere.  Integrals over a ball are averages over translations
along a transverse `k`-plane, on which the retraction does not decrease distances by more than a
factor.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.mul_setLIntegral_le_of_translates`: the averaging.
* `QuantisationTheory.BVBFV.SeamRegularisation.setLIntegral_inv_le_of_antilipschitz`: the bound
  of the averages.
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_tube_integrable`: the tube.
-/

open Set Filter Function MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k N : ℕ}

/-- **Averaging over translations.**  An integral over a ball is bounded by the integrals along
the translates of a small disc. -/
theorem mul_setLIntegral_le_of_translates
    (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin N))
    {ρ R : ℝ} (hJ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) R, ‖J x‖ < ρ)
    {G : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hG : Measurable G) {M : ℝ≥0∞}
    (hM : ∀ y ∈ ball a (2 * ρ), ∫⁻ x in ball 0 R, (ball a ρ).indicator G (y + J x) ≤ M) :
    volume (ball (0 : EuclideanSpace ℝ (Fin k)) R) * ∫⁻ y in ball a ρ, G y ≤
      M * volume (ball a (2 * ρ)) := by
  set g := (ball a ρ).indicator G
  have hg : Measurable g := hG.indicator measurableSet_ball
  have key : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) R,
      ∫⁻ y in ball a ρ, G y = ∫⁻ y in ball a (2 * ρ), g (y + J x) := by
    intro x hx
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_right_eq_self g (J x)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball a (2 * ρ)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      refine indicator_of_notMem (fun h => hy ?_) _
      rw [mem_ball, dist_eq_norm] at h ⊢
      linarith [norm_add_le (y + J x - a) (-J x), norm_neg (J x), hJ x hx,
        show ‖y - a‖ = ‖y + J x - a + -J x‖ by congr 1; abel]
  calc volume (ball (0 : EuclideanSpace ℝ (Fin k)) R) * ∫⁻ y in ball a ρ, G y
      = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin k)) R, ∫⁻ y in ball a (2 * ρ), g (y + J x) := by
        rw [← setLIntegral_congr_fun measurableSet_ball key, setLIntegral_const, mul_comm]
    _ = ∫⁻ y in ball a (2 * ρ), ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin k)) R, g (y + J x) :=
        lintegral_lintegral_swap
          (f := fun (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin N)) => g (y + J x))
          (hg.comp (measurable_snd.add (J.continuous.measurable.comp measurable_fst))).aemeasurable
    _ ≤ ∫⁻ _y in ball a (2 * ρ), M := setLIntegral_mono measurable_const hM
    _ = M * volume (ball a (2 * ρ)) := setLIntegral_const _ _

/-- A map close to a linear map with left bound `K` on a plane does not decrease distances there
by more than the factor `2 K`. -/
theorem norm_le_two_mul_of_approx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f' : EuclideanSpace ℝ (Fin N) →L[ℝ] F}
    (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N)) {K : ℝ≥0} (hK0 : 0 < K)
    (hK : AntilipschitzWith K (f'.comp J)) {v : EuclideanSpace ℝ (Fin k)} {D : F}
    (hD : ‖D - f' (J v)‖ ≤ (2 * K * (‖J‖₊ + 1) : ℝ≥0)⁻¹ * ‖J v‖) : ‖v‖ ≤ 2 * K * ‖D‖ := by
  have h1 : ‖v‖ ≤ K * ‖f' (J v)‖ := by
    have h := hK.le_mul_dist v 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    exact h
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK0
  push_cast at hD
  have h2 : ‖f' (J v)‖ ≤ ‖D‖ + (2 * K * (‖J‖ + 1))⁻¹ * ‖J v‖ := by
    have h5 := norm_sub_le D (D - f' (J v))
    rw [sub_sub_cancel] at h5
    linarith
  have h3 : (K : ℝ) * ((2 * K * (‖J‖ + 1))⁻¹ * ‖J v‖) ≤ ‖v‖ / 2 := by
    rw [show (K : ℝ) * ((2 * K * (‖J‖ + 1))⁻¹ * ‖J v‖) = ‖J v‖ / (2 * (‖J‖ + 1)) by field_simp,
      div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [J.le_opNorm v, norm_nonneg v, norm_nonneg J]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK'.le]

/-- **The averaged bound**: if on the translates of a small disc a map does not decrease distances
by more than a factor, the integral over a ball of the inverse power `k - 1` of its distance to a
value is bounded by a constant of the radii and the factor. -/
theorem setLIntegral_inv_le_of_antilipschitz {m : ℕ}
    (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin N))
    {ρ R : ℝ} (hR : 0 < R) (hJ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R, ‖J x‖ < ρ)
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)} (hfm : Measurable f) {K : ℝ≥0}
    (hcont : ∀ y ∈ ball a (2 * ρ), ContinuousOn (fun x => f (y + J x)) (closedBall 0 R))
    (hanti : ∀ y ∈ ball a (2 * ρ), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
        ‖x - x'‖ ≤ 2 * K * ‖f (y + J x) - f (y + J x')‖) (c : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ y in ball a ρ, ENNReal.ofReal ((‖f y - c‖ ^ (k - 1))⁻¹) ≤
      (∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin k)) (3 * R),
        ENNReal.ofReal ((4 * (K : ℝ)) ^ (k - 1) * (‖x‖ ^ (k - 1))⁻¹)) *
        volume (ball a (2 * ρ)) / volume (ball (0 : EuclideanSpace ℝ (Fin k)) R) := by
  have hBpos : volume (ball (0 : EuclideanSpace ℝ (Fin k)) R) ≠ 0 :=
    (measure_ball_pos volume 0 hR).ne'
  set M : ℝ≥0∞ := ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin k)) (3 * R),
    ENNReal.ofReal ((4 * (K : ℝ)) ^ (k - 1) * (‖x‖ ^ (k - 1))⁻¹)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hBpos) (Or.inl measure_ball_lt_top.ne), mul_comm]
  refine mul_setLIntegral_le_of_translates J a (fun x hx => hJ x (ball_subset_closedBall hx)) ?_
    fun y hy => ?_
  · exact ENNReal.measurable_ofReal.comp ((hfm.sub_const c).norm.pow_const _).inv
  · have hcont' : ContinuousOn (fun x => ‖f (y + J x) - c‖) (closedBall 0 R) :=
      ((hcont y hy).sub continuousOn_const).norm
    obtain ⟨x₀, hx₀, hmin⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR.le⟩ hcont'
    have hlow : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
        ‖x - x₀‖ ≤ 4 * K * ‖f (y + J x) - c‖ := fun x hx => by
      refine (hanti y hy x hx x₀ hx₀).trans ?_
      rw [show (4 : ℝ) * K * ‖f (y + J x) - c‖ = 2 * K * (2 * ‖f (y + J x) - c‖) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f (y + J x)) c (f (y + J x₀)),
        norm_sub_rev c (f (y + J x₀)), show ‖f (y + J x₀) - c‖ ≤ ‖f (y + J x) - c‖ from hmin hx]
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))), x ≠ x₀ ∨ k - 1 = 0 := by
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
      · exact Eventually.of_forall fun x => Or.inr h0
      · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
        exact (Measure.ae_ne volume x₀).mono fun x hx => Or.inl hx
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin k)) R, (ball a ρ).indicator
          (fun y => ENNReal.ofReal ((‖f y - c‖ ^ (k - 1))⁻¹)) (y + J x)
        ≤ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin k)) R,
            ENNReal.ofReal ((4 * (K : ℝ)) ^ (k - 1) * (‖x - x₀‖ ^ (k - 1))⁻¹) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hae, self_mem_ae_restrict measurableSet_ball]
            with x hx hxB
          refine (indicator_le_self _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
          rcases hx with hne | h0
          · have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
            have hl := hlow x (ball_subset_closedBall hxB)
            have hfpos : 0 < ‖f (y + J x) - c‖ := by
              by_contra hcon
              rw [le_antisymm (not_lt.1 hcon) (norm_nonneg _), mul_zero] at hl
              linarith
            rw [← inv_pow, ← inv_pow, ← mul_pow]
            refine pow_le_pow_left₀ (inv_nonneg.2 hfpos.le) ?_ _
            rw [inv_le_iff_one_le_mul₀ hfpos, mul_assoc, mul_comm ‖x - x₀‖⁻¹, ← mul_assoc,
              ← div_eq_mul_inv, one_le_div hpos]
            exact hl
          · simp [h0]
      _ ≤ ∫⁻ x, (ball (0 : EuclideanSpace ℝ (Fin k)) (3 * R)).indicator (fun z =>
            ENNReal.ofReal ((4 * (K : ℝ)) ^ (k - 1) * (‖z‖ ^ (k - 1))⁻¹)) (x + -x₀) := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) R
          · rw [indicator_of_mem hx, ← sub_eq_add_neg, indicator_of_mem]
            rw [mem_ball_zero_iff] at hx ⊢
            rw [mem_closedBall_zero_iff] at hx₀
            linarith [norm_sub_le x x₀]
          · rw [indicator_of_notMem hx]
            exact zero_le
      _ = M := by rw [lintegral_add_right_eq_self (fun z =>
            (ball (0 : EuclideanSpace ℝ (Fin k)) (3 * R)).indicator (fun z =>
              ENNReal.ofReal ((4 * (K : ℝ)) ^ (k - 1) * (‖z‖ ^ (k - 1))⁻¹)) z) (-x₀),
            lintegral_indicator measurableSet_ball]

/-- **Near a point where a map is transverse to a plane**, the inverse power `k - 1` of its
distance to any value has bounded integral, and for `k ≥ 1` each fibre is null. -/
theorem exists_nhds_lintegral_inv_le {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {f' : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)} {a : EuclideanSpace ℝ (Fin N)}
    (hf : HasStrictFDerivAt f f' a) (hfm : Measurable f)
    (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinj : Injective (f'.comp J)) :
    ∃ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W ∧ a ∈ W ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c,
      ∫⁻ y in W, ENNReal.ofReal ((‖f y - c‖ ^ (k - 1))⁻¹) ≤ C ∧
        (1 ≤ k → volume (W ∩ f ⁻¹' {c}) = 0) := by
  obtain ⟨K, hK0, hK⟩ := (f'.comp J).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  set ε : ℝ≥0 := (2 * K * (‖J‖₊ + 1))⁻¹ with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨s, hs, hlin⟩ := hf.approximates_deriv_on_nhds (c := ε) (Or.inr hε)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hs
  set ρ := ρ₀ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  set R := ρ / (2 * (‖J‖ + 1)) with hRdef
  have hR : 0 < R := by positivity
  have hJle : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R, ‖J x‖ < ρ := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    refine (J.le_opNorm x).trans_lt ?_
    have h1 : ‖J‖ * ‖x‖ ≤ ‖J‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have h2 : (‖J‖ + 1) * R = ρ / 2 := by rw [hRdef]; field_simp
    nlinarith
  have hin : ∀ y ∈ ball a (2 * ρ), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
      y + J x ∈ s := fun y hy x hx => hball (by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [show y + J x - a = y - a + J x by abel]
    linarith [norm_add_le (y - a) (J x), hJle x hx])
  have hanti : ∀ y ∈ ball a (2 * ρ), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
      ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R,
        ‖x - x'‖ ≤ 2 * K * ‖f (y + J x) - f (y + J x')‖ := fun y hy x hx x' hx' => by
    refine norm_le_two_mul_of_approx J hK0 hK ?_
    have h2 := hlin (y + J x) (hin y hy x hx) (y + J x') (hin y hy x' hx')
    rwa [add_sub_add_left_eq_sub, ← map_sub] at h2
  have hJlt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) R, ‖J x‖ < ρ := fun x hx =>
    hJle x (ball_subset_closedBall hx)
  have hBpos : volume (ball (0 : EuclideanSpace ℝ (Fin k)) R) ≠ 0 :=
    (measure_ball_pos volume 0 hR).ne'
  have hcont : ∀ y ∈ ball a (2 * ρ), ContinuousOn (fun x => f (y + J x)) (closedBall 0 R) :=
    fun y hy => hlin.continuousOn.comp (continuous_const.add J.continuous).continuousOn
      fun x hx => hin y hy x hx
  have hMtop := ((CrossPropagator.integrableOn_inv_norm_pow k (3 * R)).integrable.const_mul
    ((4 * (K : ℝ)) ^ (k - 1))).lintegral_lt_top.ne
  refine ⟨ball a ρ, isOpen_ball, mem_ball_self hρ, _,
    ENNReal.div_ne_top (ENNReal.mul_ne_top hMtop measure_ball_lt_top.ne) hBpos,
    fun c => ⟨setLIntegral_inv_le_of_antilipschitz J a hR hJle hfm hcont hanti c, ?_⟩⟩
  intro hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set T := f ⁻¹' {c} with hT
  have hTm : MeasurableSet T := hfm (measurableSet_singleton c)
  have h := mul_setLIntegral_le_of_translates J a hJlt
    (G := T.indicator fun _ => 1) (measurable_const.indicator hTm) (M := 0) fun y hy => by
    refine le_of_eq ((setLIntegral_congr_fun_ae measurableSet_ball ?_).trans lintegral_zero)
    have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin k)) R ∩
        {x | f (y + J x) = c}).Subsingleton := fun x hx x' hx' => by
      have := hanti y hy x hx.1 x' hx'.1
      rw [hx.2, hx'.2, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero volume)] with x hx hxB
    by_cases hm : y + J x ∈ ball a ρ
    · rw [indicator_of_mem hm, indicator_of_notMem]
      exact fun hc => hx ⟨ball_subset_closedBall hxB, hc⟩
    · rw [indicator_of_notMem hm]
  rw [zero_mul, nonpos_iff_eq_zero, mul_eq_zero, lintegral_indicator hTm,
    setLIntegral_const, one_mul, Measure.restrict_apply hTm] at h
  rw [inter_comm]
  exact h.resolve_left hBpos

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] [CompactSpace S]

/-- **The tube.**  On a compact neighbourhood of an embedded closed manifold in the domain of its
retraction the inverse power `k - 1` of the distance of the retractions is integrable on pairs,
and for `k ≥ 1` they differ almost everywhere. -/
theorem exists_tube_integrable {ι : S → EuclideanSpace ℝ (Fin N)}
    {r : EuclideanSpace ℝ (Fin N) → S} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U)
    (hιU : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x) :
    ∃ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L ∧ range ι ⊆ interior L ∧ L ⊆ U ∧
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        (‖ι (r y.1) - ι (r y.2)‖ ^ (k - 1))⁻¹) (L ×ˢ L) (volume.prod volume) ∧
      (1 ≤ k → ∀ᵐ y ∂(volume.prod volume).restrict (L ×ˢ L), r y.1 ≠ r y.2) := by
  classical
  set f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := U.piecewise (ι ∘ r) fun _ => 0
  have hιr : ContDiffOn ℝ ∞ (ι ∘ r) U := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
  have hfU : ∀ y ∈ U, f y = ι (r y) := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hfm : Measurable f :=
    hιr.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hloc : ∀ x : S, ∃ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W ∧ ι x ∈ W ∧ ∃ C : ℝ≥0∞,
      C ≠ ⊤ ∧ ∀ c, ∫⁻ y in W, ENNReal.ofReal ((‖f y - c‖ ^ (k - 1))⁻¹) ≤ C ∧
        (1 ≤ k → volume (W ∩ f ⁻¹' {c}) = 0) := by
    intro x
    set e := extChartAt (𝓡 k) x
    have hu₀ := mem_extChartAt_target (I := 𝓡 k) x
    have hT : IsOpen e.target := isOpen_extChartAt_target x
    have hφ : ContDiffAt ℝ ∞ (ι ∘ e.symm) (e x) :=
      (contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
        ).contDiffAt (hT.mem_nhds hu₀)
    have hφx : (ι ∘ e.symm) (e x) = ι x := congrArg ι (extChartAt_to_inv (I := 𝓡 k) x)
    have hfA : ContDiffAt ℝ ∞ f (ι x) :=
      (hιr.contDiffAt (hU.mem_nhds (hιU x))).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds (hιU x)) hfU)
    have her : ContDiffAt ℝ ∞ (e ∘ r) (ι x) := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rw [hrι]; exact mem_chart_source _ x)).comp _
        (hr.contMDiffAt (hU.mem_nhds (hιU x))))
    set J := fderiv ℝ (ι ∘ e.symm) (e x)
    have hd := (hφ.differentiableAt (by simp)).hasFDerivAt
    have hleft : HasFDerivAt ((e ∘ r) ∘ (ι ∘ e.symm))
        ((fderiv ℝ (e ∘ r) (ι x)).comp J) (e x) :=
      HasFDerivAt.comp (e x) (by rw [hφx]; exact (her.differentiableAt (by simp)).hasFDerivAt) hd
    have hid : (fderiv ℝ (e ∘ r) (ι x)).comp J = ContinuousLinearMap.id ℝ _ :=
      hleft.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (eventually_of_mem (hT.mem_nhds hu₀)
        fun u hu => by simp [comp_apply, hrι, e.right_inv hu, id]))
    have hsame : HasFDerivAt (f ∘ (ι ∘ e.symm)) ((fderiv ℝ f (ι x)).comp J) (e x) :=
      HasFDerivAt.comp (e x) (by rw [hφx]; exact (hfA.differentiableAt (by simp)).hasFDerivAt) hd
    have hJ : (fderiv ℝ f (ι x)).comp J = J :=
      hsame.unique (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        simp [comp_apply, hfU _ (hιU _), hrι]))
    refine exists_nhds_lintegral_inv_le (hfA.hasStrictFDerivAt (by simp)) hfm J ?_
    rw [hJ]
    intro u v huv
    have := congrArg (fderiv ℝ (e ∘ r) (ι x)) huv
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at this
  choose W hWo hWm C hC hCW using hloc
  have hcomp : IsCompact (range ι) := isCompact_range hι.continuous
  obtain ⟨L, hL, hιL, hLsub⟩ := exists_compact_between hcomp ((isOpen_iUnion hWo).inter hU)
    (range_subset_iff.2 fun x => ⟨mem_iUnion.2 ⟨x, hWm x⟩, hιU x⟩)
  obtain ⟨T, hT⟩ := hL.elim_finite_subcover W hWo (hLsub.trans inter_subset_left)
  have hLU : L ⊆ U := hLsub.trans inter_subset_right
  have hbound : ∀ c, ∫⁻ y in L, ENNReal.ofReal ((‖f y - c‖ ^ (k - 1))⁻¹) ≤
      ∑ x ∈ T, C x := fun c => by
    refine (lintegral_mono_set hT).trans ?_
    rw [show (⋃ x ∈ T, W x) = ⋃ x : (T : Set S), W x from biUnion_eq_iUnion _ _]
    refine (lintegral_iUnion_le _ _).trans (le_of_eq_of_le (tsum_fintype _) ?_)
    exact (Finset.sum_coe_sort T fun x => ∫⁻ y in W x,
        ENNReal.ofReal ((‖f y - c‖ ^ (k - 1))⁻¹)).le.trans
      (Finset.sum_le_sum fun x _ => (hCW x c).1)
  have hnull : 1 ≤ k → ∀ c, volume (L ∩ f ⁻¹' {c}) = 0 := fun hk c =>
    measure_mono_null (inter_subset_inter_left _ hT) (by
      rw [iUnion₂_inter]
      exact (measure_biUnion_null_iff T.countable_toSet).2 fun x _ => (hCW x c).2 hk)
  have hLm := hL.measurableSet
  have hprod : (volume.prod volume).restrict (L ×ˢ L) =
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict L).prod (volume.restrict L) :=
    (Measure.prod_restrict L L).symm
  have hpm : Measurable fun y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      (‖f y.1 - f y.2‖ ^ (k - 1))⁻¹ :=
    (((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).norm.pow_const _).inv
  refine ⟨L, hL, hιL, hLU, ?_, fun hk => ?_⟩
  · refine IntegrableOn.congr_fun (f := fun y => (‖f y.1 - f y.2‖ ^ (k - 1))⁻¹) ?_
      (fun y hy => by simp only [hfU _ (hLU hy.1), hfU _ (hLU hy.2)]) (hLm.prod hLm)
    refine ⟨hpm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity), hprod,
      lintegral_prod_symm' (fun y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        ENNReal.ofReal ((‖f y.1 - f y.2‖ ^ (k - 1))⁻¹)) (ENNReal.measurable_ofReal.comp hpm)]
    refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun y _ => hbound (f y)) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ((ENNReal.sum_lt_top).2 fun x _ => lt_top_iff_ne_top.2 (hC x))
      hL.measure_lt_top
  · have hne : ∀ᵐ y ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict L).prod
        (volume.restrict L), f y.1 ≠ f y.2 := by
      refine (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (hfm.comp measurable_fst) (hfm.comp measurable_snd)).compl).2
        (Eventually.of_forall fun y₁ => ?_)
      rw [ae_iff, Measure.restrict_apply
        (by simpa using measurableSet_eq_fun (measurable_const (a := f y₁)) hfm)]
      refine measure_mono_null ?_ (hnull hk (f y₁))
      rintro y ⟨hy, hyL⟩
      exact ⟨hyL, (not_not.1 hy).symm⟩
    rw [← hprod] at hne
    filter_upwards [hne, self_mem_ae_restrict (hLm.prod hLm)] with y hy hyL hrr
    exact hy (by rw [hfU _ (hLU hyL.1), hfU _ (hLU hyL.2), hrr])

end QuantisationTheory.BVBFV.SeamRegularisation

end
