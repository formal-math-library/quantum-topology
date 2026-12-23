/-
Functions on the square of a closed manifold that cut off the diagonal.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cut-offs at the diagonal

A smooth embedding of a closed manifold in a Euclidean space gives the coordinate differences of
two points and the cut-offs `τ ((k + 1) ^ 2 r ^ 2 - 1)`, `r` the distance of the images.  They
vanish near the diagonal, tend to one off it, and their differentials are combinations of the
differentials of the differences, with coefficients that stay bounded after multiplication by the
difference of a smooth function at the two points.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.coordinateGap`, `squaredGap`, `cutoff`,
  `cutoffCoefficient`.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.differential_cutoff`
* `QuantisationTheory.BVBFV.RegularPrimitive.exists_abs_cutoffCoefficient_mul_sub_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  (ε : N → EuclideanSpace ℝ (Fin D))

/-- The difference of a coordinate at two points. -/
def coordinateGap (i : Fin D) (x : N × N) : ℝ :=
  ε x.1 i - ε x.2 i

/-- The square of the distance of two points. -/
def squaredGap (x : N × N) : ℝ :=
  ∑ i, coordinateGap ε i x ^ 2

/-- The cut-off of index `k`. -/
def cutoff (k : ℕ) (x : N × N) : ℝ :=
  Real.smoothTransition ((k + 1 : ℝ) ^ 2 * squaredGap ε x - 1)

/-- The coefficient of the differential of a difference in that of the cut-off. -/
def cutoffCoefficient (k : ℕ) (i : Fin D) (x : N × N) : ℝ :=
  deriv Real.smoothTransition ((k + 1 : ℝ) ^ 2 * squaredGap ε x - 1) *
    ((k + 1 : ℝ) ^ 2 * (2 * coordinateGap ε i x))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The squared gap is the squared distance of the images. -/
theorem squaredGap_eq_norm (x : N × N) : squaredGap ε x = ‖ε x.1 - ε x.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [coordinateGap]

/-- The derivative of the transition is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ C, ∀ s, |deriv Real.smoothTransition s| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hC s hs).trans (le_max_left _ _)
  · suffices h : deriv Real.smoothTransition s = 0 by simp [h]
    rcases not_and_or.1 hs with h | h
    · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (eventually_of_mem
        (Iio_mem_nhds (not_le.1 h)) fun u hu => Real.smoothTransition.zero_of_nonpos (le_of_lt hu))]
      exact deriv_const _ _
    · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (eventually_of_mem
        (Ioi_mem_nhds (not_le.1 h)) fun u hu => Real.smoothTransition.one_of_one_le (le_of_lt hu))]
      exact deriv_const _ _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The cut-offs are bounded by one. -/
theorem abs_cutoff_le_one (k : ℕ) (x : N × N) : |cutoff ε k x| ≤ 1 := by
  rw [cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- Off the diagonal the coefficients are eventually zero. -/
theorem eventually_cutoffCoefficient_eq_zero {ε : N → EuclideanSpace ℝ (Fin D)}
    (hinj : Injective ε) (i : Fin D) {x : N × N} (h : x.1 ≠ x.2) :
    ∀ᶠ k : ℕ in atTop, cutoffCoefficient ε k i x = 0 := by
  have hpos : 0 < squaredGap ε x := by
    rw [squaredGap_eq_norm]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne h))) 2
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / squaredGap ε x))]
    with k hk
  have h2 : 2 < (k : ℝ) * squaredGap ε x := (div_lt_iff₀ hpos).1 hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (1 : ℝ) < (k + 1 : ℝ) ^ 2 * squaredGap ε x - 1 := by
    nlinarith [mul_nonneg (mul_nonneg hk0 hk0) hpos.le]
  rw [cutoffCoefficient, EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (eventually_of_mem
    (Ioi_mem_nhds h3) fun u hu => Real.smoothTransition.one_of_one_le (le_of_lt hu)), deriv_const,
    zero_mul]

variable {ε} [IsManifold (𝓡 n) ∞ N] (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
include hε

omit [IsManifold (𝓡 n) ∞ N] in
/-- The differences of the coordinates are smooth. -/
theorem contMDiff_coordinateGap (i : Fin D) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (coordinateGap ε i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp (hε.comp contMDiff_fst)).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp (hε.comp contMDiff_snd))

omit [IsManifold (𝓡 n) ∞ N] in
/-- The squared gap is smooth. -/
theorem contMDiff_squaredGap :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (squaredGap ε) := by
  have h : ContDiff ℝ ∞ fun u : Fin D → ℝ => ∑ i, u i ^ 2 :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
  exact h.contMDiff.comp (contMDiff_pi_space.2 fun i => contMDiff_coordinateGap hε i)

omit [IsManifold (𝓡 n) ∞ N] in
/-- The cut-offs are smooth. -/
theorem contMDiff_cutoff (k : ℕ) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (cutoff ε k) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((k + 1 : ℝ) ^ 2 * s - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact h.contMDiff.comp (contMDiff_squaredGap hε)

omit [IsManifold (𝓡 n) ∞ N] in
/-- The cut-off vanishes near the diagonal. -/
theorem eventually_cutoff_eq_zero (k : ℕ) {x : N × N} (h : x.1 = x.2) :
    ∀ᶠ z in 𝓝 x, cutoff ε k z = 0 := by
  have hc : Continuous fun z => (k + 1 : ℝ) ^ 2 * squaredGap ε z - 1 :=
    (continuous_const.mul (contMDiff_squaredGap hε).continuous).sub continuous_const
  refine ((hc.tendsto x).eventually (Iio_mem_nhds (show _ < (0 : ℝ) from ?_))).mono fun z hz =>
    Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
  simp [squaredGap, coordinateGap, h]

omit [IsManifold (𝓡 n) ∞ N] in
/-- Off the diagonal the cut-offs are eventually one, near each point. -/
theorem eventually_cutoff_eq_one (hinj : Injective ε) {x : N × N} (h : x.1 ≠ x.2) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ z in 𝓝 x, cutoff ε k z = 1 := by
  have hpos : 0 < squaredGap ε x := by
    rw [squaredGap_eq_norm]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne h))) 2
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / squaredGap ε x))]
    with k hk
  have hc : Continuous fun z => (k + 1 : ℝ) ^ 2 * squaredGap ε z - 1 :=
    (continuous_const.mul (contMDiff_squaredGap hε).continuous).sub continuous_const
  refine ((hc.tendsto x).eventually (Ioi_mem_nhds (show (1 : ℝ) < _ from ?_))).mono fun z hz =>
    Real.smoothTransition.one_of_one_le (le_of_lt hz)
  have h2 : 2 < (k : ℝ) * squaredGap ε x := (div_lt_iff₀ hpos).1 hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg (mul_nonneg hk0 hk0) hpos.le]

omit [IsManifold (𝓡 n) ∞ N] in
/-- Off the diagonal the cut-offs tend to one. -/
theorem tendsto_cutoff (hinj : Injective ε) {x : N × N} (h : x.1 ≠ x.2) :
    Tendsto (fun k => cutoff ε k x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_cutoff_eq_one hε hinj h).mono fun _ hk =>
    hk.self_of_nhds.symm)

omit [IsManifold (𝓡 n) ∞ N] in
/-- The coefficients of the differential of the cut-offs are smooth. -/
theorem contMDiff_cutoffCoefficient (k : ℕ) (i : Fin D) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (cutoffCoefficient ε k i) := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := by
    have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact contDiff_infty_iff_deriv.1 this |>.2
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv Real.smoothTransition
      ((k + 1 : ℝ) ^ 2 * p.1 - 1) * ((k + 1 : ℝ) ^ 2 * (2 * p.2)) :=
    (hd.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
      (contDiff_const.mul (contDiff_const.mul contDiff_snd))
  exact h.contMDiff.comp ((contMDiff_squaredGap hε).prodMk_space (contMDiff_coordinateGap hε i))

/-- **The differential of the cut-off.** -/
theorem differential_cutoff (k : ℕ) (x : N × N) :
    Manifold.differential ((𝓡 n).prod (𝓡 n)) (cutoff ε k) x =
      ∑ i, cutoffCoefficient ε k i x •
        Manifold.differential ((𝓡 n).prod (𝓡 n)) (coordinateGap ε i) x := by
  set c : ℝ := (k + 1 : ℝ) ^ 2
  set u : Fin D → ℝ := fun i => coordinateGap ε i x
  have hg : ∀ i, MDifferentiableAt ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) (coordinateGap ε i) x := fun i =>
    (contMDiff_coordinateGap hε i).mdifferentiable (by simp) x
  have hG : HasMFDerivAt ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, Fin D → ℝ)
      (fun z i => coordinateGap ε i z) x
      (ContinuousLinearMap.pi fun i =>
        (show EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
          mfderiv ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) (coordinateGap ε i) x)) := by
    refine ⟨continuousAt_pi.2 fun i => (hg i).continuousAt, ?_⟩
    exact hasFDerivWithinAt_pi.2 fun i => (hg i).hasMFDerivAt.2
  have hq : HasFDerivAt (fun w : Fin D → ℝ => c * (∑ i, w i ^ 2) - 1)
      (c • ∑ i, (2 * u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) i) u := by
    refine ((HasFDerivAt.fun_sum fun i _ => ?_).const_mul c).sub_const 1
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) i u).pow 2
  have hΦ : HasFDerivAt
      (fun w : Fin D → ℝ => Real.smoothTransition (c * (∑ i, w i ^ 2) - 1))
      (deriv Real.smoothTransition (c * (∑ i, u i ^ 2) - 1) •
        (c • ∑ i, (2 * u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) i)) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      _).hasDerivAt.comp_hasFDerivAt u hq
  have hd := (hΦ.hasMFDerivAt.comp x hG).mfderiv
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun j => by fin_cases j; rfl
  rw [hv, ContinuousAlternatingMap.sum_apply,
    differential_apply ((contMDiff_cutoff hε k).mdifferentiable (by simp) x)]
  simp only [ContinuousAlternatingMap.smul_apply]
  simp only [fun i => differential_apply (hg i) (v 0)]
  refine (congrArg (fun T : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    T (v 0)) hd).trans ?_
  have key : ∀ w : Fin D → ℝ, (deriv Real.smoothTransition (c * (∑ i, u i ^ 2) - 1) •
      (c • ∑ i, (2 * u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) i)) w =
        ∑ i, cutoffCoefficient ε k i x * w i := fun w => by
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    set s : ℝ := deriv Real.smoothTransition (c * (∑ i, u i ^ 2) - 1) with hs
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show cutoffCoefficient ε k i x = s * (c * (2 * u i)) from rfl]
    ring
  exact key _

variable [T2Space N] [CompactSpace N]

/-- The difference of a smooth function at two points is bounded by the distance. -/
theorem exists_abs_sub_le (hinj : Injective ε)
    (himm : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) {f : N → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ L, 0 ≤ L ∧ ∀ a b, |f a - f b| ≤ L * ‖ε a - ε b‖ := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, le_rfl, fun a => (hN.false a).elim⟩
  obtain ⟨U, ρ, hU, hρ, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction_of_embedding hε hinj himm
  obtain ⟨R, hR⟩ := (isCompact_range hε.continuous).isBounded.subset_ball 0
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D))
    (hU.inter Metric.isOpen_ball).isClosed_compl (isCompact_range hε.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 (subset_inter (range_subset_iff.2 hmem) hR))
  let F : EuclideanSpace ℝ (Fin D) → ℝ := fun x => χ x * f (ρ x)
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact χ.contMDiff.contDiff.contDiffAt.mul
        (hf.contMDiffAt.comp x ((hρ x hx).contMDiffAt (hU.mem_nhds hx))).contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hχ0.filter_mono (nhds_le_nhdsSet
          (show x ∈ (U ∩ Metric.ball 0 R)ᶜ from fun h => hx h.1))).mono fun z hz =>
          mul_eq_zero_of_left hz _)
  have hsupp : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun x hx => mul_eq_zero_of_left ((hχ0.filter_mono (nhds_le_nhdsSet
      (show x ∈ (U ∩ Metric.ball 0 R)ᶜ from fun h =>
        hx (Metric.ball_subset_closedBall h.2)))).self_of_nhds) _
  obtain ⟨K, hK⟩ := (hF.of_le (by simp) : ContDiff ℝ 1 F).lipschitzWith_of_hasCompactSupport hsupp
    one_ne_zero
  refine ⟨K, K.2, fun a b => ?_⟩
  have hval : ∀ a, F (ε a) = f a := fun a => by
    simp only [F, hinv]
    rw [(hχ1.filter_mono (nhds_le_nhdsSet (mem_range_self a))).self_of_nhds, one_mul]
  have := hK.dist_le_mul (ε a) (ε b)
  rwa [Real.dist_eq, dist_eq_norm, hval, hval] at this

/-- **The coefficients times a difference stay bounded and tend to zero.** -/
theorem exists_abs_cutoffCoefficient_mul_sub_le (hinj : Injective ε)
    (himm : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) {f : N → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ C, ∀ (k : ℕ) (i : Fin D) (x : N × N),
      |cutoffCoefficient ε k i x * (f x.2 - f x.1)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨L, hL0, hL⟩ := exists_abs_sub_le hε hinj himm hf
  refine ⟨C * (4 * L), fun k i x => ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_cases hs : (k + 1 : ℝ) ^ 2 * squaredGap ε x ≤ 2
  · have hgi : |coordinateGap ε i x| ≤ ‖ε x.1 - ε x.2‖ := by
      have := PiLp.norm_apply_le (ε x.1 - ε x.2) i
      simpa [coordinateGap, Real.norm_eq_abs] using this
    have hfb : |f x.2 - f x.1| ≤ L * ‖ε x.1 - ε x.2‖ := by
      rw [norm_sub_rev]
      exact hL _ _
    rw [cutoffCoefficient, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ((k : ℝ) + 1)), abs_two, mul_assoc]
    refine mul_le_mul (hC _) ?_ (by positivity) hC0
    calc (k + 1 : ℝ) ^ 2 * (2 * |coordinateGap ε i x|) * |f x.2 - f x.1|
        ≤ (k + 1 : ℝ) ^ 2 * (2 * ‖ε x.1 - ε x.2‖) * (L * ‖ε x.1 - ε x.2‖) := by gcongr
      _ = 2 * L * ((k + 1 : ℝ) ^ 2 * squaredGap ε x) := by rw [squaredGap_eq_norm]; ring
      _ ≤ 2 * L * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 4 * L := by ring
  · have h0 : deriv Real.smoothTransition ((k + 1 : ℝ) ^ 2 * squaredGap ε x - 1) = 0 := by
      rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (eventually_of_mem
        (Ioi_mem_nhds (show (1 : ℝ) < _ by linarith [not_le.1 hs]))
        fun u hu => Real.smoothTransition.one_of_one_le (le_of_lt hu))]
      exact deriv_const _ _
    rw [cutoffCoefficient, h0, zero_mul, zero_mul, abs_zero]
    positivity

end QuantisationTheory.BVBFV.RegularPrimitive

end
