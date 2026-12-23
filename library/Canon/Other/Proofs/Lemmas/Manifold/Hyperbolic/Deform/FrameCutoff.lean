import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Partition
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Invariant cut-off functions with bounded frame gradient

The indicator of the orbit of a large ball, averaged over balls of radius one, is an invariant
smooth function. Its frame gradient is bounded by a constant that depends on neither the group nor
the ball, since the average commutes with translations and dilations. It is the sum of the
translates of a test function.

## Main results

* `Canon.EquivariantForm.exists_cutoff`
-/

noncomputable section

open Set Topology MeasureTheory Metric Filter
open scoped ContDiff MatrixGroups

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The weight with which a point `w` enters the average at `v`, for Lebesgue measure in `w`. -/
def averageWeight (v w : Space) : ℝ :=
  if 0 < w 2 then
    Real.smoothTransition (Real.cosh 1 - (1 + ‖v - w‖ ^ 2 / (2 * v 2 * w 2))) / w 2 ^ 3
  else 0

/-- The indicator of a set averaged over balls of radius one, before normalisation. -/
def ballAverage (A : Set UpperHalfSpace3) (v : Space) : ℝ :=
  ∫ w in UpperHalfSpace3.toEuclidean '' A, averageWeight v w

/-- The weight in hyperbolic terms. -/
theorem averageWeight_toEuclidean (p q : UpperHalfSpace3) :
    averageWeight p.toEuclidean q.toEuclidean =
      Real.smoothTransition (Real.cosh 1 - Real.cosh (dist p q)) / q.height ^ 3 := by
  rw [averageWeight, if_pos (show 0 < q.toEuclidean 2 from q.height_pos), cosh_dist,
    dist_eq_norm p.toEuclidean q.toEuclidean]
  rfl

/-- The weights are non-negative. -/
theorem averageWeight_nonneg (v w : Space) : 0 ≤ averageWeight v w := by
  unfold averageWeight
  split_ifs with h
  exacts [div_nonneg (Real.smoothTransition.nonneg _) (pow_nonneg h.le 3), le_rfl]

/-- A weight that does not vanish joins points at distance less than one. -/
theorem averageWeight_ne_zero {p : UpperHalfSpace3} {w : Space}
    (h : averageWeight p.toEuclidean w ≠ 0) :
    ∃ q : UpperHalfSpace3, q.toEuclidean = w ∧ dist p q < 1 := by
  have hw : w ∈ upperHalf := by_contra fun hw ↦ h (if_neg hw)
  obtain ⟨q, rfl⟩ := exists_toEuclidean_eq hw
  refine ⟨q, rfl, lt_of_not_ge fun hle ↦ h ?_⟩
  rw [averageWeight_toEuclidean, Real.smoothTransition.zero_of_nonpos, zero_div]
  exact sub_nonpos.2 (Real.cosh_le_cosh.2 (by rwa [abs_one, abs_of_nonneg dist_nonneg]))

/-- A weight that does not vanish joins points of comparable height. -/
theorem lt_four_mul_of_averageWeight_ne_zero {v w : Space} (hv : v ∈ upperHalf)
    (h : averageWeight v w ≠ 0) : v 2 < 4 * w 2 := by
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
  obtain ⟨q, rfl, hpq⟩ := averageWeight_ne_zero h
  have hc : Real.cosh (dist p q) < Real.cosh 1 :=
    Real.cosh_lt_cosh.2 (by rwa [abs_one, abs_of_nonneg dist_nonneg])
  have h1 : Real.cosh 1 < 2 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_one_lt_d9, Real.exp_neg_one_lt_d9]
  have h2 : Real.cosh (dist p q) - 1 < 1 := by linarith
  rw [cosh_dist, add_sub_cancel_left, div_lt_one (mul_pos (mul_pos two_pos p.height_pos)
    q.height_pos)] at h2
  have h3 := PiLp.norm_apply_le (p.toEuclidean - q.toEuclidean) 2
  rw [← dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] at h3
  show p.height < 4 * q.height
  have h4 : (p.height - q.height) ^ 2 ≤ dist p.toEuclidean q.toEuclidean ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  nlinarith [p.height_pos, q.height_pos, sq_nonneg q.height]

/-- The weight is smooth where the first point is in the upper half-space. -/
theorem contDiffOn_averageWeight :
    ContDiffOn ℝ ∞ (fun p : Space × Space ↦ averageWeight p.1 p.2) (upperHalf ×ˢ univ) := by
  rintro ⟨v, w⟩ ⟨hv : 0 < v 2, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  rcases le_or_gt (w 2) 0 with hw | hw
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : Space × Space | 0 < p.1 2 ∧ 4 * p.2 2 < p.1 2} :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Space × Space ↦ p.1 2)).inter
        (isOpen_lt (by fun_prop : Continuous fun p : Space × Space ↦ 4 * p.2 2)
          (by fun_prop : Continuous fun p : Space × Space ↦ p.1 2))
    filter_upwards [hopen.mem_nhds ⟨hv, by linarith⟩] with p hp
    by_contra hne
    linarith [lt_four_mul_of_averageWeight_ne_zero hp.1 hne, hp.2]
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun p : Space × Space ↦ Real.smoothTransition
      (Real.cosh 1 - (1 + ‖p.1 - p.2‖ ^ 2 / (2 * p.1 2 * p.2 2))) / p.2 2 ^ 3) ?_ ?_
    · refine (Real.smoothTransition.contDiff.contDiffAt.comp (v, w)
        (contDiffAt_const.sub (contDiffAt_const.add
          (((contDiffAt_fst.sub contDiffAt_snd).norm_sq ℝ).div (by fun_prop) ?_)))).div
        (by fun_prop) (pow_ne_zero 3 hw.ne')
      positivity
    · filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun p : Space × Space ↦ p.2 2)).mem_nhds hw] with p hp
      exact if_pos hp

/-- The weight is continuous in the second point. -/
theorem continuous_averageWeight {v : Space} (hv : v ∈ upperHalf) :
    Continuous (averageWeight v) :=
  contDiffOn_averageWeight.continuousOn.comp_continuous (Continuous.prodMk_right v)
    fun w ↦ ⟨hv, mem_univ w⟩

/-- The weights at the points of a compact set live on a compact set. -/
theorem exists_isCompact_averageWeight_support {Q : Set Space} (hQ : IsCompact Q)
    (hQU : Q ⊆ upperHalf) :
    ∃ L : Set Space, IsCompact L ∧ ∀ v ∈ Q, ∀ w ∉ L, averageWeight v w = 0 := by
  have hQ' : IsCompact (UpperHalfSpace3.toEuclidean ⁻¹' Q) :=
    isInducing_toEuclidean.isCompact_iff.2 (by
      rwa [image_preimage_eq_inter_range, inter_eq_left.2 (range_toEuclidean ▸ hQU)])
  refine ⟨UpperHalfSpace3.toEuclidean '' cthickening 1 (UpperHalfSpace3.toEuclidean ⁻¹' Q),
    hQ'.cthickening.image continuous_toEuclidean, fun v hv w hw ↦ by_contra fun h ↦ hw ?_⟩
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq (hQU hv)
  obtain ⟨q, rfl, hpq⟩ := averageWeight_ne_zero h
  exact ⟨q, mem_cthickening_of_dist_le q p 1 _ hv (by rw [dist_comm]; exact hpq.le), rfl⟩

/-- The weight is integrable in the second point. -/
theorem integrable_averageWeight {v : Space} (hv : v ∈ upperHalf) :
    Integrable (averageWeight v) := by
  obtain ⟨L, hL, h0⟩ := exists_isCompact_averageWeight_support (isCompact_singleton (x := v))
    (singleton_subset_iff.2 hv)
  exact (continuous_averageWeight hv).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hL (h0 v rfl))

/-- The average at a point of hyperbolic space, in hyperbolic terms. -/
theorem ballAverage_toEuclidean {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    (p : UpperHalfSpace3) :
    ballAverage A p.toEuclidean = ∫ q in A,
      Real.smoothTransition (Real.cosh 1 - Real.cosh (dist p q)) ∂hyperbolicMeasure := by
  have hS := measurableEmbedding_toEuclidean.measurableSet_image.2 hA
  set k : Space → ℝ := fun w ↦ w 2 ^ 3 * averageWeight p.toEuclidean w with hk
  have h1 : ∀ q : UpperHalfSpace3,
      A.indicator (fun q ↦ Real.smoothTransition (Real.cosh 1 - Real.cosh (dist p q))) q =
        (UpperHalfSpace3.toEuclidean '' A).indicator k q.toEuclidean := fun q ↦ by
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq, indicator_of_mem (mem_image_of_mem _ hq)]
      simp only [hk, averageWeight_toEuclidean]
      rw [show q.toEuclidean 2 = q.height from rfl,
        mul_div_cancel₀ _ (pow_ne_zero 3 q.height_pos.ne')]
    · rw [indicator_of_notMem hq, indicator_of_notMem fun h ↦ hq
        (toEuclidean_injective.mem_set_image.1 h)]
  rw [← integral_indicator hA, integral_congr_ae (ae_of_all _ h1),
    measurePreserving_toEuclidean.integral_comp measurableEmbedding_toEuclidean
      ((UpperHalfSpace3.toEuclidean '' A).indicator k),
    integral_halfMeasure fun v hv ↦ indicator_of_notMem (fun h ↦ hv (by
      obtain ⟨q, -, rfl⟩ := h
      exact q.height_pos)) _,
    ballAverage, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ UpperHalfSpace3.toEuclidean '' A
  · obtain ⟨q, hq, rfl⟩ := hw
    have : q.toEuclidean 2 ≠ 0 := q.height_pos.ne'
    simp only [indicator_of_mem (mem_image_of_mem UpperHalfSpace3.toEuclidean hq), hk, smul_eq_mul]
    field_simp
  · simp [indicator_of_notMem hw]

/-- The average commutes with isometries. -/
theorem ballAverage_apply {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3) :
    ballAverage A (γ p).toEuclidean = ballAverage (γ ⁻¹' A) p.toEuclidean := by
  rw [ballAverage_toEuclidean hA, ballAverage_toEuclidean (γ.continuous.measurable hA),
    ← (measurePreserving_isometryEquiv γ).setIntegral_preimage_emb
      γ.toHomeomorph.measurableEmbedding]
  simp only [IsometryEquiv.dist_eq]

/-- The average is non-negative. -/
theorem ballAverage_nonneg (A : Set UpperHalfSpace3) (v : Space) : 0 ≤ ballAverage A v :=
  integral_nonneg fun _ ↦ averageWeight_nonneg _ _

/-- The base point is the unit vector upwards. -/
private theorem toEuclidean_default :
    (default : UpperHalfSpace3).toEuclidean = EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [UpperHalfSpace3.toEuclidean, default]

/-- The similarity that takes the base point to `(z, t)`. -/
theorem exists_similarity {v : Space} (hv : v ∈ upperHalf) :
    ∃ T : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, ∀ p : UpperHalfSpace3,
      (T p).toEuclidean = v 2 • p.toEuclidean + (v - v 2 • EuclideanSpace.single 2 1) := by
  have hs : (Real.sqrt (v 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'
  refine ⟨toIsometryEquiv (translationMatrix ⟨v 0, v 1⟩ * dilationMatrix (Units.mk0 _ hs)),
    fun p ↦ ?_⟩
  have hsq : (Real.sqrt (v 2) : ℂ) ^ 2 = (v 2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hv)]
  have hn : Complex.normSq (Real.sqrt (v 2) : ℂ) = v 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hv)]
  ext i
  fin_cases i <;>
    simp [toIsometryEquiv_apply, UpperHalfSpace3.toEuclidean, dilationMatrix_smul_base,
      dilationMatrix_smul_height, hsq, hn]

/-- The mass of the average. -/
def averageMass : ℝ := ballAverage univ (default : UpperHalfSpace3).toEuclidean

/-- The average of the whole space is the same at every point. -/
theorem ballAverage_univ (p : UpperHalfSpace3) :
    ballAverage univ p.toEuclidean = averageMass := by
  obtain ⟨T, hT⟩ := exists_similarity (toEuclidean_mem_upperHalf p)
  have : T default = p := toEuclidean_injective (by
    rw [hT, toEuclidean_default, add_sub_cancel])
  rw [← this, ballAverage_apply MeasurableSet.univ, preimage_univ, averageMass]

/-- The mass of the average is positive. -/
theorem averageMass_pos : 0 < averageMass := by
  have ho := toEuclidean_mem_upperHalf default
  obtain ⟨L, hL, h0⟩ := exists_isCompact_averageWeight_support
    (isCompact_singleton (x := (default : UpperHalfSpace3).toEuclidean))
    (singleton_subset_iff.2 ho)
  have hU : averageMass = ∫ w, averageWeight (default : UpperHalfSpace3).toEuclidean w := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ if_neg fun h ↦ hw ?_
    rw [image_univ, range_toEuclidean]
    exact h
  rw [hU]
  refine (continuous_averageWeight ho).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (default : UpperHalfSpace3).toEuclidean) (HasCompactSupport.intro hL (h0 _ rfl))
    (averageWeight_nonneg _) (ne_of_gt ?_)
  rw [averageWeight_toEuclidean, dist_self, Real.cosh_zero]
  exact div_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 (Real.one_lt_cosh.2 one_ne_zero)))
    (pow_pos (UpperHalfSpace3.height_pos _) 3)

/-- The average is at most that of the whole space. -/
theorem ballAverage_le (A : Set UpperHalfSpace3) (p : UpperHalfSpace3) :
    ballAverage A p.toEuclidean ≤ averageMass := by
  rw [← ballAverage_univ p]
  exact setIntegral_mono_set (integrable_averageWeight (toEuclidean_mem_upperHalf p)).integrableOn
    (ae_of_all _ fun _ ↦ averageWeight_nonneg _ _) (ae_of_all _ (image_mono (subset_univ A)))

/-- Where the ball of radius one lies in the set the average is the whole mass. -/
theorem ballAverage_eq_of_subset {A : Set UpperHalfSpace3} (hA : MeasurableSet A)
    {p : UpperHalfSpace3} (h : ball p 1 ⊆ A) : ballAverage A p.toEuclidean = averageMass := by
  rw [← ballAverage_univ p, ballAverage_toEuclidean hA, ballAverage_toEuclidean MeasurableSet.univ,
    Measure.restrict_univ]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (Real.cosh_le_cosh.2 ?_))
  rw [abs_one, abs_of_nonneg dist_nonneg, dist_comm]
  exact le_of_not_gt fun hlt ↦ hq (h (mem_ball.2 hlt))

/-- The average vanishes away from the set. -/
theorem exists_dist_lt_of_ballAverage_ne_zero {A : Set UpperHalfSpace3} {p : UpperHalfSpace3}
    (h : ballAverage A p.toEuclidean ≠ 0) : ∃ q ∈ A, dist p q < 1 := by
  by_contra hn
  refine h (setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_)
  obtain ⟨q, hq, rfl⟩ := hw
  by_contra hne
  obtain ⟨q', hq', hpq⟩ := averageWeight_ne_zero hne
  exact hn ⟨q, hq, toEuclidean_injective hq' ▸ hpq⟩

/-- The average is smooth on the upper half-space. -/
theorem contDiffOn_ballAverage {A : Set UpperHalfSpace3} (hA : MeasurableSet A) :
    ContDiffOn ℝ ∞ (ballAverage A) upperHalf := by
  intro v hv
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_upperHalf.mem_nhds hv)
  obtain ⟨L, hL, h0⟩ := exists_isCompact_averageWeight_support (isCompact_closedBall v r) hrU
  have hS := measurableEmbedding_toEuclidean.measurableSet_image.2 hA
  have hf : LocallyIntegrable
      ((UpperHalfSpace3.toEuclidean '' A).indicator fun _ ↦ (1 : ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hS
  have h := contDiffOn_convolution_right_with_param (μ := volume) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.mul ℝ ℝ) (g := fun x z ↦ averageWeight x (-z)) (s := ball v r) isOpen_ball
    (hL.image (continuous_neg (G := Space)))
    (fun x z hx hz ↦ h0 x (ball_subset_closedBall hx) _ fun h ↦ hz ⟨-z, h, neg_neg z⟩) hf
    (contDiffOn_averageWeight.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
      fun p hp ↦ ⟨hrU (ball_subset_closedBall hp.1), mem_univ _⟩)
  have h2 := (h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Space)))).contDiffOn
    fun x hx ↦ ⟨hx, mem_univ _⟩).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards with x
  simp only [ballAverage, Function.comp_apply, id, convolution_def, zero_sub, neg_neg,
    ContinuousLinearMap.mul_apply']
  rw [← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ UpperHalfSpace3.toEuclidean '' A <;> simp [hw]

/-- The gradient of the average is bounded at the base point, independently of the set. -/
theorem exists_bound_fderiv_ballAverage :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Set UpperHalfSpace3,
      ‖fderiv ℝ (ballAverage A) (default : UpperHalfSpace3).toEuclidean‖ ≤ C := by
  set e := (default : UpperHalfSpace3).toEuclidean
  obtain ⟨r, hr, hrU⟩ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_upperHalf.mem_nhds (toEuclidean_mem_upperHalf default))
  obtain ⟨L, hL, h0⟩ := exists_isCompact_averageWeight_support (isCompact_closedBall e r) hrU
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (0 : Space)
  obtain ⟨M, hM⟩ := (contDiffOn_averageWeight.mono
    (prod_mono hrU (subset_univ (closedBall (0 : Space) R)))).exists_lipschitzOnWith
      (by simp) ((convex_closedBall e r).prod (convex_closedBall 0 R))
      ((isCompact_closedBall e r).prod (isCompact_closedBall 0 R))
  refine ⟨M * (volume L).toReal, by positivity, fun A ↦
    norm_fderiv_le_of_lip' ℝ (by positivity) ?_⟩
  filter_upwards [closedBall_mem_nhds e hr] with x hx
  have he : e ∈ closedBall e r := mem_closedBall_self hr.le
  rw [ballAverage, ballAverage, ← integral_sub (integrable_averageWeight (hrU hx)).integrableOn
    (integrable_averageWeight (hrU he)).integrableOn]
  have hb : ∀ w, ‖averageWeight x w - averageWeight e w‖ ≤
      L.indicator (fun _ ↦ (M : ℝ) * ‖x - e‖) w := fun w ↦ by
    by_cases hw : w ∈ L
    · rw [indicator_of_mem hw]
      have := hM.norm_sub_le (x := (x, w)) (y := (e, w)) ⟨hx, hR hw⟩ ⟨he, hR hw⟩
      dsimp only at this
      rwa [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at this
    · simp [indicator_of_notMem hw, h0 x hx w hw, h0 e he w hw]
  have hi : Integrable (L.indicator fun _ : Space ↦ (M : ℝ) * ‖x - e‖) :=
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet
  refine (norm_integral_le_of_norm_le hi.integrableOn (ae_of_all _ hb)).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun w ↦
    indicator_nonneg (fun _ _ ↦ by positivity) w)).trans_eq ?_
  rw [integral_indicator hL.measurableSet, setIntegral_const, smul_eq_mul, measureReal_def]
  ring

/-- The frame gradient of the average is bounded independently of the point and the set. -/
theorem exists_bound_frameDeriv_ballAverage :
    ∃ C : ℝ, ∀ A : Set UpperHalfSpace3, MeasurableSet A → ∀ v ∈ upperHalf, ∀ j,
      |frameDeriv j (ballAverage A) v| ≤ C := by
  obtain ⟨C, -, hC⟩ := exists_bound_fderiv_ballAverage
  refine ⟨C, fun A hA v hv j ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_similarity hv
  set e := (default : UpperHalfSpace3).toEuclidean with he
  set S : Space → Space := fun x ↦ v 2 • x + (v - v 2 • EuclideanSpace.single 2 1) with hSdef
  have hSe : S e = v := by
    rw [hSdef, he, toEuclidean_default]
    exact add_sub_cancel _ _
  have heq : (fun x ↦ ballAverage A (S x)) =ᶠ[𝓝 e] ballAverage (T ⁻¹' A) := by
    filter_upwards [isOpen_upperHalf.mem_nhds (toEuclidean_mem_upperHalf default)] with x hx
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hx
    rw [← ballAverage_apply hA T p, hT]
  have hd : HasFDerivAt (ballAverage A) (fderiv ℝ (ballAverage A) v) (S e) := by
    rw [hSe]
    exact (((contDiffOn_ballAverage hA).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv)).hasFDerivAt
  have hcomp := hd.comp e (((hasFDerivAt_id e).const_smul (v 2)).add_const _)
  have h := hC (T ⁻¹' A)
  rw [← heq.fderiv_eq, show fderiv ℝ (fun x ↦ ballAverage A (S x)) e = _ from hcomp.fderiv] at h
  have hbound := ContinuousLinearMap.le_of_opNorm_le _ h (EuclideanSpace.single j 1)
  simpa [frameDeriv, PiLp.norm_single] using hbound

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

variable (Γ) in
/-- The union of the translates of a closed ball about the base point. -/
def orbitBall (n : ℝ) : Set UpperHalfSpace3 :=
  ⋃ γ : Γ, (γ.1 : UpperHalfSpace3 → UpperHalfSpace3) '' closedBall default n

/-- The union of the translates is invariant. -/
theorem preimage_orbitBall (γ : Γ) (n : ℝ) : γ.1 ⁻¹' orbitBall Γ n = orbitBall Γ n := by
  ext p
  simp only [orbitBall, mem_preimage, mem_iUnion, mem_image]
  constructor
  · rintro ⟨δ, q, hq, h⟩
    refine ⟨γ⁻¹ * δ, q, hq, γ.1.injective ?_⟩
    rw [← h, Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply,
      IsometryEquiv.apply_inv_self]
  · rintro ⟨δ, q, hq, rfl⟩
    exact ⟨γ * δ, q, hq, rfl⟩

variable [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]

/-- The union of the translates is measurable. -/
theorem measurableSet_orbitBall (n : ℝ) : MeasurableSet (orbitBall Γ n) := by
  have := countable_of_properlyDiscontinuous Γ
  exact MeasurableSet.iUnion fun γ ↦
    γ.1.toHomeomorph.measurableEmbedding.measurableSet_image.2 measurableSet_closedBall

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
/-- The periodised bump of radius `n + 3`. -/
private theorem periodise_distBump_apply (n : ℕ) {v : Space} (hv : v ∈ upperHalf) :
    periodise (fun (_ : Γ) (_ : Space) ↦ ContinuousLinearMap.id ℝ ℝ) (distBump default (n + 3)) v =
      ∑ᶠ γ : Γ, distBump default (n + 3) (chartMap γ.1 v) :=
  if_pos hv

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
private theorem distBump_eq_zero (n : ℕ) {v : Space}
    (hv : v ∉ UpperHalfSpace3.toEuclidean '' closedBall (default : UpperHalfSpace3) (n + 3)) :
    distBump default (n + 3 : ℝ) v = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hv (tsupport_distBump_subset _ (by positivity) h)

/-- Near the points where the average of an orbit of balls does not vanish the periodised bump is
positive. -/
private theorem periodise_distBump_pos {n : ℕ} {p q : UpperHalfSpace3}
    (hq : ballAverage (orbitBall Γ n) q.toEuclidean ≠ 0) (hpq : dist p q < 1) :
    0 < periodise (fun (_ : Γ) (_ : Space) ↦ ContinuousLinearMap.id ℝ ℝ) (distBump default (n + 3))
      p.toEuclidean := by
  obtain ⟨q', hq', hqq'⟩ := exists_dist_lt_of_ballAverage_ne_zero hq
  obtain ⟨δ, x, hx, rfl⟩ := mem_iUnion.1 hq'
  rw [periodise_distBump_apply n (toEuclidean_mem_upperHalf p)]
  refine finsum_pos (fun γ ↦ distBump_nonneg _ _ _) ⟨δ⁻¹, ?_⟩ ?_
  · rw [chartMap_toEuclidean]
    refine distBump_pos (by positivity) ?_
    have e : (δ⁻¹ : Γ).1 (δ.1 x) = x := by
      rw [Subgroup.coe_inv, IsometryEquiv.inv_apply_self]
    calc dist ((δ⁻¹ : Γ).1 p) default
        ≤ dist ((δ⁻¹ : Γ).1 p) ((δ⁻¹ : Γ).1 (δ.1 x)) + dist x default := by
          rw [e]; exact dist_triangle _ _ _
      _ ≤ (dist p q + dist q (δ.1 x)) + n := by
          rw [IsometryEquiv.dist_eq]; exact add_le_add (dist_triangle _ _ _) hx
      _ < n + 3 := by linarith
  · refine (finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := p.toEuclidean))
      (singleton_subset_iff.2 (toEuclidean_mem_upperHalf p))
      ((isCompact_closedBall default (n + 3 : ℝ)).image continuous_toEuclidean)
      (image_subset_iff.2 fun x _ ↦ x.height_pos)).subset
        fun γ hγ ↦ ⟨_, rfl, by_contra fun h ↦ hγ (distBump_eq_zero n h)⟩

/-- The average of an orbit of balls over the periodised bump is smooth. -/
private theorem contDiffOn_ballAverage_div_periodise (n : ℕ) :
    ContDiffOn ℝ ∞ (fun v ↦ averageMass⁻¹ * ballAverage (orbitBall Γ n) v /
      periodise (fun (_ : Γ) (_ : Space) ↦ ContinuousLinearMap.id ℝ ℝ) (distBump default (n + 3)) v)
      upperHalf := by
  intro v hv
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : periodise (fun (_ : Γ) (_ : Space) ↦ ContinuousLinearMap.id ℝ ℝ)
      (distBump default (n + 3 : ℝ)) v = 0
  · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpenEmbedding_toEuclidean.isOpenMap _ (isOpen_ball (x := p) (ε := 1))
      ).mem_nhds (mem_image_of_mem _ (mem_ball_self one_pos))] with w hw
    obtain ⟨q, hq, rfl⟩ := hw
    rw [show ballAverage (orbitBall Γ n) q.toEuclidean = 0 from by_contra fun h ↦
      (periodise_distBump_pos h (by rwa [dist_comm])).ne' hz, mul_zero, zero_div]
  · exact ((contDiffOn_const.mul (contDiffOn_ballAverage (measurableSet_orbitBall _))).contDiffAt
      (isOpen_upperHalf.mem_nhds hv)).div
      ((isTransport_id.contDiffOn_periodise
        ((isCompact_closedBall default (n + 3 : ℝ)).image continuous_toEuclidean)
        (image_subset_iff.2 fun x _ ↦ x.height_pos) (fun w ↦ distBump_eq_zero n)
        (contDiff_distBump _ (by positivity)).contDiffOn).contDiffAt
          (isOpen_upperHalf.mem_nhds hv)) hz

variable (Γ) in
/-- Invariant smooth cut-off functions with frame gradient bounded uniformly, each the sum of the
translates of a test function and all equal to one eventually near each point. -/
theorem exists_cutoff :
    ∃ (C : ℝ) (χ θ : ℕ → Space → ℝ),
      (∀ n, IsTest (θ n) ∧ (∀ v, 0 ≤ θ n v) ∧ ContDiffOn ℝ ∞ (χ n) upperHalf ∧
        (∀ γ : Γ, ∀ v ∈ upperHalf, χ n (chartMap γ.1 v) = χ n v) ∧
        (∀ v ∈ upperHalf, ∑ᶠ γ : Γ, θ n (chartMap γ.1 v) = χ n v) ∧
        ∀ v ∈ upperHalf, |χ n v| ≤ 1 ∧ ∀ j, |frameDeriv j (χ n) v| ≤ C) ∧
      ∀ v ∈ upperHalf, ∀ᶠ n in atTop, ∀ᶠ w in 𝓝 v, χ n w = 1 := by
  obtain ⟨C, hC⟩ := exists_bound_frameDeriv_ballAverage
  have hm := averageMass_pos
  set χ : ℕ → Space → ℝ := fun n v ↦ averageMass⁻¹ * ballAverage (orbitBall Γ n) v with hχ
  set b : ℕ → Space → ℝ := fun n ↦ distBump default (n + 3) with hb
  set B : ℕ → Space → ℝ := fun n ↦
    periodise (fun (_ : Γ) (_ : Space) ↦ ContinuousLinearMap.id ℝ ℝ) (b n) with hB
  set θ : ℕ → Space → ℝ := fun n v ↦ χ n v / B n v * b n v with hθ
  have hn0 : ∀ n : ℕ, (0 : ℝ) ≤ n + 3 := fun n ↦ by positivity
  set D : ℕ → Set Space := fun n ↦
    UpperHalfSpace3.toEuclidean '' closedBall (default : UpperHalfSpace3) (n + 3) with hD
  have hK : ∀ n, IsCompact (D n) :=
    fun n ↦ (isCompact_closedBall _ _).image continuous_toEuclidean
  have hKU : ∀ n, D n ⊆ upperHalf := fun n ↦ image_subset_iff.2 fun p _ ↦ p.height_pos
  have hb0 : ∀ n, ∀ v ∉ D n, b n v = 0 := fun n v ↦ distBump_eq_zero n
  have hBsum : ∀ n, ∀ v ∈ upperHalf, B n v = ∑ᶠ γ : Γ, b n (chartMap γ.1 v) :=
    fun n _ ↦ periodise_distBump_apply n
  have hBinv : ∀ n (γ : Γ), ∀ v ∈ upperHalf, B n (chartMap γ.1 v) = B n v := fun n ↦
    isTransport_id.isInvariantField_periodise (hK n) (hKU n) (hb0 n)
  have hχinv : ∀ n (γ : Γ), ∀ v ∈ upperHalf, χ n (chartMap γ.1 v) = χ n v := by
    intro n γ v hv
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    simp only [hχ, chartMap_toEuclidean, ballAverage_apply (measurableSet_orbitBall _),
      preimage_orbitBall]
  have hχd : ∀ n, ContDiffOn ℝ ∞ (χ n) upperHalf := fun n ↦
    contDiffOn_const.mul (contDiffOn_ballAverage (measurableSet_orbitBall _))
  have hratio : ∀ n, ContDiffOn ℝ ∞ (fun v ↦ χ n v / B n v) upperHalf :=
    contDiffOn_ballAverage_div_periodise
  refine ⟨averageMass⁻¹ * C, χ, θ, fun n ↦ ⟨?_, ?_, hχd n, hχinv n, ?_, ?_⟩, ?_⟩
  · have hts : tsupport (θ n) ⊆ D n :=
      closure_minimal (fun v hv ↦ by_contra fun h ↦ hv (by simp [hθ, hb0 n v h])) (hK n).isClosed
    exact ⟨contDiff_of_tsupport_subset_upperHalf
      ((hratio n).mul (contDiff_distBump _ (hn0 n)).contDiffOn) (hts.trans (hKU n)),
      (hK n).of_isClosed_subset (isClosed_tsupport _) hts, hts.trans (hKU n)⟩
  · intro v
    refine mul_nonneg (div_nonneg (mul_nonneg (inv_pos.2 hm).le (ballAverage_nonneg _ _)) ?_)
      (distBump_nonneg _ _ _)
    by_cases hv : v ∈ upperHalf
    · rw [hBsum n v hv]
      exact finsum_nonneg fun γ ↦ distBump_nonneg _ _ _
    · simp [hB, periodise, hv]
  · intro v hv
    calc ∑ᶠ γ : Γ, θ n (chartMap γ.1 v) = ∑ᶠ γ : Γ, χ n v / B n v * b n (chartMap γ.1 v) :=
          finsum_congr fun γ ↦ by simp only [hθ, hχinv n γ v hv, hBinv n γ v hv]
      _ = χ n v / B n v * B n v := by rw [hBsum n v hv, mul_finsum]
      _ = χ n v := by
          obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
          refine div_mul_cancel_of_imp fun hz ↦ by_contra fun h ↦ ?_
          exact (periodise_distBump_pos (right_ne_zero_of_mul h) (by simp)).ne' hz
  · intro v hv
    refine ⟨?_, fun j ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
      rw [abs_of_nonneg (mul_nonneg (inv_pos.2 hm).le (ballAverage_nonneg _ _))]
      exact (inv_mul_le_one₀ hm).2 (ballAverage_le _ p)
    · have hd := ((contDiffOn_ballAverage (measurableSet_orbitBall (Γ := Γ) (n : ℝ))
        ).differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hv)
      have he : frameDeriv j (χ n) v =
          averageMass⁻¹ * frameDeriv j (ballAverage (orbitBall Γ n)) v := by
        simp only [frameDeriv, hχ, fderiv_const_mul hd, smul_apply, smul_eq_mul]
        ring
      rw [he, abs_mul, abs_of_pos (inv_pos.2 hm)]
      exact mul_le_mul_of_nonneg_left (hC _ (measurableSet_orbitBall _) v hv j) (inv_pos.2 hm).le
  · intro v hv
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    filter_upwards [eventually_ge_atTop (⌈dist p (default : UpperHalfSpace3)⌉₊ + 2)] with n hn
    have hn' : dist p (default : UpperHalfSpace3) + 2 ≤ n := by
      calc dist p (default : UpperHalfSpace3) + 2
          ≤ (⌈dist p (default : UpperHalfSpace3)⌉₊ : ℝ) + 2 := by
            linarith [Nat.le_ceil (dist p (default : UpperHalfSpace3))]
        _ ≤ n := by exact_mod_cast hn
    filter_upwards [(isOpenEmbedding_toEuclidean.isOpenMap _ (isOpen_ball (x := p) (ε := 1))
      ).mem_nhds (mem_image_of_mem _ (mem_ball_self one_pos))] with w hw
    obtain ⟨q, hq, rfl⟩ := hw
    simp only [hχ]
    rw [ballAverage_eq_of_subset (measurableSet_orbitBall _), inv_mul_cancel₀ hm.ne']
    intro x hx
    refine mem_iUnion.2 ⟨1, x, mem_closedBall.2 ?_, rfl⟩
    linarith [dist_triangle x q default, dist_triangle q p default, mem_ball.1 hx, mem_ball.1 hq]

end Canon.EquivariantForm

end
