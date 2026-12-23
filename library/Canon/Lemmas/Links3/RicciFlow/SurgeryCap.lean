/-
The caps of a surgery in terms of the standard cap.
-/
import Canon.Lemmas.Links3.RicciFlow.StandardSolution
import Canon.Lemmas.Links3.Riemannian.CovariantNorm
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.Surgery.Existence.CapGeometry
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.CapMetric
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapManifold
import Canon.Published3.RicciFlow.SurgeryCap

/-!
# Caps of a surgery and the standard cap

The arguments about surgery use one standard initial metric, `Riemannian.StandardCap.capMetric`, and
one family of cut-off functions. They measure a cap in the coordinates of `ℝ³`, on a ball of these
coordinates, and not with the standard initial metric.

* `Published3.RicciFlow.exists_isAlmostStandardCap`, `exists_isSurgeryCap`: both kinds of caps agree
  up to their quality.
* `Published3.RicciFlow.surgered_eq_surgeredMetric`, `surgeredNeck_eq_surgeredMetric`: the surgered
  metrics.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open Finset
open _root_.Riemannian (ball)
open _root_.Riemannian.Coord (Space)
open _root_.Riemannian.MetricSurgery (capFactor surgered weight)
open _root_.Riemannian.StandardCap (capMetric capCoord isComplete_capMetric isMetricOn_capCoord)
open _root_.Riemannian.Surgery (IsSurgeryCap pullback)
open Published3.Riemannian (iteratedCovariantDerivative tensorNormSq)

universe u

section Norms

variable {K : Set (Space 3)}

/-- The components of a field of bilinear forms on `ℝ³`. -/
private noncomputable def components (f : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) :
    Riemannian.CovariantTensor 3 2 :=
  fun I z => f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- On a compact set the derivatives in coordinates are bounded by the covariant derivatives for the
standard cap. -/
private theorem exists_norm_iteratedFDeriv_le (hK : IsCompact K) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ f : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, ContDiffAt ℝ k f x →
      ∀ ε, 0 ≤ ε → (∀ j ≤ k, tensorNormSq capCoord
        (iteratedCovariantDerivative capCoord (components f) j) x ≤ ε ^ 2) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := Riemannian.exists_tensorJetNorm_le isMetricOn_capCoord hK
    (Set.subset_univ K) 2 k
  refine ⟨C * (k + 1), by positivity, fun x hx f hf ε hε h j hj => ?_⟩
  refine (Riemannian.norm_iteratedFDeriv_le_jetNorm hj).trans
    ((Riemannian.jetNorm_le_tensorJetNorm_components hf).trans ((hC x hx _ fun I =>
      (hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const).trans ?_))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ ε fun i hi => ?_).trans_eq (by simp)) hC0
  exact Real.sqrt_le_iff.2 ⟨hε, h i (Nat.lt_succ_iff.1 (mem_range.1 hi))⟩

/-- On a compact set the covariant derivatives for the standard cap are bounded by the derivatives
in coordinates. -/
private theorem exists_tensorNormSq_le (hK : IsCompact K) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ f : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, ContDiffAt ℝ k f x →
      ∀ ε, 0 ≤ ε → (∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ ε) →
      ∑ j ∈ range (k + 1), tensorNormSq capCoord
        (iteratedCovariantDerivative capCoord (components f) j) x ≤ (C * ε) ^ 2 := by
  choose C hC0 hC using fun j => Riemannian.exists_sqrt_tensorNormSq_le isMetricOn_capCoord hK
    (Set.subset_univ K) 2 j
  refine ⟨∑ j ∈ range (k + 1), C j * (3 ^ 2 * (j + 1)), sum_nonneg fun j _ =>
    mul_nonneg (hC0 j) (by positivity), fun x hx f hf ε hε h => ?_⟩
  have h1 (j) (hj : j ∈ range (k + 1)) : tensorNormSq capCoord
      (iteratedCovariantDerivative capCoord (components f) j) x ≤
        (C j * (3 ^ 2 * (j + 1)) * ε) ^ 2 := by
    have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hf := hf.of_le (m := j) (by exact_mod_cast hj)
    refine (Real.sqrt_le_iff.1 ((hC j x hx _ fun I =>
      (hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const).trans ?_)).2
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Riemannian.tensorJetNorm_le_jetNorm hf).trans
      (mul_le_mul_of_nonneg_left (Riemannian.jetNorm_le fun i hi => h i (hi.trans hj))
        (by positivity))) (hC0 j)
  refine (sum_le_sum h1).trans ((sum_sq_le_sq_sum_of_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hC0 j) (by positivity)) hε).trans_eq (by rw [sum_mul]))

end Norms

section Caps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {δ Q : ℝ} {ψ : Space 3 → M}

/-- The difference between a pulled-back metric and the standard cap is smooth. -/
private theorem contDiffAt_sub_capCoord {B : Set (Space 3)} (hB : IsOpen B)
    (hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ B)
    (hi : ∀ y ∈ B, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y)) {x : Space 3} (hx : x ∈ B)
    (k : ℕ) : ContDiffAt ℝ k (fun z => Q • pullback g ψ z - capCoord z) x := by
  have h := _root_.Riemannian.Surgery.isMetricOn_pullback_of_injective_mfderiv g hB hψ hi
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  exact (((h.contDiffOn.contDiffAt (hB.mem_nhds hx)).const_smul Q).sub
    (isMetricOn_capCoord.contDiffOn.contDiffAt Filter.univ_mem)).of_le hk

/-- The parametrisation of a cap of quality less than two is an immersion. -/
theorem injective_mfderiv_of_isSurgeryCap (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ2 : δ < 2)
    {x : Space 3} (hx : x ∈ Metric.ball 0 (Real.exp δ⁻¹)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ x) := by
  let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ψ x
  change Function.Injective A
  refine (injective_iff_map_eq_zero A).2 fun u hu => by_contra fun h0 => ?_
  have hz : pullback g ψ x u u = 0 := by
    let B : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := g.inner (ψ x)
    change B (A u) (A u) = 0
    simp [hu]
  have h1 := (abs_le.1 (h.abs_sub_capCoord_le hδ hx u u)).1
  have h2 := _root_.Riemannian.StandardCap.two_div_le_factor (‖x‖ ^ 2) (sq_nonneg _)
  have hu0 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  rw [hz, mul_zero, zero_sub, _root_.Riemannian.StandardCap.capCoord_apply,
    real_inner_self_eq_norm_sq, mul_assoc (δ / _), ← pow_two, neg_le_neg_iff] at h1
  have h3 : 2 / (1 + ‖x‖ ^ 2) ≤ δ / (1 + ‖x‖) ^ 2 :=
    h2.trans (le_of_mul_le_mul_right h1 hu0)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
  nlinarith [norm_nonneg x, sq_nonneg ‖x‖]

/-- The parametrisation of a cap of quality less than two is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_of_isSurgeryCap (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ2 : δ < 2) :
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ ψ (Metric.ball 0 (Real.exp δ⁻¹)) := by
  intro x
  have hi := injective_mfderiv_of_isSurgeryCap h hδ hδ2 x.2
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ⟨hi, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds x.2] with y hy
    exact h.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)
  · let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ψ x
    change Function.Surjective A.toLinearMap
    exact LinearMap.injective_iff_surjective.1 hi

end Caps

/-- The caps of a surgery are almost standard caps for the standard cap as initial metric, of any
given quality if their own quality is good enough. -/
theorem exists_isAlmostStandardCap {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {η Q : ℝ} {ψ : Space 3 → M}, 0 < η → η ≤ d → 0 < Q → IsSurgeryCap g η Q ψ →
        IsAlmostStandardCap (capMetric 3) g δ (ψ '' ball (capMetric 3) 0 (5 + 1 / δ))
          (ψ '' closure (ball (capMetric 3) 0 5)) (ψ 0) := by
  obtain ⟨K, hK, hBK⟩ : ∃ K, IsCompact K ∧ ball (capMetric 3) 0 (5 + 1 / δ) ⊆ K :=
    ⟨_, _root_.Riemannian.isCompact_setOf_riemannianEDist_le (capMetric 3) isComplete_capMetric 0
      (5 + 1 / δ), fun _ h => Set.mem_ofPred.2 (le_of_lt h)⟩
  obtain ⟨C, hC0, hC⟩ := exists_tensorNormSq_le hK ⌊1 / δ⌋₊
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  refine ⟨min (min 1 δ) (min R⁻¹ (δ / (2 * (C + 1)))), by positivity,
    fun {M} _ _ _ g η Q ψ hη hd hQ h => ?_⟩
  obtain ⟨⟨hη1, hηδ⟩, hηR, hηC⟩ := by simpa only [le_min_iff] using hd
  have hη2 : η < 2 := by linarith
  have hB : ball (capMetric 3) 0 (5 + 1 / δ) ⊆ Metric.ball (0 : Space 3) (Real.exp η⁻¹) := by
    refine (hBK.trans hR).trans (Metric.ball_subset_ball ?_)
    have := Real.add_one_le_exp η⁻¹
    linarith [(le_inv_comm₀ hR0 hη).2 hηR]
  have hl := isLocalDiffeomorphOn_of_isSurgeryCap h hη hη2
  refine ⟨isStandardInitialMetric_capMetric 3, hδ, Q, ψ, hQ, ⟨fun x => hl ⟨x, hB x.2⟩,
    h.injOn.mono hB, C * η, ⟨by positivity, ?_⟩, fun x hx => ?_⟩, rfl, rfl, rfl⟩
  · rw [le_div_iff₀ (by positivity)] at hηC
    nlinarith
  · refine hC x (hBK hx) _ (contDiffAt_sub_capCoord Metric.isOpen_ball h.contMDiffOn
      (fun y hy => injective_mfderiv_of_isSurgeryCap h hη hη2 hy) (hB hx) _) η hη.le fun j hj => ?_
    have hj' : (j : ℝ) ≤ η⁻¹ := ((Nat.cast_le.2 hj).trans (Nat.floor_le (by positivity))).trans
      (by rw [one_div]; exact inv_anti₀ hη hηδ)
    refine le_trans ?_ (h.close j hj' x (hB hx))
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))

/-- The almost standard caps for the standard cap as initial metric are caps of a surgery, of any
given quality if their own quality is good enough. -/
theorem exists_isSurgeryCap {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {η : ℝ} {U V : Set M} {p : M}, η ≤ d → IsAlmostStandardCap (capMetric 3) g η U V p →
        ∃ (Q : ℝ) (ψ : Space 3 → M), 0 < Q ∧ IsSurgeryCap g δ Q ψ ∧
          ψ '' ball (capMetric 3) 0 (5 + 1 / η) = U ∧
          ψ '' closure (ball (capMetric 3) 0 5) = V ∧ ψ 0 = p := by
  have hK := isCompact_closedBall (0 : Space 3) (Real.exp δ⁻¹)
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le hK ⌊δ⁻¹⌋₊
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, Metric.closedBall (0 : Space 3) (Real.exp δ⁻¹) ⊆
      ball (capMetric 3) 0 R := by
    obtain ⟨m, -, hd⟩ := _root_.Riemannian.exists_metricSpace (capMetric 3)
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => ball (capMetric 3) 0 (n + 1))
      (fun n => _root_.Riemannian.isOpen_ball _ _ _)
      (fun y _ => Set.mem_iUnion.2 ⟨⌈m.dist 0 y⌉₊, (hd 0 y).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ((Nat.le_ceil _).trans_lt
          (lt_add_one _)))⟩)
      (directed_of_isDirected_le fun i j h => _root_.Riemannian.ball_subset_ball _ _ (by gcongr))
    exact ⟨n + 1, by positivity, hn⟩
  set W := (1 + Real.exp δ⁻¹) ^ (2 + ⌊δ⁻¹⌋₊)
  refine ⟨min δ (min R⁻¹ (δ / (W * (C + 1)))), by positivity,
    fun {M} _ _ _ g η U V p hd h => ?_⟩
  obtain ⟨hηδ, hηR, hηC⟩ := by simpa only [le_min_iff] using hd
  obtain ⟨-, hη, Q, ψ, hQ, ⟨hψ, hi, ε, hε, hc⟩, hU, hV, hp⟩ := h
  have hB : Metric.closedBall (0 : Space 3) (Real.exp δ⁻¹) ⊆ ball (capMetric 3) 0 (5 + 1 / η) := by
    refine hR.trans (_root_.Riemannian.ball_subset_ball _ _ ?_)
    rw [one_div]
    linarith [(le_inv_comm₀ hR0 hη).2 hηR]
  have hB' := Metric.ball_subset_closedBall.trans hB
  refine ⟨Q, ψ, hQ, ⟨hψ.contMDiffOn.mono hB', hi.mono hB', fun j hj x hx => ?_⟩, hU, hV, hp⟩
  have hx' := Metric.ball_subset_closedBall hx
  have hj' : j ≤ ⌊δ⁻¹⌋₊ := Nat.le_floor hj
  have h1 := hC x hx' (fun z => Q • pullback g ψ z - capCoord z)
    (contDiffAt_sub_capCoord (_root_.Riemannian.isOpen_ball _ _ _) hψ.contMDiffOn (fun y hy =>
      ((hψ ⟨y, hy⟩).mfderivToContinuousLinearEquiv (by simp)).injective) (hB hx') _) ε hε.1
    (fun i hi => (single_le_sum (f := fun i => tensorNormSq capCoord (iteratedCovariantDerivative
      capCoord (capDifference (capMetric 3) g Q ψ) i) x) (fun i _ =>
        Riemannian.CovariantTensor.tensorNormSq_nonneg (isMetricOn_capCoord.symm x)
          (isMetricOn_capCoord.pos x (Set.mem_univ x)) _) (mem_range.2 (Nat.lt_succ_of_le
            (hi.trans (Nat.floor_mono (by rw [one_div]; exact inv_anti₀ hη hηδ)))))).trans
              (hc x (hB hx'))) j hj'
  have h2 : (1 + ‖x‖) ^ (2 + j) ≤ W := by
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_right (mem_ball_zero_iff.1 hx).le 1)
      _).trans (pow_le_pow_right₀ ?_ (by omega))
    linarith [Real.exp_pos δ⁻¹]
  rw [le_div_iff₀ (by positivity)] at hηC
  calc (1 + ‖x‖) ^ (2 + j) * _ ≤ W * (C * ε) := by gcongr
    _ ≤ η * (W * (C + 1)) := by
      have : C * ε ≤ (C + 1) * η := mul_le_mul (by linarith) hε.2.le hε.1 (by linarith)
      calc W * (C * ε) ≤ W * ((C + 1) * η) := by gcongr
        _ = _ := by ring
    _ ≤ δ := hηC

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)} {Q a b : ℝ}

/-- The surgered metric on a neck in coordinates. With the weight `η` of the neck and the factor `w`
between the cap and the cylinder the bending factor `e^{-2f}` is `1 - η + η w`, and the cut-off
function is `η w / (1 - η + η w)`. -/
theorem surgered_eq_surgeredMetric (ha : 0 ≤ a) (hab : a < b)
    (m : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) :
    surgered a b m = surgeredMetric capCoord
      (fun x => -Real.log (1 - weight a b x + weight a b x * capFactor x) / 2)
      (fun x => weight a b x * capFactor x / (1 - weight a b x + weight a b x * capFactor x))
      m := by
  funext x
  have h0 : 0 ≤ weight a b x := Real.smoothTransition.nonneg _
  have h1 : weight a b x ≤ 1 := Real.smoothTransition.le_one _
  have hx : weight a b x = 0 ∨ x ≠ 0 := by
    obtain rfl | hx := eq_or_ne x 0
    · exact .inl (_root_.Riemannian.MetricSurgery.weight_of_le hab (by simpa using ha))
    · exact .inr hx
  have h : (weight a b x * capFactor x) • _root_.Riemannian.Surgery.cylinder x =
      weight a b x • capCoord x := by
    obtain h | hx := hx
    · simp [h]
    · rw [mul_smul, _root_.Riemannian.MetricSurgery.capFactor_smul_cylinder hx]
  have hD : 0 < 1 - weight a b x + weight a b x * capFactor x := by
    obtain h | hx := hx
    · simp [h]
    · have hw : 0 < capFactor x := mul_pos (pow_pos (norm_pos_iff.2 hx) 2) (Real.exp_pos _)
      obtain h2 | h2 := h1.lt_or_eq
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h2) (mul_nonneg h0 hw.le)
      · simpa [h2] using hw
  rw [surgered, surgeredMetric, smul_sub, h, neg_div, neg_mul_neg, mul_div_cancel₀ _ two_ne_zero,
    Real.exp_log hD, smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hD.ne',
    add_sub_cancel_right, sub_smul, one_smul]
  abel

/-- The surgered metric on a neck of a manifold. -/
theorem surgeredNeck_eq_surgeredMetric (ha : 0 ≤ a) (hab : a < b) (φ : Space 3 → M) :
    _root_.Riemannian.Surgery.surgeredNeck g a b Q φ = fun x => Q⁻¹ • surgeredMetric capCoord
      (fun x => -Real.log (1 - weight a b x + weight a b x * capFactor x) / 2)
      (fun x => weight a b x * capFactor x / (1 - weight a b x + weight a b x * capFactor x))
      (fun z => Q • Riemannian.pullbackMetric g φ z) x := by
  rw [← surgered_eq_surgeredMetric ha hab]
  rfl

end Published3.RicciFlow
