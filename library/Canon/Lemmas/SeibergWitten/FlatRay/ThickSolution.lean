/-
Solutions near a flat ray as solutions with bounded mass off the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.MovingField.GradientBounds

/-!
# Solutions near a flat ray, off the ray

Off the ray the field has no zeros. So a solution near a flat ray is a solution with bounded mass
there: the energy over discs of radius one is bounded.

## Main results

* `SeibergWitten.FlatRay.exists_isThickSolution`: solutions with bounded mass.
* `SeibergWitten.FlatRay.setIntegral_sum_abs_curvature_le`: the curvature in terms of the energy.
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ η : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {Q : Set (ℂ × ℂ)}

/-- The integral over a compact set that is covered by finitely many products of balls. -/
theorem setIntegral_le_card_mul {f : ℂ × ℂ → ℝ} {C : ℝ} {T : Finset ℂ}
    (hf : IntegrableOn f Q) (h0 : ∀ p, 0 ≤ f p)
    (hT : ∀ p ∈ Q, ∃ x ∈ T, p.1 ∈ closedBall x (1 / 2))
    (h : ∀ x ∈ T, ∫ p in Q ∩ closedBall x (1 / 2) ×ˢ univ, f p ≤ C) :
    ∫ p in Q, f p ≤ T.card * C := by
  let K (x : ℂ) : Set (ℂ × ℂ) := Q ∩ closedBall x (1 / 2) ×ˢ univ
  have h1 : Q ⊆ ⋃ x ∈ T, K x := fun p hp => by
    obtain ⟨x, hx, h2⟩ := hT p hp
    exact mem_biUnion hx ⟨hp, h2, mem_univ _⟩
  have h2 (x : ℂ) : IntegrableOn f (K x) := hf.mono_set inter_subset_left
  have h3 : volume.restrict Q ≤ ∑ x ∈ T, volume.restrict (K x) :=
    (Measure.restrict_mono h1 le_rfl).trans ((Measure.restrict_biUnion_le
      T.countable_toSet).trans_eq (Measure.sum_coe_finset T fun x => volume.restrict (K x)))
  refine (integral_mono_measure h3 (.of_forall h0)
    (integrable_finsetSum_measure.2 fun x _ => h2 x)).trans ?_
  rw [integral_finsetSum_measure fun x _ => h2 x]
  exact (Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _)

private theorem IsRaySolution.continuousOn (h : IsRaySolution D L κ k A α β) (hk : ContDiff ℝ ∞ k)
    (hQ : Q ⊆ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) :
    ContinuousOn (fun p => |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) Q :=
  ((continuous_rayLength hk).continuousOn.sub
    (((h.isSolutionOn.contDiffOn_first.continuousOn.mono hQ).norm.pow 2).add
      ((h.isSolutionOn.contDiffOn_second.continuousOn.mono hQ).norm.pow 2))).abs

/-- **The energy off the ray** is bounded. -/
private theorem exists_integral_le (D R : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ} {Q : Set (ℂ × ℂ)}, 0 ≤ κ →
      IsFlatProfile (1 / 100) L k → IsRaySolution D L κ k A α β → ‖b‖ + R + 2 ≤ L → IsCompact Q →
        Q ⊆ {p ∈ ball b R ×ˢ ball 0 2 | η < ‖p.2‖} →
          ∫ p in Q, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C := by
  obtain ⟨T, hT, hTf, hR⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls
    (e := 1 / 2) (by norm_num)
  lift T to Finset ℂ using hTf
  refine ⟨T.card * (2 / η * |D|), by positivity,
    fun {L κ k α β A b Q} hκ hk h hb hQ hQV => ?_⟩
  have hQU : Q ⊆ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 := fun p hp =>
    ⟨mem_ball_zero_iff.2 (by
      have h1 := mem_ball_iff_norm.1 (hQV hp).1.1
      linarith [norm_le_norm_add_norm_sub' p.1 b]), (hQV hp).1.2⟩
  have h3 : ContinuousOn (fun p => κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) Q :=
    continuousOn_const.mul (h.continuousOn hk.contDiff hQU)
  have h4 : ContinuousOn (fun p => κ * (rayLength k p *
      |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)) Q := continuousOn_const.mul
    ((continuous_rayLength hk.contDiff).continuousOn.mul (h.continuousOn hk.contDiff hQU))
  classical
  refine (setIntegral_le_card_mul (T := T.image (b + ·)) (C := 2 / η * |D|)
    (h3.integrableOn_compact hQ) (fun p => by positivity) (fun p hp => ?_) fun x hx => ?_).trans ?_
  · obtain ⟨x, hx, h5⟩ := mem_iUnion₂.1 (hR (mem_closedBall_zero_iff.2
      (mem_ball_iff_norm.1 (hQV hp).1.1).le))
    refine ⟨b + x, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [mem_closedBall_iff_norm, ← sub_sub]
    exact (mem_ball_iff_norm.1 h5).le
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h5 : IsCompact (Q ∩ closedBall (b + y) (1 / 2) ×ˢ univ) :=
      hQ.inter_right (isClosed_closedBall.prod isClosed_univ)
    have h6 : ball (b + y) 1 ⊆ ball 0 L := ball_subset_ball' (by
      rw [dist_zero_right]
      linarith [norm_add_le b y, mem_closedBall_zero_iff.1 (hT hy)])
    have h7 := h.integral_le _ h6 _ h5 fun p hp =>
      ⟨closedBall_subset_ball (by norm_num) hp.2.1, (hQV hp.1).1.2⟩
    refine (setIntegral_mono_on ((h3.integrableOn_compact hQ).mono_set inter_subset_left)
      (((h4.integrableOn_compact hQ).mono_set inter_subset_left).const_mul (2 / η))
        h5.measurableSet fun p hp => ?_).trans ?_
    · have h8 := hk.le_rayLength (mem_ball_zero_iff.1 (hQU hp.1).1)
      have h9 : 1 ≤ 2 / η * rayLength k p := by
        rw [div_mul_eq_mul_div, one_le_div hη]
        linarith [(hQV hp.1).2]
      calc _ ≤ 2 / η * rayLength k p * (κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) :=
            le_mul_of_one_le_left (by positivity) h9
        _ = _ := by ring
    · rw [integral_const_mul]
      gcongr
      exact h7.trans (le_abs_self D)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_image_le) (by positivity)

/-- **The curvature** of a solution near a ray in terms of its energy. -/
theorem setIntegral_sum_abs_curvature_le {U : Set (ℂ × ℂ)} {V C : ℝ} (hκ : 1 ≤ κ)
    (hk : IsFlatProfile (1 / 100) L k) (h : IsSolutionOn κ (rayFst k) (raySnd k) U A α β)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (hQL : Q ⊆ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2)
    (hs : ∀ p ∈ Q, ∑ i, antiSelfDual A p i ^ 2 ≤ (8 * κ) ^ 2) (hV : volume.real Q ≤ V)
    (hC : ∫ p in Q, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C) :
    ∫ p in Q, ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ (240 * V + 16 * C) * κ := by
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have h3 {p : ℂ × ℂ} (hp : p ∈ Q) : ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
      240 * κ + 16 * (κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) := by
    have h5 : √(1 + ∑ i, antiSelfDual A p i ^ 2) ≤ 1 + 8 * κ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by linarith [hs p hp, add_sq 1 (8 * κ)]⟩
    have h6 := hk.rayLength_le (mem_ball_zero_iff.1 (hQL hp).1)
    have h7 : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 + rayLength k p ≤
        5 + |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| := by
      linarith [neg_abs_le (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)),
        mem_ball_zero_iff.1 (hQL hp).2]
    have h8 (i j : Fin 4) : |MovingField.curvature A i j p| ≤
        15 * κ + κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| :=
      (abs_curvature_le_field h (hQU hp) hκ0.le i j).trans ((add_le_add h5
        (mul_le_mul_of_nonneg_left h7 hκ0.le)).trans (by linarith))
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h8 i j).trans_eq ?_
    simp
    ring
  have h4 : IntegrableOn (fun p => κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) Q :=
    (continuousOn_const.mul ((continuous_rayLength hk.contDiff).continuousOn.sub
      (((h.contDiffOn_first.continuousOn.mono hQU).norm.pow 2).add
        ((h.contDiffOn_second.continuousOn.mono hQU).norm.pow 2))).abs).integrableOn_compact hQ
  have h7 : IntegrableOn (fun _ : ℂ × ℂ => 240 * κ) Q := integrableOn_const hQ.measure_lt_top.ne
  refine (integral_mono_of_nonneg (.of_forall fun p => by positivity)
    (h7.add (h4.const_mul 16))
      (ae_restrict_of_forall_mem hQ.measurableSet fun p hp => h3 hp)).trans ?_
  refine (integral_add h7 (h4.const_mul 16)).trans_le ?_
  rw [setIntegral_const, integral_const_mul, smul_eq_mul]
  have h8 : 0 ≤ C := (integral_nonneg fun p => by positivity).trans hC
  nlinarith [mul_le_mul_of_nonneg_right hV hκ0.le]

/-- **A solution near a ray** is a solution with bounded mass off the ray. -/
theorem exists_isThickSolution (D R : ℝ) {η : ℝ} (hη : 0 < η) : ∃ D' : ℝ, ∀ {L κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, 1 ≤ κ → IsFlatProfile (1 / 100) L k →
      IsRaySolution D L κ k A α β → ∃ s t : ℂ × ℂ → ℂ,
        (∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2, η < ‖p.2‖ → ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p ∧
          conj (s p) * t p = raySnd k p) ∧ ∀ b, ‖b‖ + R + 2 ≤ L →
            IsThickSolution s t α β A D' κ {p ∈ ball b R ×ˢ ball 0 2 | η < ‖p.2‖} := by
  obtain ⟨D₁, H₁⟩ := exists_isVacuumOn_ray hη
  obtain ⟨C, hC, H₂⟩ := exists_integral_le D R hη
  let V := volume.real (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) 2)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨|D₁| + 240 * V + 17 * C, fun {L κ k α β A} hκ hk h => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  obtain ⟨s, t, hst, hf⟩ := H₁ hk
  refine ⟨s, t, hf, fun b hb => ?_⟩
  set U : Set (ℂ × ℂ) := {p ∈ ball b R ×ˢ ball 0 2 | η < ‖p.2‖}
  have h0 : U ⊆ {p ∈ ball 0 L ×ˢ ball 0 2 | η < ‖p.2‖} := fun p hp =>
    ⟨⟨mem_ball_zero_iff.2 (by
      have h1 := mem_ball_iff_norm.1 hp.1.1
      linarith [norm_le_norm_add_norm_sub' p.1 b]), hp.1.2⟩, hp.2⟩
  have hU' : IsOpen U := (isOpen_ball.prod isOpen_ball).inter
    (isOpen_lt continuous_const continuous_snd.norm)
  have h1 := hst.subset hU' h0
  have h2 : IsSolutionOn κ (rayFst k) (raySnd k) U A α β :=
    h.isSolutionOn.subset (h0.trans (sep_subset _ _))
  have hd {p : ℂ × ℂ} (hp : p ∈ U) :
      defect s t α β p = rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by
    rw [defect, norm_sq_add_norm_sq_eq_rayLength (hf p (h0 hp).1 (h0 hp).2).1
      (hf p (h0 hp).1 (h0 hp).2).2]
  refine ⟨h1.mono (by linarith [le_abs_self D₁]), { h2 with
    curvature_eq := fun p hp => (hf p (h0 hp).1 (h0 hp).2).2 ▸ h2.curvature_eq p hp
    trace_eq := fun p hp => (hf p (h0 hp).1 (h0 hp).2).1 ▸ h2.trace_eq p hp },
    fun Q hQ hQU => ?_, fun Q hQ hQU => ?_⟩
  · rw [setIntegral_congr_fun hQ.measurableSet fun p hp => by rw [hd (hQU hp)]]
    linarith [H₂ hκ0.le hk h hb hQ hQU, abs_nonneg D₁]
  · have h5 : volume.real Q ≤ V := by
      have h6 : volume.real (ball b R ×ˢ ball (0 : ℂ) 2) = V := by
        rw [Measure.volume_eq_prod, measureReal_prod_prod, Measure.addHaar_real_ball_center]
        exact (measureReal_prod_prod _ _).symm
      exact (measureReal_mono (hQU.trans (sep_subset _ _))
        (isBounded_ball.prod isBounded_ball).measure_lt_top.ne).trans_eq h6
    refine (setIntegral_sum_abs_curvature_le hκ hk h2 hQ hQU (hQU.trans (h0.trans
      (sep_subset _ _))) (fun p hp => h.sum_sq_le p (h0 (hQU hp)).1) h5
        (H₂ hκ0.le hk h hb hQ hQU)).trans (mul_le_mul_of_nonneg_right ?_ hκ0.le)
    linarith [abs_nonneg D₁]

end SeibergWitten.FlatRay
