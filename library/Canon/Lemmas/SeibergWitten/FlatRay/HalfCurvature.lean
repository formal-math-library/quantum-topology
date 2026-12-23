/-
The curvature of a solution near a flat ray, at half the scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.ThickSolution
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.MovingField.ExcessNearZeros
import Canon.Lemmas.SeibergWitten.MovingField.SpinorNearZeros

/-!
# The curvature at half the scale

Consider a solution of the Seiberg-Witten equations near a flat ray whose zeros are near the ray. At
a fixed distance from the ray its curvature is at most of the expected size. By a barrier, which is
linear in the distance from the ray, the excess of the curvature is small near the ray, too.

## Main results

* `SeibergWitten.FlatRay.nonpos_of_flatLaplacian_pos`: **the maximum principle** on a product of
  discs.
* `SeibergWitten.FlatRay.exists_fieldExcess_le_add`: **the excess** of the curvature near the ray.
* `SeibergWitten.FlatRay.exists_sum_sq_half_le`: **the curvature** at half the scale.
-/

open Complex EmbeddedContact MeasureTheory Metric Set SeibergWitten.MovingField
open SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The Laplacian of the square of the length of an affine function. -/
theorem flatLaplacian_norm_sq_clm (l : ℂ × ℂ →L[ℝ] ℂ) (c : ℂ) (p : ℂ × ℂ) :
    flatLaplacian (fun q => ‖l q - c‖ ^ 2) p = 2 * ∑ i, ‖l (axis i)‖ ^ 2 := by
  have h1 : ContDiff ℝ ∞ fun q => l q - c := l.contDiff.sub contDiff_const
  have h2 : fderiv ℝ (fun q => l q - c) = fun _ => l :=
    funext fun _ => (l.hasFDerivAt.sub_const c).fderiv
  rw [flatLaplacian_norm_sq (A := 0) contDiffAt_const h1.contDiffAt, gradientSq,
    connectionLaplacian]
  simp [covariantDeriv, h2]

/-- The distance from the ray, made smooth. -/
def rayDistance (ε : ℝ) (p : ℂ × ℂ) : ℝ := √(‖p.2‖ ^ 2 + ε ^ 2)

variable {ε : ℝ} {p : ℂ × ℂ}

theorem rayDistance_pos (hε : 0 < ε) : 0 < rayDistance ε p := Real.sqrt_pos.2 (by positivity)

theorem contDiff_rayDistance (hε : 0 < ε) : ContDiff ℝ ∞ (rayDistance ε) :=
  ((contDiff_snd.norm_sq ℝ).add contDiff_const).sqrt fun p => by positivity

/-- The Laplacian of the distance from the ray. -/
theorem one_div_le_flatLaplacian_rayDistance (hε : 0 < ε) :
    1 / rayDistance ε p ≤ flatLaplacian (rayDistance ε) p := by
  have h0 := rayDistance_pos (p := p) hε
  have h1 := ((contDiff_rayDistance hε).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (x := p)
    (n := 2)
  have h2 : (fun q => rayDistance ε q * rayDistance ε q) = fun q => ‖q.2‖ ^ 2 + ε ^ 2 :=
    funext fun q => Real.mul_self_sqrt (by positivity)
  have h3 := flatLaplacian_mul h1 h1
  have h4 := flatLaplacian_norm_sq_clm (.snd ℝ ℂ ℂ) 0 p
  simp only [ContinuousLinearMap.coe_snd', sub_zero] at h4
  rw [h2, flatLaplacian_add (contDiff_snd.norm_sq ℝ).contDiffAt contDiffAt_const, h4,
    flatLaplacian_const, (by simp [Fin.sum_univ_four, axis]; norm_num :
      ∑ i, ‖(axis i).2‖ ^ 2 = 2)] at h3
  simp only [← pow_two] at h3
  have h5 (v : ℂ × ℂ) : rayDistance ε p * fderiv ℝ (rayDistance ε) p v = inner ℝ p.2 v.2 := by
    have h6 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq.add_const (ε ^ 2)).sqrt (by positivity)
    have h7 : fderiv ℝ (rayDistance ε) p = _ := h6.fderiv
    rw [h7]
    change rayDistance ε p * ((1 / (2 * rayDistance ε p)) * _) = _
    field_simp
    simp
    ring
  have h6 : rayDistance ε p ^ 2 * ∑ i, fderiv ℝ (rayDistance ε) p (axis i) ^ 2 = ‖p.2‖ ^ 2 := by
    simp only [Finset.mul_sum, ← mul_pow, h5]
    simp [Fin.sum_univ_four, axis, Complex.inner, Complex.sq_norm, normSq_apply]
    ring
  have h7 : ∑ i, fderiv ℝ (rayDistance ε) p (axis i) ^ 2 ≤ 1 := by
    have h9 : ‖p.2‖ ^ 2 ≤ rayDistance ε p ^ 2 := by
      rw [rayDistance, Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg ε)
    exact le_of_mul_le_mul_left (by rwa [h6, mul_one]) (pow_pos h0 2)
  rw [div_le_iff₀ h0]
  linarith

/-- **The maximum principle** on a product of discs. -/
theorem nonpos_of_flatLaplacian_pos {u : ℂ × ℂ → ℝ} {b : ℂ} {R η : ℝ}
    (hu : ∀ q ∈ closedBall b R ×ˢ closedBall (0 : ℂ) η, ContDiffAt ℝ 2 u q)
    (h1 : ∀ q ∈ closedBall b R ×ˢ closedBall (0 : ℂ) η, dist q.1 b = R ∨ ‖q.2‖ = η → u q ≤ 0)
    (h2 : ∀ q ∈ closedBall b R ×ˢ closedBall (0 : ℂ) η, 0 < u q → 0 < flatLaplacian u q) {p : ℂ × ℂ}
    (hp : p ∈ closedBall b R ×ˢ closedBall (0 : ℂ) η) : u p ≤ 0 := by
  by_contra! h
  obtain ⟨q, hq, hm⟩ := ((isCompact_closedBall b R).prod (isCompact_closedBall 0 η)).exists_isMaxOn
    ⟨p, hp⟩ fun q hq => (hu q hq).continuousAt.continuousWithinAt
  have h3 : 0 < u q := h.trans_le (hm hp)
  have h4 : q ∈ ball b R ×ˢ ball (0 : ℂ) η := by
    refine ⟨mem_ball.2 (lt_of_le_of_ne hq.1 fun h5 => h3.not_ge (h1 q hq (.inl h5))),
      mem_ball.2 (lt_of_le_of_ne hq.2 fun h5 => h3.not_ge (h1 q hq (.inr ?_)))⟩
    rwa [dist_zero_right] at h5
  exact (h2 q hq h3).not_ge (flatLaplacian_nonpos_of_isLocalMax (hu q hq) (hm.isLocalMax
    (Filter.mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds h4)
      (prod_mono ball_subset_closedBall ball_subset_closedBall))))

variable {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- **The size of the spinor** near the ray. -/
theorem exists_norm_sq_le_rayLength_add : ∃ K : ℝ, 0 < K ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ → IsFlatProfile (1 / 100) L k →
      IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β → ‖p.1‖ ≤ L - 1 →
        ‖p.2‖ ≤ 1 → ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ rayLength k p + K * κ ^ (-(1 / 3) : ℝ) := by
  obtain ⟨K, hK, H⟩ := exists_norm_sq_le_sqrt_add 10 one_half_pos
  refine ⟨K, hK, fun {L κ k α β A p} hκ hk h hp1 hp2 => H κ hκ (isOpen_ball.prod isOpen_ball)
    ((contDiff_rayFst hk.contDiff).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    ((contDiff_raySnd hk.contDiff).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (fun q hq n hn => hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 hq.1)
      (mem_ball_zero_iff.1 hq.2) (by lia)) h fun x hx => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hx
  have h1 := (norm_fst_le (x - p)).trans hx
  have h2 := (norm_snd_le (x - p)).trans hx
  rw [Prod.fst_sub] at h1
  rw [Prod.snd_sub] at h2
  rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
  constructor <;>
    linarith [norm_le_norm_add_norm_sub' x.1 p.1, norm_le_norm_add_norm_sub' x.2 p.2]

/-- The excess of a solution near a flat ray is smooth. -/
theorem contDiffAt_fieldExcess (hκ : 0 < κ) (hk : ContDiff ℝ ∞ k)
    (h : IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β)
    (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) :
    ContDiffAt ℝ 2 (fieldExcess κ (rayFst k) (raySnd k) α β A) p := by
  have hU : IsOpen (ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) := isOpen_ball.prod isOpen_ball
  refine ContDiffAt.sub ?_ (contDiffAt_const.mul ((contDiffAt_fieldLength hκ ?_ ?_).sub ?_))
  · exact ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.sum fun i _ =>
      ((contDiffAt_antiSelfDual (h.contDiffOn_form.contDiffAt (hU.mem_nhds hp)) i).of_le
        (WithTop.coe_le_coe.2 le_top)).pow 2)) (by positivity)
  · exact (contDiff_rayFst hk).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  · exact (contDiff_raySnd hk).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  · exact (contDiffAt_norm_sq_add_norm_sq h hU hp).of_le (WithTop.coe_le_coe.2 le_top)

/-- **The excess near the ray** is bounded by its values at a small distance from the ray, and by
rough bounds further along the ray. -/
theorem exists_fieldExcess_le_add : ∃ C : ℝ, 0 < C ∧ ∀ {L κ R M N η : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ → IsFlatProfile (1 / 100) L k →
      IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β → 0 < R → 0 ≤ M → 0 ≤ N →
      η ≤ 1 → κ ^ (-(1 / 3) : ℝ) ≤ η → 16 * M * η ≤ R ^ 2 → ‖p.1‖ + R ≤ L - 1 → ‖p.2‖ ≤ η →
      (∀ q ∈ closedBall p.1 R ×ˢ closedBall (0 : ℂ) η, ‖q.2‖ = η →
        fieldExcess κ (rayFst k) (raySnd k) α β A q ≤ N) →
      (∀ q ∈ closedBall p.1 R ×ˢ closedBall (0 : ℂ) η,
        fieldExcess κ (rayFst k) (raySnd k) α β A q ≤ M * κ) →
        fieldExcess κ (rayFst k) (raySnd k) α β A p ≤ N + C * η * κ := by
  obtain ⟨K₁, hK₁, H₁⟩ := exists_le_flatLaplacian_fieldExcess 10
  obtain ⟨K₂, hK₂, H₂⟩ := exists_norm_sq_le_rayLength_add
  set C := K₁ * (3 + K₂) * 3 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨2 * (C + 1), by positivity, fun {L κ R M N η k α β A p} hκ hk h hR hM hN hη hεη hMη hp1
    hp2 hN' hM' => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  set ε := κ ^ (-(1 / 3) : ℝ) with hε'
  have hε : 0 < ε := Real.rpow_pos_of_pos hκ0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num)
  have hη0 : 0 < η := hε.trans_le hεη
  set U := ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hc := contDiff_rayFst hk.contDiff
  have hw := contDiff_raySnd hk.contDiff
  set E := fieldExcess κ (rayFst k) (raySnd k) α β A
  set len := fieldLength κ (rayFst k) (raySnd k)
  have hlen (q : ℂ × ℂ) : 0 < len q ∧ rayLength k q ≤ len q ∧ ε ≤ len q :=
    ⟨fieldLength_pos hκ0, sqrt_le_fieldLength hκ0, le_fieldLength hκ0⟩
  set S := closedBall p.1 R ×ˢ closedBall (0 : ℂ) η
  have hS {q : ℂ × ℂ} (hq : q ∈ S) : ‖q.1‖ ≤ L - 1 ∧ ‖q.2‖ ≤ η := by
    have h1 := mem_closedBall_iff_norm.1 hq.1
    exact ⟨by linarith [norm_le_norm_add_norm_sub' q.1 p.1], mem_closedBall_zero_iff.1 hq.2⟩
  have hSU {q : ℂ × ℂ} (hq : q ∈ S) : q ∈ U :=
    ⟨mem_ball_zero_iff.2 (by linarith [(hS hq).1]), mem_ball_zero_iff.2 (by linarith [(hS hq).2])⟩
  have hρ {q : ℂ × ℂ} (hq : q ∈ S) : rayDistance ε q ≤ 3 * len q ∧ rayDistance ε q ≤ 2 * η := by
    have h1 : rayDistance ε q ≤ ‖q.2‖ + ε := Real.sqrt_le_iff.2 ⟨by positivity,
      by linarith [mul_nonneg (norm_nonneg q.2) hε.le, add_sq ‖q.2‖ ε]⟩
    have h2 := hk.le_rayLength (p := q) (by linarith [(hS hq).1])
    exact ⟨by linarith [hlen q, norm_nonneg q.2], by linarith [(hS hq).2]⟩
  -- the Laplacian of the excess
  have hEL {q : ℂ × ℂ} (hq : q ∈ S) (h0 : 0 < E q) :
      -(C * κ) / rayDistance ε q ≤ flatLaplacian E q := by
    have h1 := H₁ κ hκ hU hc.contDiffOn hw.contDiffOn h (hSU hq) fun n hn =>
      hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 (hSU hq).1) (mem_ball_zero_iff.1 (hSU hq).2)
        (by lia)
    refine le_trans ?_ h1
    have h2 : 0 ≤ 2 * κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) * E q := by positivity
    have h3 := hk.rayLength_le (p := q) (by linarith [(hS hq).1])
    have h4 := H₂ hκ hk h (hS hq).1 ((hS hq).2.trans hη)
    have h5 : K₁ * κ * (1 + ‖α q‖ ^ 2 + ‖β q‖ ^ 2) / len q ≤ C * κ / rayDistance ε q := by
      rw [div_le_div_iff₀ (hlen q).1 (rayDistance_pos hε)]
      have h6 : 1 + ‖α q‖ ^ 2 + ‖β q‖ ^ 2 ≤ 3 + K₂ := by
        linarith [(hS hq).2, mul_le_mul_of_nonneg_left hε1 hK₂.le]
      calc _ ≤ K₁ * κ * (3 + K₂) * (3 * len q) := by
            gcongr
            exacts [(rayDistance_pos hε).le, (hρ hq).1]
        _ = _ := by ring
    rw [neg_div]
    linarith
  -- the barrier
  let f (q : ℂ × ℂ) : ℝ := (C + 1) * κ * rayDistance ε q +
    (-(M * κ / R ^ 2) * ‖q.1 - p.1‖ ^ 2 + -(N + 2 * (C + 1) * κ * η))
  have hE2 {q : ℂ × ℂ} (hq : q ∈ S) : ContDiffAt ℝ 2 E q :=
    contDiffAt_fieldExcess hκ0 hk.contDiff h (hSU hq)
  have hρ2 : ContDiff ℝ 2 (rayDistance ε) :=
    (contDiff_rayDistance hε).of_le (WithTop.coe_le_coe.2 le_top)
  have hd2 : ContDiff ℝ 2 fun q : ℂ × ℂ => ‖q.1 - p.1‖ ^ 2 :=
    (contDiff_fst.sub contDiff_const).norm_sq ℝ
  have hf2 : ContDiff ℝ 2 f :=
    (contDiff_const.mul hρ2).add ((contDiff_const.mul hd2).add contDiff_const)
  have hfq {q : ℂ × ℂ} (hq : q ∈ S) : f q ≤ -(M * κ / R ^ 2 * ‖q.1 - p.1‖ ^ 2) - N := by
    have h2 := mul_le_mul_of_nonneg_left (hρ hq).2 (show 0 ≤ (C + 1) * κ by positivity)
    simp only [f]
    linarith
  have h1 := nonpos_of_flatLaplacian_pos (u := fun q => E q + f q) (b := p.1) (R := R)
    (η := η) (fun q hq => (hE2 hq).add hf2.contDiffAt) (fun q hq hq' => ?_) (fun q hq hq' => ?_)
    (p := p) ⟨mem_closedBall_self hR.le, mem_closedBall_zero_iff.2 hp2⟩
  · have h2 : f p = (C + 1) * κ * rayDistance ε p - (N + 2 * (C + 1) * κ * η) := by
      simp [f]
      ring
    have h3 : 0 ≤ (C + 1) * κ * rayDistance ε p :=
      mul_nonneg (by positivity) (rayDistance_pos hε).le
    rw [h2] at h1
    linarith
  · have h2 := hfq hq
    obtain h4 | h4 := hq'
    · rw [← dist_eq_norm, h4] at h2
      have h5 : M * κ / R ^ 2 * R ^ 2 = M * κ := by field_simp
      linarith [hM' q hq]
    · have h5 : 0 ≤ M * κ / R ^ 2 * ‖q.1 - p.1‖ ^ 2 := by positivity
      linarith [hN' q hq h4]
  · have h2 := hfq hq
    have h4 : 0 ≤ M * κ / R ^ 2 * ‖q.1 - p.1‖ ^ 2 := by positivity
    have h5 := hEL hq (by linarith)
    have h6 := flatLaplacian_norm_sq_clm (.fst ℝ ℂ ℂ) p.1 q
    rw [(by simp [Fin.sum_univ_four, axis]; norm_num :
      ∑ i, ‖ContinuousLinearMap.fst ℝ ℂ ℂ (axis i)‖ ^ 2 = 2)] at h6
    simp only [ContinuousLinearMap.coe_fst'] at h6
    rw [flatLaplacian_add (hE2 hq) hf2.contDiffAt, flatLaplacian_add
      (contDiff_const.mul hρ2).contDiffAt
        ((contDiff_const.mul hd2).add contDiff_const).contDiffAt,
      flatLaplacian_const_mul hρ2.contDiffAt, flatLaplacian_add
        (contDiff_const.mul hd2).contDiffAt contDiffAt_const,
      flatLaplacian_const_mul hd2.contDiffAt, flatLaplacian_const, h6]
    have h7 := one_div_le_flatLaplacian_rayDistance (p := q) hε
    have h8 : 4 * (M / R ^ 2) < 1 / rayDistance ε q := by
      rw [lt_div_iff₀ (rayDistance_pos hε)]
      have h9 : M / R ^ 2 * (2 * η) ≤ 1 / 8 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      have h10 := mul_le_mul_of_nonneg_left (hρ hq).2 (show 0 ≤ M / R ^ 2 by positivity)
      linarith
    rw [div_eq_mul_one_div] at h5
    have h10 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ (C + 1) * κ by positivity)
    have h11 := mul_lt_mul_of_pos_left h8 hκ0
    have h12 : M * κ / R ^ 2 = κ * (M / R ^ 2) := by ring
    rw [h12]
    linarith

/-- **The curvature at half the scale**. -/
theorem exists_sum_sq_half_le (D : ℝ) : ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ K : ℝ, 0 < K ∧ ∀ {κ : ℝ}
    {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ →
      IsFlatProfile (1 / 100) L k → IsRaySolution D L κ k A α β → ‖p.1‖ ≤ L / 2 → ‖p.2‖ ≤ 1 →
        ∑ i, antiSelfDual A p i ^ 2 ≤ (4 * κ) ^ 2 := by
  obtain ⟨K₂, hK₂, H₂⟩ := exists_norm_sq_le_rayLength_add
  obtain ⟨C, hC, H₁⟩ := exists_fieldExcess_le_add
  set η := min (1 / 16) (1 / (4 * C)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 16 := min_le_left _ _
  have hCη : C * η ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 16) (1 / (4 * C))) hC.le
    refine this.trans_eq ?_
    field_simp
  obtain ⟨D', H₃⟩ := exists_isThickSolution D 1 (half_pos hη0)
  obtain ⟨N, hN, H₄⟩ := exists_excess_le D' (r := η / 4) (by positivity)
  have hev : ∀ᶠ κ : ℝ in Filter.atTop, N ≤ κ ∧ 2 ≤ κ ∧ κ ^ (-(1 / 3) : ℝ) ≤ η ∧
      K₂ * κ ^ (-(1 / 3) : ℝ) ≤ 1 / 2 ∧ N * √κ ≤ κ / 4 := by
    have h1 : Filter.Tendsto (fun κ : ℝ => κ ^ (-(1 / 3) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h2 := h1.const_mul K₂
    rw [mul_zero] at h2
    filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 2,
      h1.eventually_le_const hη0, h2.eventually_le_const one_half_pos,
      Filter.eventually_ge_atTop ((4 * N) ^ 2)] with κ h3 h4 h5 h6 h7
    refine ⟨h3, h4, h5, h6, ?_⟩
    have h8 := Real.le_sqrt_of_sq_le h7
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ κ), Real.sqrt_nonneg κ]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  refine ⟨16, fun L hL => ⟨max K 1, by positivity, fun {κ k α β A p} hκ hk h hp1 hp2 => ?_⟩⟩
  obtain ⟨hNκ, hκ2, hεη, hK₂ε, hNκ'⟩ := hK κ ((le_max_left _ _).trans hκ)
  have hκ0 : 0 < κ := by linarith
  set E := fieldExcess κ (rayFst k) (raySnd k) α β A
  set len := fieldLength κ (rayFst k) (raySnd k)
  have hlen (q : ℂ × ℂ) : rayLength k q ≤ len q := sqrt_le_fieldLength hκ0
  have hE (q : ℂ × ℂ) : E q = √(1 + ∑ i, antiSelfDual A q i ^ 2) -
    κ * (len q - (‖α q‖ ^ 2 + ‖β q‖ ^ 2)) := rfl
  -- the excess is at most of the size of the field
  have hE9 (q : ℂ × ℂ) (hq1 : ‖q.1‖ ≤ L - 3) (hq2 : ‖q.2‖ ≤ 1) : E q ≤ 9 * κ := by
    have h1 : √(1 + ∑ i, antiSelfDual A q i ^ 2) ≤ 1 + 8 * κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      linarith [h.sum_sq_le q
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩]
    have h2 := H₂ (by linarith) hk h.isSolutionOn (by linarith : ‖q.1‖ ≤ L - 1) hq2
    nlinarith [hE q, hlen q]
  -- away from the ray it is small
  have hEη (q : ℂ × ℂ) (hq1 : ‖q.1‖ ≤ L - 3) (hq2 : ‖q.2‖ ≤ 1) (hq3 : η ≤ ‖q.2‖) :
      E q ≤ N * √κ := by
    obtain ⟨s, t, hst, h1⟩ := H₃ (by linarith) hk h
    have h2 := (H₄ κ hNκ (p := q) (h1 q.1 (by linarith)) ?_).1
    · obtain ⟨h3, h4⟩ := hst q ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2
        (by linarith)⟩ (by linarith)
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
        ((norm_sq_add_norm_sq_eq_rayLength h3 h4).trans_le (hlen q)) _) hκ0.le) _).trans h2
    · intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have h3 := (norm_fst_le (x - q)).trans hx
      have h4 := (norm_snd_le (x - q)).trans hx
      rw [Prod.fst_sub] at h3
      rw [Prod.snd_sub] at h4
      have h5 := norm_le_norm_add_norm_sub' x.2 q.2
      have h6 := norm_le_norm_add_norm_sub x.2 q.2
      exact ⟨⟨mem_ball_iff_norm.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩, by linarith⟩
  have hEp : E p ≤ N * √κ + κ / 4 := by
    obtain hp3 | hp3 := le_total η ‖p.2‖
    · linarith [hEη p (by linarith) hp2 hp3]
    have hq {q : ℂ × ℂ} (hq : q ∈ closedBall p.1 (L / 4) ×ˢ closedBall (0 : ℂ) η) :
        ‖q.1‖ ≤ L - 3 ∧ ‖q.2‖ ≤ 1 := by
      have h1 := mem_closedBall_iff_norm.1 hq.1
      have h2 := mem_closedBall_zero_iff.1 hq.2
      exact ⟨by linarith [norm_le_norm_add_norm_sub' q.1 p.1], by linarith⟩
    have h1 := H₁ (R := L / 4) (M := 9) (N := N * √κ) (by linarith) hk h.isSolutionOn (by linarith)
      (by norm_num) (by positivity) (by linarith) hεη (by nlinarith) (by linarith) hp3
      (fun q hq' h2 => hEη q (hq hq').1 (hq hq').2 h2.ge) fun q hq' => hE9 q (hq hq').1 (hq hq').2
    linarith [mul_le_mul_of_nonneg_right hCη hκ0.le]
  have h1 : √(1 + ∑ i, antiSelfDual A p i ^ 2) ≤ 4 * κ := by
    have h3 := hk.rayLength_le (p := p) (by linarith)
    have h4 : len p ≤ 2 := by
      have : len p ≤ rayLength k p + κ ^ (-(1 / 3) : ℝ) := fieldLength_le hκ0
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hκ0.le
    have h6 : 0 ≤ κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
    linarith [hE p]
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  linarith

end SeibergWitten.FlatRay
