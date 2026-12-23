/-
Solutions of the Seiberg-Witten equations near a flat ray are long near each point.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.LongSection
import Canon.Lemmas.SeibergWitten.FlatRay.AlongZeros
import Canon.Lemmas.SeibergWitten.FlatRay.Window

/-!
# The length of spinors near a flat ray

The spinor of a solution near a flat ray is nowhere much longer than that of the vacuum. Near each
point there are points where it is not much shorter, either. The distance to these points is
comparable with the unit of length that belongs to the field.

## Main results

* `SeibergWitten.MovingField.exists_one_le_mul_norm_sq`: solutions with bounded mass.
* `SeibergWitten.FlatRay.exists_le_norm_sq_near_start`: solutions near a ray.
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

/-- **A solution with bounded mass is long** at some point near each point. -/
theorem SeibergWitten.MovingField.exists_one_le_mul_norm_sq (D : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, IsThickSolution s t α β A D κ U →
      closedBall p r ⊆ U → ∃ q ∈ ball p (K / √κ), 1 ≤ K * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by
  obtain ⟨K, l, hK, hl, h1⟩ := exists_box D hr
  obtain ⟨ρ, K', hρ, h2⟩ := exists_lt_norm_sq K (one_pos (α := ℝ))
  refine ⟨K + |K'| + ρ ^ 2 + 2 * l * ρ + 2 * |D|, by positivity,
    fun κ hκ U s t α β A p h hp => ?_⟩
  have h0 : 0 ≤ |K'| + ρ ^ 2 + 2 * l * ρ + 2 * |D| := by positivity
  have hκ0 : 0 < κ := by linarith
  have hκ1 : ρ / √(2 * κ) < 1 := by
    rw [div_lt_one (by positivity)]
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 ≤ |K'| + 2 * l * ρ + 2 * |D| := by positivity
    linarith
  obtain ⟨a, b, hab, J, -, hφ, -, -, hJ, hu, -, -, hm⟩ := h1 κ (by linarith) h hp
  obtain ⟨x, hx, hxu⟩ := h2 J (2 * κ) _ _ _ 0 (by
    have : 0 ≤ ρ ^ 2 + 2 * l * ρ + 2 * |D| := by positivity
    linarith [le_abs_self K']) isOpen_ball hJ hu le_rfl hm
  have hq := hp (ball_subset_closedBall (hφ (ball_subset_ball hκ1.le hx)))
  refine ⟨p + l • turn a b x, ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    have h3 : ρ / √(2 * κ) ≤ ρ / √κ := by
      gcongr
      linarith
    have h4 : l * ‖turn a b x‖ ≤ l * (2 * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((turn a b).le_of_opNorm_le (norm_turn_le hab) x) hl.le
    have h5 : l * (2 * ‖x‖) < l * (2 * (ρ / √κ)) := by
      gcongr
      exact (mem_ball_zero_iff.1 hx).trans_le h3
    refine (h4.trans_lt h5).trans_le ?_
    rw [← mul_div_assoc, ← mul_div_assoc]
    gcongr
    have : 0 ≤ |K'| + ρ ^ 2 + 2 * |D| := by positivity
    linarith
  · have h3 := h.isVacuumOn.norm_sq_pos hq
    have h4 := norm_sq_add_norm_sq_eq (α := α) (β := β) h3.ne'
    have h5 := h.isVacuumOn.one_le _ hq
    have h6 : 0 ≤ K + |K'| + ρ ^ 2 + 2 * l * ρ := by positivity
    set q := p + l • turn a b x
    set m := ‖s q‖ ^ 2 + ‖t q‖ ^ 2
    have h7 : m * (5 / 8) ≤ ‖α q‖ ^ 2 + ‖β q‖ ^ 2 := by
      have h8 : m * (5 / 8) ≤ m * ‖firstPart s t α β q‖ ^ 2 := by gcongr
      have h9 : 0 ≤ ‖secondPart s t α β q‖ ^ 2 / m := by positivity
      linarith
    have h8 : 2 * |D| * (m * (5 / 8)) ≤ 2 * |D| * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by gcongr
    have h9 : D * m ≤ |D| * m := by gcongr; exact le_abs_self D
    have h10 : 0 ≤ (K + |K'| + ρ ^ 2 + 2 * l * ρ) * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by positivity
    linarith

namespace SeibergWitten.FlatRay

/-- **A solution near a ray** on which the field does not vanish is a solution with bounded mass. -/
private theorem exists_isThickSolution_of_le (D : ℝ) {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ D' : ℝ,
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, 1 ≤ L → 1 ≤ κ →
      IsFlatProfile (1 / 100) L k → IsRaySolution D L κ k A α β →
      (∀ t, |t| < 1 → k₁ ≤ k t) ∨ (∀ t, |t| < 1 → k₁ ≤ -k t) →
        ∃ s t : ℂ × ℂ → ℂ, IsThickSolution s t α β A D' κ (ball 0 1 ×ˢ ball 0 2) := by
  obtain ⟨D₁, H⟩ := exists_isVacuumOn_of_bounds (10 + 1 / k₁ + 1 / k₁ ^ 2)
  set V := volume.real (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨|D₁| + 240 * V + 17 * (k₁⁻¹ * |D|), fun {L κ k A α β} hL hκ hk h h0 => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  set U : Set (ℂ × ℂ) := ball 0 1 ×ˢ ball 0 2
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hUL : U ⊆ ball 0 L ×ˢ ball 0 2 := Set.prod_mono (ball_subset_ball hL) le_rfl
  have him {p : ℂ × ℂ} (hp : p ∈ U) : |p.1.im| < 1 :=
    (abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hp.1)
  have hk1 {p : ℂ × ℂ} (hp : p ∈ U) : k₁ ≤ |rayFst k p| := by
    rcases h0 with h0 | h0
    · exact (h0 _ (him hp)).trans (le_abs_self _)
    · exact (h0 _ (him hp)).trans (neg_le_abs _)
  have hk2 {x : ℝ} (hx : k₁ ≤ x) : 1 ≤ (10 + 1 / k₁ + 1 / k₁ ^ 2) * x := by
    have h1 : 1 ≤ 1 / k₁ * x := by rwa [one_div_mul_eq_div, one_le_div hk₁]
    have h2 : 0 ≤ (10 + 1 / k₁ ^ 2) * x := mul_nonneg (by positivity) (hk₁.le.trans hx)
    linarith
  obtain ⟨s, t, hst, hf⟩ := H hU (contDiff_rayFst hk.contDiff).contDiffOn
    (contDiff_raySnd hk.contDiff).contDiffOn (fun p hp => by
      refine ⟨?_, fun n hn => ?_⟩
      · have h1 : 1 ≤ 1 / k₁ ^ 2 * rayFst k p ^ 2 := by
          rw [one_div_mul_eq_div, one_le_div (by positivity), ← sq_abs (rayFst k p)]
          gcongr
          exact hk1 hp
        have h2 : 0 ≤ (10 + 1 / k₁) * rayFst k p ^ 2 := by positivity
        have h3 : 0 ≤ (10 + 1 / k₁ + 1 / k₁ ^ 2) * (4 * ‖raySnd k p‖ ^ 2) := by positivity
        linarith
      · obtain ⟨h1, h2⟩ := hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 (hUL hp).1)
          (mem_ball_zero_iff.1 hp.2) hn
        have h3 : 0 ≤ 1 / k₁ + 1 / k₁ ^ 2 := by positivity
        constructor <;> linarith)
    (h0.imp (fun h0 p hp => hk2 ((h0 _ (him hp)).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)))) fun h0 p hp => hk2 ((h0 _ (him hp)).trans
        ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans_eq (sub_eq_add_neg _ _).symm)))
  have hd {p : ℂ × ℂ} (hp : p ∈ U) :
      defect s t α β p = rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by
    rw [defect, norm_sq_add_norm_sq_eq_rayLength (hf p hp).1 (hf p hp).2]
  have h2 := h.isSolutionOn.subset hUL
  have hm (Q : Set (ℂ × ℂ)) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
      ∫ p in Q, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ k₁⁻¹ * |D| := by
    have h3 := (continuous_rayLength hk.contDiff).continuousOn (s := Q)
    have h4 : ContinuousOn (fun p => κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) Q :=
      continuousOn_const.mul (h3.sub (((h2.contDiffOn_first.continuousOn.mono hQU).norm.pow 2).add
        ((h2.contDiffOn_second.continuousOn.mono hQU).norm.pow 2))).abs
    refine (setIntegral_mono_on (h4.integrableOn_compact hQ) (((h3.mul h4).integrableOn_compact
      hQ).const_mul k₁⁻¹) hQ.measurableSet fun p hp => ?_).trans ?_
    · rw [Pi.mul_apply, ← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      rw [inv_mul_eq_div, one_le_div hk₁]
      exact (hk1 (hQU hp)).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity)))
    · rw [integral_const_mul]
      gcongr
      refine le_trans (le_of_eq ?_) ((h.integral_le 0 (ball_subset_ball hL) Q hQ hQU).trans
        (le_abs_self D))
      exact integral_congr_ae (.of_forall fun p => mul_left_comm _ _ _)
  refine ⟨s, t, hst.mono ?_, { h2 with
    curvature_eq := fun p hp => (hf p hp).2 ▸ h2.curvature_eq p hp
    trace_eq := fun p hp => (hf p hp).1 ▸ h2.trace_eq p hp }, fun Q hQ hQU => ?_,
    fun Q hQ hQU => ?_⟩
  · have : 0 ≤ 240 * V + 17 * (k₁⁻¹ * |D|) := by positivity
    linarith [le_abs_self D₁]
  · rw [setIntegral_congr_fun hQ.measurableSet fun p hp => by rw [hd (hQU hp)]]
    have : 0 ≤ |D₁| + 240 * V + 16 * (k₁⁻¹ * |D|) := by positivity
    linarith [hm Q hQ hQU]
  · refine (setIntegral_sum_abs_curvature_le hκ hk h2 hQ hQU (hQU.trans hUL)
      (fun p hp => h.sum_sq_le p (hUL (hQU hp))) (V := V) ?_ (hm Q hQ hQU)).trans
        (mul_le_mul_of_nonneg_right ?_ hκ0.le)
    · exact measureReal_mono hQU (isBounded_ball.prod isBounded_ball).measure_lt_top.ne
    · have : 0 ≤ |D₁| + k₁⁻¹ * |D| := by positivity
      linarith

/-- **A solution near a ray is long** at some point near each point, if the field or the parameter
is bounded there. -/
private theorem exists_one_le_of_isRaySolution (D N : ℝ) {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ K : ℝ, 0 < K ∧
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ} {z : ℂ}, 3 ≤ L → 1 ≤ κ →
      IsFlatProfile (1 / 100) L k → IsRaySolution D L κ k A α β → ‖z‖ ≤ 1 →
      (κ ≤ N ∨ 1 / 2 ≤ ‖z‖ ∨ (∀ t, |t| < 1 → k₁ ≤ k t) ∨ ∀ t, |t| < 1 → k₁ ≤ -k t) →
        ∃ q ∈ ball ((0 : ℂ), z) (K / √κ), 1 ≤ K * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by
  obtain ⟨D₁, H₁⟩ := exists_isThickSolution D 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨D₂, H₂⟩ := exists_isThickSolution_of_le D hk₁
  obtain ⟨K₁, hK₁, h₁⟩ := exists_one_le_mul_norm_sq D₁ (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨K₂, hK₂, h₂⟩ := exists_one_le_mul_norm_sq D₂ (show (0 : ℝ) < 1 / 2 by norm_num)
  set N' := max N (max K₁ K₂)
  refine ⟨K₁ + K₂ + 8 + 3 * √N', by positivity, fun {L κ k A α β z} hL hκ hk h hz h0 => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hmono {K : ℝ} (hK : K ≤ K₁ + K₂ + 8 + 3 * √N')
      (hq : ∃ q ∈ ball ((0 : ℂ), z) (K / √κ), 1 ≤ K * (‖α q‖ ^ 2 + ‖β q‖ ^ 2)) :
      ∃ q ∈ ball ((0 : ℂ), z) ((K₁ + K₂ + 8 + 3 * √N') / √κ),
        1 ≤ (K₁ + K₂ + 8 + 3 * √N') * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by
    obtain ⟨q, hq, hq'⟩ := hq
    exact ⟨q, ball_subset_ball (by gcongr) hq, hq'.trans (by gcongr)⟩
  have hmem {q : ℂ × ℂ} {r : ℝ} (hq : q ∈ closedBall ((0 : ℂ), z) r) :
      ‖q.1‖ ≤ r ∧ ‖q.2‖ ≤ 1 + r ∧ ‖z‖ - r ≤ ‖q.2‖ := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_eq_norm] at hq
    have h1 := norm_le_norm_add_norm_sub' q.2 z
    have h2 := norm_le_norm_add_norm_sub q.2 z
    exact ⟨hq.1, by linarith, by linarith⟩
  have hN' : 0 ≤ √N' := Real.sqrt_nonneg _
  rcases le_or_gt κ N' with h1 | h1
  · refine ⟨(0, 1), ?_, ?_⟩
    · rw [mem_ball_iff_norm, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _), lt_div_iff₀ (by positivity)]
      have h2 : ‖1 - z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      have h3 : √κ ≤ √N' := Real.sqrt_le_sqrt h1
      have h4 : ‖1 - z‖ * √κ ≤ 2 * √N' := by gcongr
      linarith
    · have h2 := (h.le_norm_sq (0, 1) ⟨by simp; linarith, by simp⟩ (by simp)).2
      have h3 : 0 ≤ (K₁ + K₂ + 3 * √N') * (‖α (0, 1)‖ ^ 2 + ‖β (0, 1)‖ ^ 2) := by positivity
      simp only [norm_one] at h2
      linarith [sq_nonneg ‖β (0, 1)‖]
  obtain ⟨h2, h3, h4⟩ : N < κ ∧ K₁ < κ ∧ K₂ < κ := by simpa [N'] using h1
  rcases h0 with h0 | h0 | h0
  · exact absurd h0 h2.not_ge
  · obtain ⟨s, t, -, h5⟩ := H₁ hκ hk h
    refine hmono (by linarith) (h₁ κ h3.le (h5 0 (by rw [norm_zero]; linarith)) fun q hq => ?_)
    obtain ⟨h6, h7, h8⟩ := hmem hq
    exact ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩, by linarith⟩
  · obtain ⟨s, t, h5⟩ := H₂ (by linarith) hκ hk h h0
    refine hmono (by linarith) (h₂ κ h4.le h5 fun q hq => ?_)
    obtain ⟨h6, h7, -⟩ := hmem hq
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩

/-- **The spinor is long** at some point near each point of a half ball, and nowhere too long. -/
theorem exists_le_norm_sq_near_start : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ c₀ : ℝ,
    0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∃ K : ℝ, 0 < K ∧ ∀ {κ : ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {α β : ℂ × ℂ → ℂ}, K ≤ κ → IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β →
      ∀ p : ℂ × ℂ, |p.1.im| ≤ 1 / 2 → ‖p.2‖ ≤ 1 →
        let l := rayLength (fun t => c * t ^ 3) p + κ ^ (-(1 / 3) : ℝ)
        (∃ q ∈ ball p (K / √(κ * l)), l ≤ K * (‖α q‖ ^ 2 + ‖β q‖ ^ 2)) ∧
          ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ K * l := by
  obtain ⟨D₀, H⟩ := exists_isRaySolution_zoom
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, H⟩ := H D hD
  refine ⟨max L₀ 3, fun L hL => ?_⟩
  obtain ⟨hL, hL3⟩ := max_le_iff.1 hL
  obtain ⟨δ, K₁, hδ, hK₁, H⟩ := H L hL
  -- the constants
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ 1 / 200 :=
    ⟨min δ (1 / 200), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨η / (24 * L * (1 + L) ^ 2), by positivity, fun c hc hc0 => ?_⟩
  have hcη : c ≤ η := hc0.trans (div_le_self hη.le (by nlinarith [sq_nonneg L]))
  set ε := 6 * c * (1 + L) ^ 2
  have hε : 4 * L * ε ≤ η := by
    rw [le_div_iff₀ (by positivity)] at hc0
    linarith
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : 3 * ε ≤ L * ε := by gcongr
  set N := K₁ + 1
  obtain ⟨K₂, hK₂, h₂⟩ := exists_one_le_of_isRaySolution D (8 * N ^ 3)
    (show 0 < η / 4 by positivity)
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_sq_le_rayLength_add
  refine ⟨N ^ 3 + 3 * K₂ + (1 + K₃), by positivity, fun {κ A α β} hκ h ⟨b, z⟩ hb hz => ?_⟩
  have hN3 : N ≤ N ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hκN : N ^ 3 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  set k : ℝ → ℝ := fun t => c * t ^ 3
  have hk : ContDiff ℝ ∞ k := contDiff_const.mul (contDiff_id.pow 3)
  have hk3 : |k b.im| ≤ c := by
    rw [abs_mul, abs_of_pos hc, abs_pow]
    exact mul_le_of_le_one_right hc.le (pow_le_one₀ (abs_nonneg _) (by linarith))
  have hkε (t : ℝ) (ht : |t - b.im| < L) (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
      |iteratedDeriv n k t| ≤ ε :=
    abs_iteratedDeriv_cube_le hc.le (by linarith)
      (by linarith [abs_sub_abs_le_abs_sub t b.im]) hn hn4
  have hflat {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hks : |k b.im| ≤ η * s) :
      IsFlatProfile (1 / 100) L (zoomProfile b.im s k) :=
    .zoom hk hs hs1 hkε (by linarith) (by linarith [(div_le_iff₀ hs).2 hks])
  obtain ⟨hμ, hμκ, hμN⟩ := scale_bounds (by positivity) hκN rfl
  have hray := h b (show |b.im| ≤ 1 by linarith)
  have hr : 0 ≤ rayLength k (b, z) := Real.sqrt_nonneg _
  intro l
  set μ := κ ^ (-(1 / 3) : ℝ)
  constructor
  · -- the scale
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (x := max (max ‖z‖ (|k b.im| / η)) (μ * N))
      (by positivity) (max_le (max_le hz ((div_le_one hη).2 (hk3.trans hcη))) hμN)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    obtain ⟨hm, hm3⟩ := max_le_iff.1 hn'
    obtain ⟨hm1, hm2⟩ := max_le_iff.1 hm
    rw [pow_succ, mul_one_div, lt_max_iff, lt_max_iff] at hn
    rw [div_le_iff₀ hη] at hm2
    have hs3 : κ / 8 ^ n = ((1 / 2) ^ n) ^ 3 * κ := by
      rw [← pow_mul, mul_comm n, pow_mul, div_eq_inv_mul, ← inv_pow]
      norm_num
    have hκs : N ^ 3 ≤ κ / 8 ^ n := by
      rw [hs3]
      calc N ^ 3 = (μ * N) ^ 3 * κ := by linear_combination -N ^ 3 * hμκ
        _ ≤ _ := by gcongr
    have hk2 : |k b.im| * 2 ^ n ≤ δ := by
      calc |k b.im| * 2 ^ n ≤ (1 / 2) ^ n * η * 2 ^ n := by gcongr
        _ = η := by
          rw [mul_right_comm, ← mul_pow]
          norm_num
        _ ≤ δ := hηδ
    have h4 := H hk (fun t ht n hn hn4 => (hkε t ht n hn hn4).trans (by linarith)) hray n
      ((le_div_iff₀ (by positivity)).1 (by linarith)) hk2
    rw [hs3, ← one_div_pow] at h4
    have hs : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hs1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hs3] at hκs
    generalize (1 / 2 : ℝ) ^ n = s at *
    have hz1 : ‖s⁻¹ • z‖ = ‖z‖ / s := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div]
    have h5 := hflat hs hs1 (by linarith)
    have hbz : (b, 0) + s • ((0, s⁻¹ • z) : ℂ × ℂ) = (b, z) := by simp [hs.ne']
    have hls : l ≤ 3 * s := by
      have h6 := h5.rayLength_le (p := (0, s⁻¹ • z)) (by rw [norm_zero]; linarith)
      rw [rayLength_zoomProfile _ _ hs, hbz, inv_mul_le_iff₀ hs, hz1] at h6
      have h7 : ‖z‖ / s ≤ 1 := div_le_one_of_le₀ hm1 hs.le
      have h8 : s * (1 / 100 + 101 / 100 * (‖z‖ / s)) ≤ s * 2 := by gcongr; linarith
      have h9 : μ ≤ μ * N := le_mul_of_one_le_right hμ.le (by linarith)
      linarith
    obtain ⟨q, hq, hq'⟩ := h₂ hL3 (by linarith) h5 h4 (z := s⁻¹ • z)
      (hz1.trans_le (div_le_one_of_le₀ hm1 hs.le)) (by
        rcases hn with (hn | hn) | hn
        · refine .inr (.inl ?_)
          rw [hz1, le_div_iff₀ hs]
          linarith
        · refine .inr (.inr ?_)
          rw [lt_div_iff₀ hη] at hn
          have h6 (t : ℝ) (ht : |t| < 1) : |k (b.im + s * t) - k b.im| ≤ ε * s := by
            have h7 : |b.im + s * t - b.im| ≤ s := by
              rw [add_sub_cancel_left, abs_mul, abs_of_pos hs]
              exact mul_le_of_le_one_right hs.le ht.le
            refine ((convex_ball b.im L).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
              (fun x _ => (hk.differentiable (by simp)).differentiableAt) (fun x hx => ?_)
              (mem_ball_self (by linarith)) (mem_ball.2 (by
                rw [Real.dist_eq]
                linarith))).trans (by gcongr; exact h7)
            rw [← iteratedDeriv_one]
            exact hkε x hx 1 le_rfl (by norm_num)
          have h7 : 12 * (ε * s) ≤ η * s := by
            rw [← mul_assoc]
            gcongr
            linarith
          refine (le_total 0 (k b.im)).imp (fun h0 t ht => ?_) fun h0 t ht => ?_
          · rw [abs_of_nonneg h0] at hn
            rw [zoomProfile, le_div_iff₀ hs]
            linarith [(abs_le.1 (h6 t ht)).1]
          · rw [abs_of_nonpos h0] at hn
            rw [zoomProfile, ← neg_div, le_div_iff₀ hs]
            linarith [(abs_le.1 (h6 t ht)).2]
        · left
          have h6 : s ^ 3 * κ ≤ (2 * (μ * N)) ^ 3 * κ := by gcongr; linarith
          exact h6.trans_eq (by linear_combination 8 * N ^ 3 * hμκ))
    refine ⟨(b, 0) + s • q, ?_, ?_⟩
    · rw [← hbz, mem_ball, dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le]
      have h6 : s * √(κ * l) ≤ 2 * √(s ^ 3 * κ) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h7 : s ^ 2 * (κ * l) ≤ s ^ 2 * (κ * (3 * s)) := by gcongr
        have h8 : 0 ≤ s ^ 3 * κ := by positivity
        linarith
      rw [mem_ball, lt_div_iff₀ (by positivity)] at hq
      rw [lt_div_iff₀ (by positivity), mul_right_comm]
      have h7 := mul_le_mul_of_nonneg_right h6 (dist_nonneg (x := q) (y := (0, s⁻¹ • z)))
      linarith
    · rw [norm_zoomSection_sq _ _ hs, norm_zoomSection_sq _ _ hs, ← mul_add, mul_left_comm,
        ← div_eq_inv_mul, one_le_div hs] at hq'
      have h6 : 0 ≤ (N ^ 3 + (1 + K₃)) *
        (‖α ((b, 0) + s • q)‖ ^ 2 + ‖β ((b, 0) + s • q)‖ ^ 2) := by positivity
      linarith
  · have h4 := h₃ (by linarith) (hflat one_pos le_rfl (by linarith)) hray.isSolutionOn
      (p := (0, z)) (by rw [norm_zero]; linarith) hz
    simp only [norm_zoomSection_sq _ _ one_pos, rayLength_zoomProfile _ _ one_pos, inv_one, one_mul,
      one_smul, Prod.mk_add_mk, add_zero, zero_add] at h4
    have h5 : 0 ≤ (N ^ 3 + 3 * K₂) * l := by positivity
    have h6 : l + K₃ * l = rayLength k (b, z) + K₃ * μ + (μ + K₃ * rayLength k (b, z)) := by ring
    have h7 : 0 ≤ μ + K₃ * rayLength k (b, z) := by positivity
    linarith

end SeibergWitten.FlatRay
