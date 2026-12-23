/-
Univalent functions are close to their linear parts, uniformly.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Univalent functions near the centre

A normalised univalent function on the unit disc omits a point at distance at most one, and a
square root of one minus its ratio to that point omits a disc.  So these functions are bounded
near the centre by one constant, and there they differ from the identity by a multiple of the
square of the variable.

## Main results

* `StableMappingClass.Moduli.exists_norm_sub_le_of_univalent`
-/

open Set Metric Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- A nowhere vanishing holomorphic function on a disc, equal to one at the centre, has a square
root equal to one there. -/
private theorem exists_sqrt {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    (hq0 : ∀ t ∈ ball (0 : ℂ) 1, q t ≠ 0) (h1 : q 0 = 1) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 1) ∧ s 0 = 1 ∧
      ∀ t ∈ ball (0 : ℂ) 1, s t ^ 2 = q t := by
  obtain ⟨F, hF0, hF⟩ := ((hq.deriv isOpen_ball).div hq hq0).isExactOn_ball.with_val_at 0 0
  have hd : ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt (fun t => q t * Complex.exp (-F t)) 0 t :=
      fun t ht => by
    refine (((hq.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt).mul
      ((hF t ht).neg.cexp)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp [hq0 t ht]
    ring
  have hc : ∀ t ∈ ball (0 : ℂ) 1, q t = Complex.exp (F t) := fun t ht => by
    have he : q t * Complex.exp (-F t) = q 0 * Complex.exp (-F 0) :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hd y hy).deriv) ht (mem_ball_self one_pos)
    rw [hF0, h1, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg,
      mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at he
    exact he
  refine ⟨fun t => Complex.exp (F t / 2), fun t ht =>
    ((hF t ht).div_const 2).cexp.differentiableAt.differentiableWithinAt, by simp [hF0],
    fun t ht => ?_⟩
  rw [hc t ht, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A normalised univalent function omits a point at distance at most one and is inverted on the
disc inside it. -/
private theorem exists_omitted {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hinj : InjOn g (ball 0 1)) (h0 : g 0 = 0) (h1 : deriv g 0 = 1) :
    ∃ w₀ : ℂ, w₀ ≠ 0 ∧ ‖w₀‖ ≤ 1 ∧ w₀ ∉ g '' ball 0 1 ∧
      ∃ k : ℂ → ℂ, ContinuousOn k (ball 0 ‖w₀‖) ∧
        ∀ w ∈ ball (0 : ℂ) ‖w₀‖, k w ∈ ball (0 : ℂ) 1 ∧ g (k w) = w := by
  obtain ⟨U, hU, hUdef⟩ : ∃ U : Set ℂ, IsOpen U ∧ U = g '' ball 0 1 := by
    refine ⟨_, ?_, rfl⟩
    have hA := (hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected
    refine hA.resolve_left ?_ _ subset_rfl isOpen_ball
    rintro ⟨w, hw⟩
    have : deriv g 0 = 0 := by
      rw [(eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) hw).deriv_eq, deriv_const]
    simp [h1] at this
  -- an inverse on a disc in the image, whose radius is at most one
  have inv : ∀ ρ, ball (0 : ℂ) ρ ⊆ U → ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 ρ) ∧
      ∀ w ∈ ball (0 : ℂ) ρ, k w ∈ ball (0 : ℂ) 1 ∧ g (k w) = w := by
    intro ρ hρ
    let k := Function.invFunOn g (ball 0 1)
    have hk : ∀ w ∈ ball (0 : ℂ) ρ, k w ∈ ball (0 : ℂ) 1 ∧ g (k w) = w := fun w hw =>
      ⟨Function.invFunOn_mem (hUdef.subset (hρ hw)), Function.invFunOn_eq (hUdef.subset (hρ hw))⟩
    refine ⟨k, fun w hw => ?_, hk⟩
    obtain ⟨hkw, hgk⟩ := hk w hw
    have hd : HasDerivAt g (deriv g (k w)) (k w) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hkw)).hasDerivAt
    refine (hd.of_local_left_inverse ?_ (deriv_ne_zero_of_injOn isOpen_ball hg hinj hkw) ?_
      ).differentiableAt.differentiableWithinAt
    · refine ContinuousOn.continuousAt (s := ball (0 : ℂ) ρ) ?_ (isOpen_ball.mem_nhds hw)
      intro v hv
      refine continuousWithinAt_iff_continuousAt (isOpen_ball.mem_nhds hv) |>.2 ?_
      rw [ContinuousAt]
      intro s hs
      have hopen : g '' (ball 0 1 ∩ interior s) ∈ 𝓝 v := by
        refine IsOpen.mem_nhds ?_ ⟨k v, ⟨(hk v hv).1, mem_interior_iff_mem_nhds.2 hs⟩, (hk v hv).2⟩
        refine ((hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left ?_ _ inter_subset_left
          (isOpen_ball.inter isOpen_interior)
        rintro ⟨c, hc⟩
        exact absurd (hinj (mem_ball_self one_pos) (x₂ := (1 / 2 : ℂ))
          (by norm_num) ((hc 0 (mem_ball_self one_pos)).trans (hc _ (by norm_num)).symm))
          (by norm_num)
      refine Filter.mem_map.2 ?_
      filter_upwards [hopen, isOpen_ball.mem_nhds hv] with y ⟨x, hx, hxy⟩ hy
      change k y ∈ s
      rw [show k y = x from hinj (hk y hy).1 hx.1 ((hk y hy).2.trans hxy.symm)]
      exact interior_subset hx.2
    · exact (isOpen_ball.eventually_mem hw).mono fun v hv => (hk v hv).2
  have hle : ∀ ρ, 0 < ρ → ball (0 : ℂ) ρ ⊆ U → ρ ≤ 1 := fun ρ hρ hsub => by
    obtain ⟨k, hkd, hk⟩ := inv ρ hsub
    have hk0 : k 0 = 0 := hinj (hk 0 (mem_ball_self hρ)).1 (mem_ball_self one_pos)
      ((hk 0 (mem_ball_self hρ)).2.trans h0.symm)
    have hb := Complex.norm_deriv_le_div_of_mapsTo_ball hkd (R₂ := 1) (fun w hw => by
      rw [hk0]; exact ball_subset_closedBall (hk w hw).1) hρ
    have hd0 := hkd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hcomp : deriv (g ∘ k) 0 = 1 := by
      rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ))
        (fun w hw => (hk w hw).2) : g ∘ k =ᶠ[𝓝 0] id).deriv_eq]
      simp
    rw [deriv_comp 0 (by rw [hk0]; exact hg.differentiableAt (ball_mem_nhds 0 one_pos)) hd0, hk0,
      h1, one_mul] at hcomp
    rw [hcomp, norm_one, le_div_iff₀ hρ, one_mul] at hb
    exact hb
  have hne : (Uᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    linarith [hle 2 two_pos (h ▸ subset_univ _)]
  obtain ⟨w₀, hw₀, hdist⟩ := hU.isClosed_compl.exists_infDist_eq_dist hne 0
  have h0U : (0 : ℂ) ∈ U := hUdef ▸ ⟨0, mem_ball_self one_pos, h0⟩
  have hw₀0 : w₀ ≠ 0 := fun h => hw₀ (h ▸ h0U)
  have hsub : ball (0 : ℂ) ‖w₀‖ ⊆ U := fun w hw => by
    by_contra hwU
    have h := infDist_le_dist_of_mem (x := (0 : ℂ)) (show w ∈ Uᶜ from hwU)
    rw [hdist, dist_zero_left, dist_zero_left] at h
    exact (mem_ball_zero_iff.1 hw).not_ge h
  obtain ⟨k, hkd, hk⟩ := inv _ hsub
  exact ⟨w₀, hw₀0, hle _ (norm_pos_iff.2 hw₀0) hsub, hUdef ▸ hw₀, k,
    hkd.continuousOn, hk⟩

/-- **Normalised univalent functions are uniformly close to the identity near the centre.** -/
theorem exists_norm_sub_le_of_univalent :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) →
      g 0 = 0 → deriv g 0 = 1 → ∀ t ∈ ball (0 : ℂ) (1 / 16), ‖g t - t‖ ≤ K * ‖t‖ ^ 2 := by
  refine ⟨7000, by norm_num, fun g hg hinj h0 h1 => ?_⟩
  obtain ⟨w₀, hw0, hw1, hwim, k, hkc, hk⟩ := exists_omitted hg hinj h0 h1
  have hqd : DifferentiableOn ℂ (fun t => 1 - g t / w₀) (ball 0 1) :=
    (hg.div_const w₀).const_sub 1
  obtain ⟨s, hs, hs0, hsq⟩ := exists_sqrt hqd (fun t ht h => hwim ⟨t, ht, by
    field_simp at h
    linear_combination -h⟩) (by simp [h0])
  -- the square root omits a disc about minus one
  have homit : ∀ t ∈ ball (0 : ℂ) 1, (2 / 5 : ℝ) ≤ ‖s t + 1‖ := by
    intro t ht
    by_contra hlt
    rw [not_le] at hlt
    have hin : ∀ v ∈ ball (1 : ℂ) (2 / 5), w₀ * (1 - v ^ 2) ∈ ball (0 : ℂ) ‖w₀‖ := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      rw [mem_ball_zero_iff, norm_mul, show (1 : ℂ) - v ^ 2 = -(v - 1) * (v - 1 + 2) by ring,
        norm_mul, norm_neg]
      have h2 : ‖v - 1 + 2‖ ≤ ‖v - 1‖ + 2 := by
        simpa using norm_add_le (v - 1) (2 : ℂ)
      have h0' : 0 < ‖w₀‖ := norm_pos_iff.2 hw0
      have : ‖v - 1‖ * ‖v - 1 + 2‖ < 1 := by nlinarith [norm_nonneg (v - 1)]
      nlinarith
    have hkv : ∀ v ∈ ball (1 : ℂ) (2 / 5), s (k (w₀ * (1 - v ^ 2))) ^ 2 = v ^ 2 := fun v hv => by
      obtain ⟨h1', h2'⟩ := hk _ (hin v hv)
      rw [hsq _ h1', h2', mul_div_cancel_left₀ _ hw0]
      ring
    have hk0 : k 0 = 0 := by
      obtain ⟨ha, hb⟩ := hk 0 (mem_ball_self (norm_pos_iff.2 hw0))
      exact hinj ha (mem_ball_self one_pos) (hb.trans h0.symm)
    have hv0 : ∀ v ∈ ball (1 : ℂ) (2 / 5), v ≠ 0 := fun v hv h => by
      rw [h, mem_ball, dist_zero_left, norm_one] at hv
      norm_num at hv
    have heq : EqOn (fun v => s (k (w₀ * (1 - v ^ 2)))) id (ball (1 : ℂ) (2 / 5)) :=
      (convex_ball (1 : ℂ) (2 / 5)).isPreconnected.eq_of_sq_eq
        (f := fun v => s (k (w₀ * (1 - v ^ 2)))) (g := id)
        (hs.continuousOn.comp (hkc.comp (by fun_prop) hin) fun v hv => (hk _ (hin v hv)).1)
        continuousOn_id (fun v hv => hkv v hv) (fun {v} hv => hv0 v hv)
        (mem_ball_self (by norm_num)) (by simp [hk0, hs0])
    have hv : -s t ∈ ball (1 : ℂ) (2 / 5) := by
      rw [mem_ball, dist_eq_norm, ← norm_neg]
      rwa [show -(-s t - 1) = s t + 1 by ring]
    have hgt : g t = w₀ * (1 - (-s t) ^ 2) := by
      rw [neg_sq, hsq t ht]
      field_simp
      ring
    obtain ⟨hk1, hk2⟩ := hk _ (hin _ hv)
    have : k (w₀ * (1 - (-s t) ^ 2)) = t := hinj hk1 ht (hk2.trans hgt.symm)
    have h3 : s t = -s t := (congrArg s this).symm.trans (heq hv)
    exact hv0 _ hv (by linear_combination (-1 / 2 : ℂ) * h3)
  -- hence it is bounded near the centre, and so is the function
  have hm : DifferentiableOn ℂ (fun t => (s t + 1)⁻¹) (ball 0 1) :=
    (hs.add_const 1).inv fun t ht h => by
      have := homit t ht
      rw [h, norm_zero] at this
      norm_num at this
  have hbound : ∀ t ∈ ball (0 : ℂ) (1 / 16), ‖g t‖ ≤ 27 := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    have hmaps : MapsTo (fun t => (s t + 1)⁻¹) (ball 0 1) (closedBall (((s 0 + 1))⁻¹) 3) :=
      fun u hu => by
        have := homit u hu
        rw [mem_closedBall, dist_eq_norm, hs0]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_inv, norm_inv, show ‖((1 : ℂ) + 1)‖ = 2 by norm_num]
        have h5 : ‖s u + 1‖⁻¹ ≤ (2 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        norm_num at h5 ⊢
        linarith
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hm hmaps
      (show t ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; linarith)
    rw [dist_eq_norm, dist_zero_right, hs0, div_one] at h
    have h4 : (1 / 4 : ℝ) ≤ ‖(s t + 1)⁻¹‖ := by
      have h6 := norm_sub_norm_le ((1 : ℂ) + 1)⁻¹ (s t + 1)⁻¹
      rw [norm_sub_rev, show ‖((1 : ℂ) + 1)⁻¹‖ = 1 / 2 by norm_num] at h6
      linarith
    have h7 : ‖s t + 1‖ ≤ 4 := by
      rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 fun h0' => by
        have := homit t (mem_ball_zero_iff.2 (by linarith))
        rw [h0', norm_zero] at this
        norm_num at this)] at h4
      linarith
    have h8 : ‖s t‖ ≤ 5 := by
      have := norm_sub_le (s t + 1) 1
      rw [add_sub_cancel_right, norm_one] at this
      linarith
    have hq := hsq t (mem_ball_zero_iff.2 (by linarith))
    have : g t = w₀ * (1 - s t ^ 2) := by
      rw [hq]
      field_simp
      ring
    rw [this, norm_mul]
    have h9 : ‖1 - s t ^ 2‖ ≤ 26 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      nlinarith [norm_nonneg (s t)]
    nlinarith [norm_nonneg w₀, norm_nonneg (1 - s t ^ 2)]
  intro t ht
  -- the slope at the centre is bounded, hence close to one
  set u := dslope g 0
  have hu : DifferentiableOn ℂ u (ball 0 (1 / 16)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 (by norm_num))).2
      (hg.mono (ball_subset_ball (by norm_num)))
  have hu1 : u 0 = 1 := by rw [show u 0 = deriv g 0 from dslope_same g 0, h1]
  have hub : ∀ v ∈ ball (0 : ℂ) (1 / 16), ‖u v‖ ≤ 432 := fun v hv => by
    have := Complex.norm_dslope_le_div_of_mapsTo_ball (hg.mono (ball_subset_ball (by norm_num)))
      (R₂ := 27) (fun x hx => by
        rw [h0, mem_closedBall_zero_iff]; exact hbound x hx) hv
    norm_num at this ⊢
    exact this
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hu (R₂ := 434) (fun v hv => by
    rw [hu1, mem_closedBall, dist_eq_norm]
    have := norm_sub_le (u v) 1
    rw [norm_one] at this
    linarith [hub v hv]) ht
  rw [hu1, dist_eq_norm, dist_zero_right] at h
  have hgt : g t - t = t * (u t - 1) := by
    have := sub_smul_dslope g 0 t
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    rw [mul_sub, mul_one, this]
  rw [hgt, norm_mul]
  calc ‖t‖ * ‖u t - 1‖ ≤ ‖t‖ * (434 / (1 / 16) * ‖t‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg t)
    _ ≤ 7000 * ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]

end StableMappingClass.Moduli
