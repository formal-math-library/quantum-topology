/-
The solutions along a line of zeros are near the vacuum away from the zeros.
-/
import Canon.Lemmas.Analysis.LaplacianBarrier
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearbyEquation
import Canon.Lemmas.SeibergWitten.ZeroLine.Potential
import Canon.Lemmas.SeibergWitten.ZeroLine.PotentialBounds

/-!
# Solutions near the vacuum

Consider the solution on the plane for a perturbation with the component `c` along a line of zeros
and `2 i m z̄` across it. Where the perturbation is large and the part `α` of the spinor has no zero
nearby the solution is near the vacuum: the spinor for which the difference `|α|² - |β|²` is `c`
and `|α β|` is `|m z|`.

In units of the local length the potential is bounded on large discs and nearly solves an equation
with constant coefficients. So it is nearly constant.

## Main result

* `SeibergWitten.ZeroLine.exists_norm_sub_vacuum_le`
-/

open Complex Filter InnerProductSpace Laplacian Metric Set Topology
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c : ℝ} {m z : ℂ} {g : ℂ → ℝ}

/-- The potential on a disc in units of the local length. -/
private theorem exp_bounds (hκ : 0 < κ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (h1 : 8 * δ ^ 2 ≤ κ)
    (h2 : 8 * δ * R ≤ 1) (hm : m ≠ 0) (hmδ : ‖m‖ ≤ δ) (h : IsPotential κ c m g)
    (hs : c ^ 2 + 4 * (‖m‖ * ‖z‖) ^ 2 = 1) (hc : 0 < c → 1 ≤ δ * ‖z‖) {t : ℝ} (hc1 : c < 1)
    (ht : t * (1 - c) = 2 * ‖m‖ ^ 2) {w : ℂ} (hw : ‖w - z‖ ≤ R) :
    Real.exp (2 * g w) ≤ 96 * t ∧ t ≤ 12 * Real.exp (2 * g w) ∧
      |‖w‖ ^ 2 * t - (1 + c) / 2| ≤ 8 * δ * R := by
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hr0 := norm_nonneg z
  have hX := abs_le.1 ((abs_norm_sub_norm_le w z).trans hw)
  have hE := Real.exp_pos (2 * g w)
  have ht0 : 0 < t := pos_of_mul_pos_left (ht ▸ by positivity) (sub_pos.2 hc1).le
  have hμr : ‖m‖ * ‖z‖ ≤ 1 / 2 := le_of_sq_le_sq (by linarith [sq_nonneg c]) one_half_pos.le
  have hμR : ‖m‖ * R ≤ 1 / 8 := by linarith [mul_le_mul_of_nonneg_right hmδ hR.le]
  have hc2 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith [sq_nonneg (‖m‖ * ‖z‖)])
  have htr : t * ‖z‖ ^ 2 = (1 + c) / 2 := by
    refine mul_right_cancel₀ (sub_pos.2 hc1).ne' ?_
    linear_combination ‖z‖ ^ 2 * ht + hs / 2
  have hl : 2 * ‖m‖ ^ 2 ≤ κ * 1 ^ 3 := by
    linarith [pow_le_pow_left₀ hμ.le hmδ 2, sq_nonneg δ]
  have hG : growth 1 m w ≤ 5 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have h3 : ‖m‖ * ‖w‖ ≤ 5 / 8 := by linarith [mul_le_mul_of_nonneg_left hX.2 hμ.le]
    have h4 : (‖m‖ * ‖w‖) ^ 2 ≤ (5 / 8) ^ 2 := by gcongr
    rw [growth_sq, ← mul_pow]
    linarith
  have hU1 : Real.exp (2 * g w) * ‖w‖ ^ 2 ≤ 5 := by
    have h3 := h.exp_le hκ hm one_pos hc2 hl w
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 ≤ Real.exp (2 * g w) * (4 * κ * 1)⁻¹ := by positivity
    linarith
  have hU2 : ‖m‖ ^ 2 ≤ 5 / 2 * Real.exp (2 * g w) := by
    have h3 := h.norm_betaSection_sq_le hκ hm one_pos hc2 hl w
    rw [(norm_sections_sq m g w).2, ← div_eq_mul_inv, div_le_iff₀ hE] at h3
    linarith [mul_le_mul_of_nonneg_right hG hE.le]
  have habs : |‖w‖ ^ 2 * t - (1 + c) / 2| ≤ R * (2 * ‖z‖ + R) * t := by
    have h3 : ‖w‖ ^ 2 * t - (1 + c) / 2 = (‖w‖ - ‖z‖) * (‖w‖ + ‖z‖) * t := by
      rw [← htr]
      ring
    rw [h3, abs_mul, abs_mul, abs_of_pos ht0]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (abs_le.2 hX) ?_ (abs_nonneg _) hR.le) ht0.le
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hcl := (abs_le.1 hc2).1
  rcases le_or_gt (-(1 / 2)) c with hcc | hcc
  · have hδr : 2 / 5 ≤ δ * ‖z‖ := by
      rcases lt_or_ge 0 c with h3 | h3
      · linarith [hc h3]
      · by_contra! h4
        have h5 : (‖m‖ * ‖z‖) ^ 2 ≤ (2 / 5) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hmδ hr0).trans h4.le) 2
        have h6 : c ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' hcc (by linarith)
        linarith
    have hRr : R ≤ 5 / 16 * ‖z‖ := le_of_mul_le_mul_left (by linarith) hδ
    have hr : 0 < ‖z‖ := by linarith
    have hr2 : 0 < ‖z‖ ^ 2 := by positivity
    refine ⟨?_, ?_, habs.trans ?_⟩
    · have h3 : (11 / 16 * ‖z‖) ^ 2 ≤ ‖w‖ ^ 2 := by gcongr; linarith
      refine le_of_mul_le_mul_right ?_ hr2
      linarith [mul_le_mul_of_nonneg_left h3 hE.le]
    · rcases le_or_gt c (1 / 2) with h3 | h3
      · linarith [mul_le_mul_of_nonneg_left h3 ht0.le]
      · have h4 := h.le_exp hκ hm (by linarith) w
        have h5 : 4 / (κ * c) ≤ ‖z‖ ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h6 : 1 ≤ (δ * ‖z‖) ^ 2 := one_le_pow₀ (hc (by linarith))
          have h7 := mul_le_mul h1 h3.le (by norm_num) hκ.le
          linarith [mul_le_mul_of_nonneg_left h7 hr2.le]
        have h6 : ‖w‖ ^ 2 ≤ (21 / 16 * ‖z‖) ^ 2 := by gcongr; linarith
        have h7 := le_growth c m w
        rw [div_le_iff₀ (by positivity)] at h4
        refine le_of_mul_le_mul_right ?_ hr2
        linarith [mul_le_mul_of_nonneg_left (add_le_add h5 h6) hE.le]
    · have h3 : t * ‖z‖ ≤ 5 / 2 * δ := by
        have h4 := mul_le_mul_of_nonneg_left hδr (mul_nonneg ht0.le hr0)
        have h5 := mul_le_mul_of_nonneg_left (htr.trans_le (by linarith : (1 + c) / 2 ≤ 1)) hδ.le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hR.le
      have h5 := mul_le_mul_of_nonneg_left hRr (mul_nonneg hR.le ht0.le)
      have h6 := mul_pos hδ hR
      linarith
  · refine ⟨?_, ?_, habs.trans ?_⟩
    · have h3 := h.neg_le_norm_betaSection_sq hκ hm (by linarith) w
      rw [(norm_sections_sq m g w).2, ← div_eq_mul_inv, le_div_iff₀ hE] at h3
      have h4 := mul_le_mul_of_nonneg_right hcc.le hE.le
      have h5 := mul_le_mul_of_nonneg_left hcl ht0.le
      linarith
    · have h5 := mul_le_mul_of_nonneg_left hcc.le ht0.le
      linarith
    · have h3 : t ≤ 4 / 3 * ‖m‖ ^ 2 := by
        have h5 := mul_le_mul_of_nonneg_left hcc.le ht0.le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ R * (2 * ‖z‖ + R))
      have h5 := mul_le_mul_of_nonneg_left hμr (mul_nonneg hR.le hμ.le)
      have h6 := mul_le_mul_of_nonneg_left hμR (mul_nonneg hR.le hμ.le)
      have h7 := mul_le_mul_of_nonneg_left hmδ hR.le
      linarith [mul_pos hδ hR]

/-- The right side of the equation for the potential, near the vacuum. -/
private theorem mul_le_charge {a b x u η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x - a| ≤ η) (hu0 : 0 < u) (hu : Real.exp (2 * u) ≤ 96) :
    u / 48 ≤ x * Real.exp (2 * u) - b * Real.exp (-(2 * u)) - (a - b) + 96 * η ∧
      u / 48 ≤ b * Real.exp (2 * u) - x * Real.exp (-(2 * u)) + (a - b) + 96 * η := by
  have hE := Real.exp_pos (2 * u)
  have h1 := Real.add_one_le_exp (2 * u)
  have h2 : u / 48 ≤ 1 - Real.exp (-(2 * u)) := by
    have h3 := mul_le_mul (inv_anti₀ hE hu) (le_sub_iff_add_le.2 h1) (by linarith) (inv_pos.2 hE).le
    rw [mul_sub, inv_mul_cancel₀ hE.ne', mul_one, ← Real.exp_neg] at h3
    linarith
  have h3 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 96) : |(x - a) * t| ≤ 96 * η := by
    rw [abs_mul, abs_of_nonneg ht, mul_comm]
    exact mul_le_mul ht1 hx (abs_nonneg _) (by norm_num)
  have h4 := abs_le.1 (h3 hE.le hu)
  have h5 := abs_le.1 (h3 (Real.exp_pos (-(2 * u))).le (by linarith))
  have h6 : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
  have h7 := mul_nonneg ha hu0.le
  have h8 := mul_nonneg hb hu0.le
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Solutions near the vacuum**, in units of the local length. -/
private theorem exists_near (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → ‖m‖ ≤ δ → IsPotential κ c m g → ∀ z,
      c ^ 2 + 4 * (‖m‖ * ‖z‖) ^ 2 = 1 → (0 < c → 1 ≤ δ * ‖z‖) → c < 1 ∧
        |g z - Real.log (2 * ‖m‖ ^ 2 / (1 - c)) / 2| ≤ ε ∧ ‖fderiv ℝ g z‖ ≤ ε := by
  obtain ⟨p, C, hp, hC, hcomp⟩ := LaplacianDecay.exists_le_of_barrier ℂ (1 + 48 / κ)
  set ε' : ℝ := min (1 / 4) (ε / (3 + 3 * κ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨R, hRC, hR⟩ : ∃ R : ℝ, C * (48 * Real.exp (-(p * R))) ≤ ε' / 2 ∧ 0 < R := by
    have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hp)).const_mul 48).const_mul C
    rw [mul_zero, mul_zero] at h1
    exact ((h1.eventually_le_const (half_pos hε0)).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, hδ, hδ1, h1, h2, h3, h4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 8 * δ ^ 2 ≤ κ ∧
      8 * δ * (R + 1) ≤ 1 ∧ C * (κ * (96 * (8 * δ * (R + 1)))) ≤ ε' / 2 ∧
        96 * (8 * δ * (R + 1)) ≤ ε' := by
    have h1 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ ≤ b :=
      ((hf.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds).eventually_le_const hb
    exact (eventually_mem_nhdsWithin.and ((h1 (by fun_prop) rfl one_pos).and
      ((h1 (by fun_prop) (by simp) hκ).and ((h1 (by fun_prop) (by simp) one_pos).and
        ((h1 (by fun_prop) (by simp) (half_pos hε0)).and
          (h1 (by fun_prop) (by simp) hε0)))))).exists
  refine ⟨δ, hδ, hδ1, fun {c m g} hm hmδ h z hs hc => ?_⟩
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hc1 : c < 1 := by
    by_contra! h5
    have h6 : 0 < ‖z‖ := pos_of_mul_pos_right (one_pos.trans_le (hc (one_pos.trans_le h5))) hδ.le
    have h7 : 0 < (‖m‖ * ‖z‖) ^ 2 := by positivity
    nlinarith
  set t := 2 * ‖m‖ ^ 2 / (1 - c) with ht
  have htc : t * (1 - c) = 2 * ‖m‖ ^ 2 := div_mul_cancel₀ _ (sub_pos.2 hc1).ne'
  have ht0 : 0 < t := div_pos (by positivity) (sub_pos.2 hc1)
  set l := Real.log t / 2 with hl
  set η := 8 * δ * (R + 1) with hη
  have hη0 : 0 ≤ η := by positivity
  have h2g : ContDiff ℝ 2 g := contDiff_infty.1 h.contDiff 2
  have hexp (x : ℂ) : Real.exp (2 * g x) = t * Real.exp (2 * (g x - l)) := by
    have h5 : 2 * g x = Real.log t + 2 * (g x - l) := by
      rw [hl]
      ring
    rw [h5, Real.exp_add, Real.exp_log ht0]
  have hmt : ‖m‖ ^ 2 = t * ((1 - c) / 2) := by linarith
  -- the equation for the difference to the vacuum
  have hx (x : ℂ) (hx : ‖x - z‖ ≤ R + 1) :
      (Real.exp (2 * (g x - l)) ≤ 96 ∧ Real.exp (2 * -(g x - l)) ≤ 96) ∧
        |‖x‖ ^ 2 * t - (1 + c) / 2| ≤ η ∧
          Δ g x = κ * (‖x‖ ^ 2 * t * Real.exp (2 * (g x - l)) -
            (1 - c) / 2 * Real.exp (-(2 * (g x - l))) - ((1 + c) / 2 - (1 - c) / 2)) := by
    obtain ⟨h5, h6, h7⟩ := exp_bounds hκ (by linarith) hδ h1 h2 hm hmδ h hs hc hc1 htc hx
    rw [hexp] at h5 h6
    have h8 := Real.exp_pos (2 * (g x - l))
    refine ⟨⟨?_, ?_⟩, h7, ?_⟩
    · exact le_of_mul_le_mul_left (h5.trans_eq (mul_comm _ _)) ht0
    · rw [mul_neg, Real.exp_neg, inv_le_comm₀ h8 (by norm_num)]
      refine le_of_mul_le_mul_left ?_ ht0
      linarith
    · rw [h.laplacian_eq, Real.exp_neg (2 * g x), hexp, hmt, Real.exp_neg]
      field_simp
      ring
  have hu : ContDiff ℝ 2 fun x => g x - l := h2g.sub contDiff_const
  have hΔ (x : ℂ) : Δ (fun x => g x - l) x = Δ g x :=
    (h2g.contDiffAt.laplacian_sub contDiffAt_const).trans (by
      rw [congrFun laplacian_const x, Pi.zero_apply, sub_zero])
  have hab : (1 + c) / 2 + (1 - c) / 2 = 1 := by ring
  have hca : 0 ≤ (1 + c) / 2 := by nlinarith [sq_nonneg (‖m‖ * ‖z‖)]
  have hcb : 0 ≤ (1 - c) / 2 := by linarith
  -- the potential is nearly constant
  have hnear (w : ℂ) (hw : ‖w - z‖ ≤ 1) : |g w - l| ≤ ε' := by
    have hxw (x : ℂ) (h5 : x ∈ closedBall w R) : ‖x - z‖ ≤ R + 1 := by
      rw [← sub_add_sub_cancel x w z]
      exact (norm_add_le _ _).trans (add_le_add (mem_closedBall_iff_norm.1 h5) hw)
    have hb : ∀ x : ℂ, 1 ≤ 1 + 48 / κ ∧ 1 + 48 / κ ≤ 1 + 48 / κ ∧
        ‖fderiv ℝ (fun _ : ℂ => 1 + 48 / κ) x‖ ≤ 1 + 48 / κ := fun x => by
      have h5 : 0 < 48 / κ := by positivity
      rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact ⟨by linarith, le_rfl, by linarith⟩
    have hk : ∀ x : ℂ, 0 ≤ κ / 48 ∧ 1 ≤ κ / 48 * (1 + 48 / κ) - Δ (fun _ : ℂ => 1 + 48 / κ) x :=
      fun x => by
        have h5 : κ / 48 * (1 + 48 / κ) = κ / 48 + 1 := by field_simp
        rw [congrFun laplacian_const x, Pi.zero_apply, sub_zero, h5]
        exact ⟨by positivity, by linarith [div_pos hκ (by norm_num : (0 : ℝ) < 48)]⟩
    have hε2 : C * (κ * (96 * η) + 48 * Real.exp (-(p * R))) ≤ ε' := by
      rw [mul_add]
      linarith
    have hM {x : ℝ} (h5 : Real.exp (2 * x) ≤ 96) : x ≤ 48 := by
      linarith [Real.add_one_le_exp (2 * x)]
    refine abs_le'.2 ⟨(hcomp contDiff_const hb hk hR (by norm_num) (by positivity)
      (u := fun x => g x - l) (fun x h5 => ⟨hu.contDiffAt, hM (hx x (hxw x h5)).1.1⟩)
      fun x h5 h6 => ?_).trans hε2, (hcomp contDiff_const hb hk hR (by norm_num) (by positivity)
      (u := fun x => -(g x - l)) (fun x h5 => ⟨hu.neg.contDiffAt, hM (hx x (hxw x h5)).1.2⟩)
      fun x h5 h6 => ?_).trans hε2⟩
    · obtain ⟨h7, h8, h9⟩ := hx x (hxw x (ball_subset_closedBall h5))
      rw [hΔ, h9]
      have h10 := mul_le_mul_of_nonneg_left (mul_le_charge hca hcb hab h8 h6 h7.1).1 hκ.le
      linarith
    · obtain ⟨h7, h8, h9⟩ := hx x (hxw x (ball_subset_closedBall h5))
      have h11 : Δ (fun x => -(g x - l)) x = -Δ g x := by
        rw [← hΔ]
        exact congrFun laplacian_neg x
      have h10 := mul_le_mul_of_nonneg_left (mul_le_charge hca hcb hab h8 h6 h7.2).2 hκ.le
      rw [h11, h9]
      rw [mul_neg, neg_neg] at h10
      linarith
  have hε3 : (3 + 3 * κ) * ε' ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hκε := mul_pos hκ hε0
  have hε4 : ε' ≤ ε := by linarith
  refine ⟨hc1, (hnear z (by simp)).trans hε4, ?_⟩
  have hgrad := LaplacianDecay.norm_fderiv_le_of_contDiffOn (f := fun x => g x - l) (x := z)
    (M := ε') (N := κ * (5 * ε')) one_pos isOpen_univ (subset_univ _) hu.contDiffOn
    (fun x h5 => hnear x (mem_closedBall_iff_norm.1 h5)) fun x h5 => ?_
  · rw [fderiv_sub_const, finrank_real_complex] at hgrad
    refine hgrad.trans ?_
    push_cast
    linarith
  · have h6 := hnear x (mem_closedBall_iff_norm.1 h5)
    obtain ⟨h7, h8, h9⟩ := hx x (by linarith [mem_closedBall_iff_norm.1 h5])
    have h10 : |2 * (g x - l)| ≤ 2 * ε' := by
      rw [abs_mul, abs_two]
      linarith
    have h11 : 2 * ε' ≤ 1 := by linarith [min_le_left (1 / 4) (ε / (3 + 3 * κ))]
    have h12 := Real.abs_exp_sub_one_le (h10.trans h11)
    have h13 := Real.abs_exp_sub_one_le ((abs_neg (2 * (g x - l))).trans_le (h10.trans h11))
    rw [abs_neg] at h13
    have h14 (A E E' : ℝ) : A * E - (1 - c) / 2 * E' - ((1 + c) / 2 - (1 - c) / 2) =
        (A - (1 + c) / 2) * E + (1 + c) / 2 * (E - 1) - (1 - c) / 2 * (E' - 1) := by
      ring
    rw [hΔ, h9, norm_mul, Real.norm_of_nonneg hκ.le, h14, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _)
      _).trans ?_)) hκ.le
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hca, abs_of_nonneg hcb,
      abs_of_pos (Real.exp_pos (2 * (g x - l)))]
    have h15 := mul_le_mul h8 h7.1 (Real.exp_pos _).le hη0
    have h16 := mul_le_mul_of_nonneg_left (h12.trans (mul_le_mul_of_nonneg_left h10 two_pos.le)) hca
    have h17 := mul_le_mul_of_nonneg_left (h13.trans (mul_le_mul_of_nonneg_left h10 two_pos.le)) hcb
    linarith

/-- **The solutions on the planes are near the vacuum** away from the zero of `α`. -/
theorem exists_norm_sub_vacuum_le (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, ∀ {c : ℝ} {m : ℂ}
    {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      L * ‖m‖ ^ (2 / 3 : ℝ) ≤ |c| + ‖m‖ * ‖z‖ → (0 < c → L ≤ (c + ‖m‖ * ‖z‖) * ‖z‖ ^ 2) →
        let s := √(c ^ 2 + 4 * ‖m * z‖ ^ 2)
        ‖profileSection g z * ‖z‖ - z * √((s + c) / 2)‖ ≤ ε * √s * ‖z‖ ∧
          ‖betaSection m g z * ‖m‖ - m * √((s - c) / 2)‖ ≤ ε * √s * ‖m‖ ∧
            ‖realConnection g z‖ ≤ ε * √s := by
  have hε1 : 0 < min 1 (ε / 2) := by positivity
  obtain ⟨δ, hδ, hδ1, H⟩ := exists_near hκ hε1
  refine ⟨2 / δ ^ 2, fun {c m g} hm h z h1 h2 => ?_⟩
  intro s
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hs2 : s ^ 2 = c ^ 2 + 4 * (‖m‖ * ‖z‖) ^ 2 := by
    rw [← norm_mul]
    exact Real.sq_sqrt (by positivity)
  have hcs : |c| ≤ s := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hμs : ‖m‖ * ‖z‖ ≤ s := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hs2]
    nlinarith [sq_nonneg c, sq_nonneg (‖m‖ * ‖z‖)]
  have h3 : 2 / δ ^ 2 * ‖m‖ ^ (2 / 3 : ℝ) ≤ 2 * s := by linarith
  have hs0 : 0 < s := by
    have h4 : 0 < 2 / δ ^ 2 * ‖m‖ ^ (2 / 3 : ℝ) := by positivity
    linarith
  -- units in which `s` is one
  have hρ : 0 < (√s)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs0)
  set ρ := (√s)⁻¹ with hρdef
  have hρs : ρ ^ 2 * s = 1 := by
    rw [hρdef, inv_pow, Real.sq_sqrt hs0.le, inv_mul_cancel₀ hs0.ne']
  have hmρ : ‖(ρ ^ 3 * m : ℂ)‖ = ρ ^ 3 * ‖m‖ := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ.le]
  have hzρ : ‖(√s * z : ℂ)‖ = √s * ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hρ4 : (ρ ^ 3 * ‖m‖ * (√s * ‖z‖)) ^ 2 = (ρ ^ 2) ^ 2 * (‖m‖ * ‖z‖) ^ 2 := by
    have h4 : ρ * √s = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hs0).ne'
    linear_combination (ρ ^ 2) ^ 2 * (‖m‖ * ‖z‖) ^ 2 * (ρ * √s + 1) * h4
  have hm' : ‖(ρ ^ 3 * m : ℂ)‖ ≤ δ := by
    have h4 : (2 / δ ^ 2 * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 ≤ (2 * s) ^ 3 := by gcongr
    have h5 : (‖m‖ ^ (2 / 3 : ℝ)) ^ 3 = ‖m‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
      norm_num
    rw [mul_pow, h5] at h4
    rw [hmρ]
    refine le_of_sq_le_sq ?_ hδ.le
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
    have h6 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (sq_nonneg ρ) 3)
    have h7 : (ρ ^ 2) ^ 3 * ((2 * s) ^ 3 * (δ ^ 2) ^ 3) = 8 * (δ ^ 2) ^ 3 := by
      linear_combination 8 * (δ ^ 2) ^ 3 * ((ρ ^ 2 * s) ^ 2 + ρ ^ 2 * s + 1) * hρs
    have h8 : (δ ^ 2) ^ 3 ≤ δ ^ 2 :=
      pow_le_of_le_one (sq_nonneg δ) (pow_le_one₀ hδ.le hδ1) three_ne_zero
    linarith
  have hz' : 0 < ρ ^ 2 * c → 1 ≤ δ * ‖(√s * z : ℂ)‖ := fun h4 => by
    have h5 := h2 (pos_of_mul_pos_right h4 (sq_nonneg ρ))
    rw [hzρ, ← one_le_sq_iff₀ (by positivity), mul_pow, mul_pow, Real.sq_sqrt hs0.le]
    rw [div_le_iff₀ (by positivity)] at h5
    have h6 := mul_le_mul_of_nonneg_right (add_le_add ((le_abs_self c).trans hcs) hμs)
      (mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg δ))
    linarith
  obtain ⟨h4, h5, h6⟩ := H (mul_ne_zero (pow_ne_zero 3 (ofReal_ne_zero.2 hρ.ne')) hm) hm'
    (h.scale hρ) (√s * z) (by
      rw [hmρ, hzρ, hρ4]
      linear_combination (ρ ^ 2 * s + 1) * hρs - (ρ ^ 2) ^ 2 * hs2) hz'
  clear_value s
  -- the vacuum
  have hcs' : 0 < s - c := by
    have h7 := mul_lt_mul_of_pos_left h4 hs0
    linear_combination h7 - c * hρs
  have hg (w : ℂ) : DifferentiableAt ℝ g w := h.contDiff.differentiable (by simp) w
  set l := Real.log (2 * ‖(ρ ^ 3 * m : ℂ)‖ ^ 2 / (1 - ρ ^ 2 * c)) / 2 - 2 * Real.log ρ with hl
  have hl2 : Real.exp l ^ 2 = 2 * ‖m‖ ^ 2 / (s - c) := by
    have h7 : (2 : ℕ) * l = Real.log (2 * ‖(ρ ^ 3 * m : ℂ)‖ ^ 2 / (1 - ρ ^ 2 * c)) -
        (4 : ℕ) * Real.log ρ := by
      rw [hl]
      push_cast
      ring
    rw [← Real.exp_nat_mul, h7, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hρ,
      Real.exp_log (div_pos (by rw [hmρ]; positivity) (sub_pos.2 h4)), hmρ, div_div,
      div_eq_div_iff (by have := sub_pos.2 h4; positivity) hcs'.ne']
    linear_combination 2 * ρ ^ 4 * ‖m‖ ^ 2 * hρs
  have ha : ‖z‖ * Real.exp l = √((s + c) / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖z‖ * Real.exp l), mul_pow, hl2]
    congr 1
    field_simp
    linear_combination -hs2
  have hb : ‖m‖ * Real.exp (-l) = √((s - c) / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖m‖ * Real.exp (-l)), mul_pow, Real.exp_neg, inv_pow,
      hl2]
    congr 1
    field_simp
  have hρz : (ρ : ℂ) * (√s * z) = z := by
    rw [hρdef, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hs0).ne', ofReal_one,
      one_mul]
  have hgl : |g z - l| ≤ min 1 (ε / 2) := by
    rw [hρz] at h5
    rwa [hl, sub_sub_eq_add_sub]
  have hmin : 2 * min 1 (ε / 2) ≤ ε := by linarith [min_le_right 1 (ε / 2)]
  have hle {w : ℂ} {x y : ℝ} (hx : ‖w‖ * Real.exp x = √y) (hy : y ≤ s) :
      2 * min 1 (ε / 2) * ‖w * ‖w‖ * Real.exp x‖ ≤ ε * √s * ‖w‖ := by
    have h7 : ‖w * ‖w‖ * Real.exp x‖ = ‖w‖ * √y := by
      rw [norm_mul, norm_mul, norm_real, norm_real, norm_norm,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, hx]
    have h8 := mul_le_mul hmin (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _) hε.le
    rw [h7]
    linarith [mul_le_mul_of_nonneg_right h8 (norm_nonneg w)]
  refine ⟨?_, ?_, ?_⟩
  · have h7 := norm_exp_sub_exp_le hgl (min_le_left _ _) (z * ‖z‖)
    refine (le_of_eq ?_).trans (h7.trans (hle ha (by linarith [le_abs_self c])))
    rw [← ha, profileSection]
    congr 1
    push_cast
    ring
  · have h7 := norm_exp_sub_exp_le (a := -g z) (b := -l) (by rwa [neg_sub_neg, abs_sub_comm])
      (min_le_left _ _) (m * ‖m‖)
    refine (le_of_eq ?_).trans (h7.trans (hle hb (by linarith [neg_abs_le c])))
    rw [← hb, betaSection]
    congr 1
    push_cast
    ring
  · have h7 := norm_realConnection_sub_le (k := fun _ => 0) (hg z) (differentiableAt_const 0)
    have h8 : realConnection (fun _ => 0) z = 0 := by
      simp [realConnection, StableMappingClass.Moduli.wirtingerBar]
    simp only [h8, sub_zero] at h7
    have h9 : fderiv ℝ (fun w => g (ρ * w) + 2 * Real.log ρ) (√s * z) = ρ • fderiv ℝ g z := by
      simp_rw [fderiv_add_const, ← real_smul (x := ρ)]
      rw [fderiv_comp_smul, real_smul, hρz]
    rw [h9, norm_smul, Real.norm_of_nonneg hρ.le, hρdef,
      inv_mul_le_iff₀ (Real.sqrt_pos.2 hs0)] at h6
    linarith [mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg s)]

end SeibergWitten.ZeroLine
