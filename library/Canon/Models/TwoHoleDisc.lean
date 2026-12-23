import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Module.Basic


open Set Metric

noncomputable section

namespace TwoHoleDisc

def affChart (c : ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ where
  toFun z := c + r • z
  invFun w := r⁻¹ • (w - c)
  left_inv z := by
    show r⁻¹ • (c + r • z - c) = z
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv w := by
    show c + r • (r⁻¹ • (w - c)) = w
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem affChart_apply (c : ℂ) (r : ℝ) (hr : 0 < r) (z : ℂ) :
    affChart c r hr z = c + r • z := rfl

theorem affChart_image_closedBall (c : ℂ) (r : ℝ) (hr : 0 < r) :
    affChart c r hr '' closedBall 0 1 = closedBall c r := by
  ext w
  rw [Homeomorph.image_eq_preimage_symm]
  show r⁻¹ • (w - c) ∈ closedBall (0 : ℂ) 1 ↔ w ∈ closedBall c r
  rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]

theorem isPreconnected_annulusAround (c : ℂ) {r ρ : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < ρ} := by
  have h : {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < ρ} =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Ioo r ρ ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
      show c + (‖z - c‖ : ℂ) * Complex.exp (Complex.arg (z - c) * Complex.I) = z
      rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨s, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hs : ‖c + (s : ℂ) * Complex.exp (θ * Complex.I) - c‖ = s := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Complex.norm_of_nonneg (by linarith)
      exact ⟨by rw [hs]; exact h1, by rw [hs]; exact h2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

theorem isPreconnected_convex_diff_closedBall {C : Set ℂ} (hC : Convex ℝ C) {c : ℂ} {r ρ : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hsub : closedBall c ρ ⊆ C) :
    IsPreconnected (C \ closedBall c r) := by
  set A := {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < ρ}
  have hA : A ⊆ C \ closedBall c r := fun z hz =>
    ⟨hsub (by rw [mem_closedBall, dist_eq_norm]; exact hz.2.le),
      by rw [mem_closedBall, dist_eq_norm]; exact not_le.2 hz.1⟩
  obtain ⟨ρ', h1, h2⟩ : ∃ ρ', r < ρ' ∧ ρ' < ρ := ⟨(r + ρ) / 2, by linarith, by linarith⟩
  have hρ0 : 0 ≤ ρ' := by linarith
  have hx : c + (ρ' : ℂ) ∈ A := by
    show r < ‖c + (ρ' : ℂ) - c‖ ∧ ‖c + (ρ' : ℂ) - c‖ < ρ
    rw [add_sub_cancel_left, Complex.norm_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  refine isPreconnected_of_forall (c + (ρ' : ℂ)) fun y hy => ?_
  have hyr : r < ‖y - c‖ := by
    have := hy.2; rw [mem_closedBall, dist_eq_norm, not_le] at this; exact this
  by_cases hyA : ‖y - c‖ < ρ
  · exact ⟨A, hA, hx, ⟨hyr, hyA⟩, isPreconnected_annulusAround c hr⟩
  push Not at hyA
  have hd : 0 < ‖y - c‖ := by linarith
  set q := c + ((ρ' / ‖y - c‖ : ℝ) : ℂ) * (y - c)
  have hqc : ‖q - c‖ = ρ' := by
    simp only [q, add_sub_cancel_left, norm_mul]
    rw [Complex.norm_of_nonneg (div_nonneg hρ0 (norm_nonneg _)), div_mul_cancel₀ _ hd.ne']
  have hq : q ∈ A := ⟨hqc ▸ h1, hqc ▸ h2⟩
  refine ⟨A ∪ segment ℝ y q, union_subset hA ?_, Or.inl hx, Or.inr (left_mem_segment ℝ y q),
    (isPreconnected_annulusAround c hr).union q hq (right_mem_segment ℝ y q)
      (convex_segment y q).isPreconnected⟩
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hC hy.1 (hsub (by rw [mem_closedBall, dist_eq_norm, hqc]; linarith)) ha hb hab, ?_⟩
  rw [mem_closedBall, dist_eq_norm, not_le]
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e : a • y + b • q - c = ((a + b * (ρ' / ‖y - c‖) : ℝ) : ℂ) * (y - c) := by
    simp only [q, Complex.real_smul]; push_cast; linear_combination c * hab'
  rw [e, norm_mul, Complex.norm_of_nonneg (add_nonneg ha (mul_nonneg hb
    (div_nonneg hρ0 (norm_nonneg _)))), add_mul, mul_assoc,
    div_mul_cancel₀ _ hd.ne']
  nlinarith [mul_le_mul_of_nonneg_left hyA ha]

theorem closedBall_subset_unitBall {c : ℂ} {r : ℝ} (h : ‖c‖ + r < 1) :
    closedBall c r ⊆ ball 0 1 :=
  closedBall_subset_ball' (by rwa [dist_zero_right, add_comm])

theorem im_ge_of_mem_closedBall {z c : ℂ} {r : ℝ} (h : z ∈ closedBall c r) :
    c.im - r ≤ z.im := by
  have h1 := Complex.abs_im_le_norm (z - c)
  rw [mem_closedBall, dist_eq_norm] at h
  rw [Complex.sub_im] at h1
  linarith [neg_abs_le (z.im - c.im)]

theorem im_le_of_mem_closedBall {z c : ℂ} {r : ℝ} (h : z ∈ closedBall c r) :
    z.im ≤ c.im + r := by
  have h1 := Complex.abs_im_le_norm (z - c)
  rw [mem_closedBall, dist_eq_norm] at h
  rw [Complex.sub_im] at h1
  linarith [le_abs_self (z.im - c.im)]

theorem isPreconnected_ball_diff_two {rU rD : ℝ} (hU : 0 ≤ rU) (hU' : rU ≤ 1 / 4) (hD : 0 ≤ rD)
    (hD' : rD ≤ 1 / 4) :
    IsPreconnected (ball (0 : ℂ) 1 \
      (closedBall (Complex.I / 2) rU ∪ closedBall (-Complex.I / 2) rD)) := by
  have hnU : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have hnD : ‖-Complex.I / 2‖ = 1 / 2 := by simp
  have hiU : (Complex.I / 2).im = 1 / 2 := by simp
  have hiD : (-Complex.I / 2).im = -1 / 2 := by simp [neg_div]
  set Cu := ball (0 : ℂ) 1 ∩ {z | -1 / 8 < z.im}
  set Cd := ball (0 : ℂ) 1 ∩ {z | z.im < 1 / 8}
  have e : ball (0 : ℂ) 1 \ (closedBall (Complex.I / 2) rU ∪ closedBall (-Complex.I / 2) rD) =
      (Cu \ closedBall (Complex.I / 2) rU) ∪ (Cd \ closedBall (-Complex.I / 2) rD) := by
    ext z
    simp only [Set.mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨hb, hn1, hn2⟩
      by_cases him : -1 / 8 < z.im
      · exact Or.inl ⟨⟨hb, him⟩, hn1⟩
      · exact Or.inr ⟨⟨hb, show z.im < 1 / 8 by linarith [not_lt.1 him]⟩, hn2⟩
    · rintro (⟨⟨hb, him⟩, hn⟩ | ⟨⟨hb, him⟩, hn⟩)
      · refine ⟨hb, hn, fun h' => ?_⟩
        have := im_le_of_mem_closedBall h'; rw [hiD] at this
        have h2 : -1 / 8 < z.im := him
        linarith
      · refine ⟨hb, fun h' => ?_, hn⟩
        have := im_ge_of_mem_closedBall h'; rw [hiU] at this
        have h2 : z.im < 1 / 8 := him
        linarith
  have h0u : (0 : ℂ) ∈ Cu \ closedBall (Complex.I / 2) rU := by
    refine ⟨⟨by simp, by norm_num⟩, fun h => ?_⟩
    have := im_ge_of_mem_closedBall h; rw [hiU] at this; simp at this; linarith
  have h0d : (0 : ℂ) ∈ Cd \ closedBall (-Complex.I / 2) rD := by
    refine ⟨⟨by simp, by norm_num⟩, fun h => ?_⟩
    have := im_le_of_mem_closedBall h; rw [hiD] at this; simp at this; linarith
  rw [e]
  refine (isPreconnected_convex_diff_closedBall
    ((convex_ball 0 1).inter (convex_halfSpace_im_gt _)) hU
    (by linarith : rU < 3 / 8) fun z hz => ⟨closedBall_subset_unitBall
      (by rw [hnU]; norm_num) hz, ?_⟩).union 0 h0u h0d
    (isPreconnected_convex_diff_closedBall ((convex_ball 0 1).inter (convex_halfSpace_im_lt _))
      hD (by linarith : rD < 3 / 8) fun z hz => ⟨closedBall_subset_unitBall
        (by rw [hnD]; norm_num) hz, ?_⟩)
  · have := im_ge_of_mem_closedBall hz; rw [hiU] at this
    show -1 / 8 < z.im; linarith
  · have := im_le_of_mem_closedBall hz; rw [hiD] at this
    show z.im < 1 / 8; linarith

theorem disjoint_closedBall_I_half {r r' : ℝ} (hr : r ≤ 1 / 4) (hr' : r' ≤ 1 / 4) :
    Disjoint (closedBall (Complex.I / 2) r) (closedBall (-Complex.I / 2) r') :=
  Set.disjoint_left.2 fun z h1 h2 => by
    have := im_ge_of_mem_closedBall h1; have := im_le_of_mem_closedBall h2
    simp [neg_div] at *; linarith

end TwoHoleDisc
