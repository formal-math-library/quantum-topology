import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Functions with a minimum along the branches of small hyperbolas

A function of two variables with vanishing value and differential at zero whose Hessian is
positive on both diagonals is strictly convex along each branch `ξ = √(τ + η ^ 2)` of the small
hyperbolas, parametrised by `η`. Its sublevel sets on the branches are therefore intervals, which
have transversal ends. Positivity of the Hessian itself is not needed.

## Main results

* `eventually_hyperbola_deriv2_pos`;
* `eventually_hyperbola_sublevel_eq_Icc`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {F : ℝ × ℝ → ℝ}

/-- A point of the branch to the right. -/
private def branchPoint (τ η : ℝ) : ℝ × ℝ := (√(τ + η ^ 2), η)

private lemma hasDerivAt_branchPoint {τ η : ℝ} (hτ : 0 < τ) :
    HasDerivAt (branchPoint τ) (η / √(τ + η ^ 2), 1) η := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_id η)
  have hpos : 0 < τ + η ^ 2 := by positivity
  have h : HasDerivAt (fun u : ℝ => τ + u ^ 2) (2 * η) η := by
    simpa using ((hasDerivAt_id η).pow 2).const_add τ
  exact (h.sqrt hpos.ne').congr_deriv (by field_simp)

private lemma tendsto_branchPoint :
    Tendsto (fun z : ℝ × ℝ => branchPoint z.1 z.2) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (by unfold branchPoint; fun_prop) 0 0 (by simp [branchPoint])

private lemma norm_branchPoint {τ η : ℝ} (hτ : 0 ≤ τ) :
    ‖branchPoint τ η‖ = √(τ + η ^ 2) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, branchPoint,
    abs_of_nonneg (Real.sqrt_nonneg _), max_eq_left]
  exact (Real.abs_le_sqrt (by linarith) : |η| ≤ √(τ + η ^ 2))

/-- Along the small hyperbolas the second derivative is positive. -/
theorem eventually_hyperbola_deriv2_pos (hF : ContDiffAt ℝ 2 F 0) (hD : fderiv ℝ F 0 = 0)
    (hplus : 0 < fderiv ℝ (fderiv ℝ F) 0 (1, 1) (1, 1))
    (hminus : 0 < fderiv ℝ (fderiv ℝ F) 0 (1, -1) (1, -1)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 < z.1 →
      HasDerivAt (fun η => F (√(z.1 + η ^ 2), η))
        (deriv (fun η => F (√(z.1 + η ^ 2), η)) z.2) z.2 ∧
      ∃ d, 0 < d ∧ HasDerivAt (deriv fun η => F (√(z.1 + η ^ 2), η)) d z.2 := by
  set H := fderiv ℝ (fderiv ℝ F) 0
  have hsymm : H (1, 0) (0, 1) = H (0, 1) (1, 0) := hF.isSymmSndFDerivAt (by simp) _ _
  have hexp : ∀ a b c d : ℝ, H (a, b) (c, d) = a * c * H (1, 0) (1, 0) +
      (a * d + b * c) * H (1, 0) (0, 1) + b * d * H (0, 1) (0, 1) := fun a b c d => by
    have e : ∀ u v : ℝ, ((u, v) : ℝ × ℝ) = u • ((1, 0) : ℝ × ℝ) + v • (0, 1) := by simp
    rw [e a b, e c d]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← hsymm]
    ring
  set m := min (H (1, 1) (1, 1)) (H (1, -1) (1, -1))
  have hm : 0 < m := lt_min hplus hminus
  -- the second derivative, up to small terms
  have hE : ∀ q : ℝ, |q| ≤ 1 → m ≤ H (q, 1) (q, 1) + (1 - q ^ 2) * H (1, q) (1, 0) := by
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := abs_le.1 hq
    have h₁ : H (1, 1) (1, 1) = H (1, 0) (1, 0) + 2 * H (1, 0) (0, 1) + H (0, 1) (0, 1) := by
      rw [hexp]; ring
    have h₂ : H (1, -1) (1, -1) = H (1, 0) (1, 0) - 2 * H (1, 0) (0, 1) + H (0, 1) (0, 1) := by
      rw [hexp]; ring
    have hg : -2 ≤ q * (3 - q ^ 2) ∧ q * (3 - q ^ 2) ≤ 2 :=
      ⟨by nlinarith [mul_nonneg (sq_nonneg (q + 1)) (by linarith : (0 : ℝ) ≤ 2 - q)],
        by nlinarith [mul_nonneg (sq_nonneg (q - 1)) (by linarith : (0 : ℝ) ≤ q + 2)]⟩
    rw [hexp q 1 q 1, hexp 1 q 1 0]
    rcases le_total 0 (H (1, 0) (0, 1)) with h | h
    · nlinarith [min_le_right (H (1, 1) (1, 1)) (H (1, -1) (1, -1)),
        mul_le_mul_of_nonneg_left hg.1 h]
    · nlinarith [min_le_left (H (1, 1) (1, 1)) (H (1, -1) (1, -1)),
        mul_le_mul_of_nonpos_left hg.2 h]
  have hD2 : ContDiffAt ℝ 1 (fderiv ℝ F) 0 := hF.fderiv_right le_rfl
  have hreg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 2 F y := hF.eventually (by simp)
  have hcont : ∀ᶠ y in 𝓝 0, ‖fderiv ℝ (fderiv ℝ F) y - H‖ < m / 8 := by
    have h : ContinuousAt (fderiv ℝ (fderiv ℝ F)) 0 :=
      (hD2.fderiv_right (m := 0) le_rfl).continuousAt
    filter_upwards [h.eventually (Metric.ball_mem_nhds H (by linarith : 0 < m / 8))] with y hy
    exact (dist_eq_norm_sub (fderiv ℝ (fderiv ℝ F) y) H).symm.trans_lt hy
  have hlin : ∀ᶠ y in 𝓝 0, ‖fderiv ℝ F y - H y‖ ≤ m / 8 * ‖y‖ := by
    have h := (hD2.differentiableAt (by simp)).hasFDerivAt.isLittleO.def
      (by linarith : 0 < m / 8)
    simpa [hD] using h
  filter_upwards [tendsto_branchPoint.eventually (hreg.eventually_nhds.and (hcont.and hlin))]
    with z hz hτ
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz
  obtain ⟨τ, η⟩ := z
  replace hτ : 0 < τ := hτ
  simp only at hz₁ hz₂ hz₃ ⊢
  set ξ := √(τ + η ^ 2)
  have hξ : 0 < ξ := Real.sqrt_pos.2 (by positivity)
  set q := η / ξ
  have hq : |q| ≤ 1 := by
    rw [abs_div, abs_of_pos hξ, div_le_one hξ]
    exact Real.abs_le_sqrt (by linarith)
  have hqξ : q * ξ = η := div_mul_cancel₀ η hξ.ne'
  -- first derivative
  have hd : ∀ᶠ u in 𝓝 η, HasDerivAt (fun η => F (√(τ + η ^ 2), η))
      (fderiv ℝ F (branchPoint τ u) (u / √(τ + u ^ 2), 1)) u := by
    have hlim : Tendsto (branchPoint τ) (𝓝 η) (𝓝 (branchPoint τ η)) :=
      (hasDerivAt_branchPoint hτ).continuousAt
    filter_upwards [hlim.eventually hz₁] with u hu
    exact (hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_branchPoint hτ)
  refine ⟨hd.self_of_nhds.differentiableAt.hasDerivAt, ?_⟩
  set y := branchPoint τ η
  -- second derivative
  have hv : HasDerivAt (fun u => ((u / √(τ + u ^ 2), 1) : ℝ × ℝ)) ((1 - q ^ 2) / ξ, 0) η := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have h : HasDerivAt (fun u => √(τ + u ^ 2)) q η := (hasDerivAt_branchPoint hτ).fst
    refine ((hasDerivAt_id η).div h hξ.ne').congr_deriv ?_
    simp only [id_eq, show √(τ + η ^ 2) = ξ from rfl]
    rw [← hqξ]
    field_simp
  have hsecond : HasDerivAt (fun u => fderiv ℝ F (branchPoint τ u) (u / √(τ + u ^ 2), 1))
      (fderiv ℝ (fderiv ℝ F) y (q, 1) (q, 1) + fderiv ℝ F y ((1 - q ^ 2) / ξ, 0)) η := by
    have h : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) (branchPoint τ η) :=
      ((hz₁.self_of_nhds.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
    exact (h.comp_hasDerivAt η (hasDerivAt_branchPoint hτ)).clm_apply hv
  refine ⟨_, ?_, hsecond.congr_of_eventuallyEq (hd.mono fun u hu => hu.deriv)⟩
  have hnorm : ‖((q, 1) : ℝ × ℝ)‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_one]; exact max_le hq le_rfl
  have e₁ : |fderiv ℝ (fderiv ℝ F) y (q, 1) (q, 1) - H (q, 1) (q, 1)| ≤ m / 8 := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ F) y - H).le_opNorm₂ (q, 1) (q, 1)).trans ?_
    have h0 := norm_nonneg (fderiv ℝ (fderiv ℝ F) y - H)
    calc ‖fderiv ℝ (fderiv ℝ F) y - H‖ * ‖((q, 1) : ℝ × ℝ)‖ * ‖((q, 1) : ℝ × ℝ)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) y - H‖ * 1 * 1 := by gcongr
      _ ≤ m / 8 := by linarith [hz₂.le]
  have hy : y = ξ • ((1, q) : ℝ × ℝ) := by
    simp only [y, branchPoint, Prod.smul_mk, smul_eq_mul, mul_one, mul_comm ξ q, hqξ, ξ]
  have e₂ : |fderiv ℝ F y ((1 - q ^ 2) / ξ, 0) - (1 - q ^ 2) * H (1, q) (1, 0)| ≤ m / 8 := by
    have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith [abs_le.1 hq]
    have hvec : (((1 - q ^ 2) / ξ, 0) : ℝ × ℝ) = ((1 - q ^ 2) / ξ) • (1, 0) := by simp
    have hHy : H y (1, 0) = ξ * H (1, q) (1, 0) := by rw [hy, map_smul]; rfl
    have hy' : |fderiv ℝ F y (1, 0) - ξ * H (1, q) (1, 0)| ≤ m / 8 * ξ := by
      rw [← hHy, ← Real.norm_eq_abs]
      refine ((fderiv ℝ F y - H y).le_opNorm (1, 0)).trans ?_
      have : ‖y‖ = ξ := norm_branchPoint hτ.le
      have h1 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [h1, mul_one]
      exact hz₃.trans_eq (by rw [this])
    rw [hvec, map_smul, smul_eq_mul,
      show (1 - q ^ 2) / ξ * fderiv ℝ F y (1, 0) - (1 - q ^ 2) * H (1, q) (1, 0) =
        (1 - q ^ 2) / ξ * (fderiv ℝ F y (1, 0) - ξ * H (1, q) (1, 0)) by field_simp, abs_mul,
      abs_of_nonneg (div_nonneg hq2 hξ.le)]
    calc (1 - q ^ 2) / ξ * |fderiv ℝ F y (1, 0) - ξ * H (1, q) (1, 0)|
        ≤ 1 / ξ * (m / 8 * ξ) := by
          gcongr
          nlinarith [sq_nonneg q]
      _ = m / 8 := by field_simp
  linarith [hE q hq, abs_le.1 e₁, abs_le.1 e₂]

/-- On the branches of small hyperbolas the small sublevel sets are intervals around zero with
transversal ends. -/
theorem eventually_hyperbola_sublevel_eq_Icc (hF : ContDiffAt ℝ 2 F 0) (h0 : F 0 = 0)
    (hD : fderiv ℝ F 0 = 0) (hplus : 0 < fderiv ℝ (fderiv ℝ F) 0 (1, 1) (1, 1))
    (hminus : 0 < fderiv ℝ (fderiv ℝ F) 0 (1, -1) (1, -1)) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ η₀ ∈ Ioc 0 η₁, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ S₁ S₂ : ℝ,
      -η₀ < S₁ ∧ S₁ < 0 ∧ 0 < S₂ ∧ S₂ < η₀ ∧
      F (√(τ + S₁ ^ 2), S₁) = c ∧ F (√(τ + S₂ ^ 2), S₂) = c ∧
      deriv (fun η => F (√(τ + η ^ 2), η)) S₁ < 0 ∧
      0 < deriv (fun η => F (√(τ + η ^ 2), η)) S₂ ∧
      {η ∈ Icc (-η₀) η₀ | F (√(τ + η ^ 2), η) ≤ c} = Icc S₁ S₂ ∧
      ∀ η ∈ Ioo S₁ S₂, F (√(τ + η ^ 2), η) < c := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_hyperbola_deriv2_pos hF hD hplus hminus).and (hF.eventually (by simp)))
  -- on the two diagonals the function increases away from zero
  have hdiag : ∀ σ : ℝ, 0 < fderiv ℝ (fderiv ℝ F) 0 (1, σ) (1, σ) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < F (s, σ * s) := by
    intro σ hσ
    have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((s, σ * s) : ℝ × ℝ)) (1, σ) s := fun s =>
      (hasDerivAt_id s).prodMk (by simpa using (hasDerivAt_id s).const_mul σ)
    have hl0 : ((0 : ℝ), σ * 0) = (0 : ℝ × ℝ) := by simp
    have hd : ∀ᶠ s in 𝓝 0,
        HasDerivAt (fun s : ℝ => F (s, σ * s)) (fderiv ℝ F (s, σ * s) (1, σ)) s := by
      have hlim : Tendsto (fun s : ℝ => ((s, σ * s) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) 0 0 hl0
      filter_upwards [hlim.eventually (hF.eventually (by simp))] with s hs
      exact (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hline s)
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ F (s, σ * s) (1, σ))
        (fderiv ℝ (fderiv ℝ F) 0 (1, σ) (1, σ)) 0 := by
      have hsecond : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) 0) (0 : ℝ × ℝ) :=
        ((hF.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
      have hfirst : HasDerivAt (fun s : ℝ => fderiv ℝ F (s, σ * s))
          (fderiv ℝ (fderiv ℝ F) 0 (1, σ)) 0 :=
        hsecond.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) hl0.symm
      exact (hfirst.clm_apply (hasDerivAt_const (0 : ℝ) ((1, σ) : ℝ × ℝ))).congr_deriv
        (by simp only [map_zero, add_zero])
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < fderiv ℝ F (s, σ * s) (1, σ) := by
      have h := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds hσ)
      filter_upwards [nhdsWithin_mono 0 (fun s hs => ne_of_gt hs) h, self_mem_nhdsWithin]
        with s hs hs0
      simp only [slope, vsub_eq_sub, sub_zero, hl0, hD, zero_apply, smul_eq_mul] at hs
      exact pos_of_mul_pos_right hs (inv_nonneg.2 (le_of_lt hs0))
    obtain ⟨e, he, hes⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hpos.and (hd.filter_mono nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < e from he)] with s hs
    have hc : ContinuousOn (fun s : ℝ => F (s, σ * s)) (Icc 0 s) := fun u hu => by
      rcases hu.1.eq_or_lt with rfl | hu0
      · exact hd.self_of_nhds.continuousAt.continuousWithinAt
      · exact (hes ⟨hu0, hu.2.trans_lt hs.2⟩).2.continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope _ _ hs.1 hc
      fun u hu => (hes ⟨hu.1, hu.2.trans hs.2⟩).2
    simp only [hl0, h0, sub_zero] at hu'
    have := (hes ⟨hu.1, hu.2.trans hs.2⟩).1
    rw [hu'] at this
    exact pos_of_mul_pos_left this (inv_nonneg.2 hs.1.le)
  obtain ⟨η₀, ⟨hpl, hmi⟩, hη₀⟩ := ((hdiag 1 hplus).and (hdiag (-1) hminus)).and
    (Ioo_mem_nhdsGT (lt_min hη₁ (half_pos hρ)) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min η₁ (ρ / 2))) |>.exists
  simp only [one_mul, neg_mul] at hpl hmi
  refine ⟨η₀, ⟨hη₀.1, hη₀.2.le.trans (min_le_left _ _)⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hpl hmi)] with c hc
  set D : ℝ → ℝ → ℝ := fun τ η => F (√(τ + η ^ 2), η)
  have hlim : ∀ η, η ^ 2 < (ρ / 2) ^ 2 →
      Tendsto (fun τ => D τ η) (𝓝 0) (𝓝 (F (|η|, η))) := by
    intro η hη
    have hmem : ((|η|, η) : ℝ × ℝ) ∈ Metric.ball 0 ρ := by
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, max_self]
      exact (abs_lt_of_sq_lt_sq hη (half_pos hρ).le).trans (half_lt_self hρ)
    refine ((hball _ hmem).2.continuousAt.tendsto).comp ?_
    exact Continuous.tendsto' (by fun_prop) 0 _ (by simp [Real.sqrt_sq_eq_abs])
  have hsmall : η₀ < ρ / 2 := hη₀.2.trans_le (min_le_right _ _)
  have hl := (hlim (-η₀) (by nlinarith [hη₀.1])).eventually
    (lt_mem_nhds (show c < F (|(-η₀)|, -η₀) by
      rw [abs_neg, abs_of_pos hη₀.1]; exact hc.2.trans_le (min_le_right _ _)))
  have hr := (hlim η₀ (by nlinarith [hη₀.1])).eventually
    (lt_mem_nhds (show c < F (|η₀|, η₀) by
      rw [abs_of_pos hη₀.1]; exact hc.2.trans_le (min_le_left _ _)))
  have hm := (hlim 0 (by nlinarith)).eventually (gt_mem_nhds (show F (|0|, 0) < c by
    rw [abs_zero, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, h0]; exact hc.1))
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds, hr.filter_mono nhdsWithin_le_nhds,
    hm.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hρ] with τ hl hr hm hτ
  have hin : ∀ η ∈ Icc (-η₀) η₀, ((τ, η) : ℝ × ℝ) ∈ Metric.ball 0 ρ := fun η hη => by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ.1]
    exact max_lt hτ.2 ((abs_le.2 hη).trans_lt (hsmall.trans (half_lt_self hρ)))
  have h1 : ∀ η ∈ Icc (-η₀) η₀, HasDerivAt (D τ) (deriv (D τ) η) η := fun η hη =>
    ((hball _ (hin η hη)).1 hτ.1).1
  have hcont : ContinuousOn (D τ) (Icc (-η₀) η₀) := fun η hη =>
    (h1 η hη).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv (D τ)) (Icc (-η₀) η₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun η hη => ?_) fun η hη => ?_
    · obtain ⟨-, d, -, hd⟩ := (hball _ (hin η hη)).1 hτ.1
      exact hd.continuousAt.continuousWithinAt
    · obtain ⟨-, d, hd0, hd⟩ := (hball _ (hin η (interior_subset hη))).1 hτ.1
      exact hd.deriv.symm ▸ hd0
  have hconv : StrictConvexOn ℝ (Icc (-η₀) η₀) (D τ) :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) hcont (hmono.mono interior_subset)
  obtain ⟨S₁, hS₁, e₁⟩ := intermediate_value_Ioo' (by linarith [hη₀.1] : -η₀ ≤ (0 : ℝ))
    (hcont.mono (Icc_subset_Icc_right hη₀.1.le)) (show c ∈ Ioo (D τ 0) (D τ (-η₀)) from ⟨hm, hl⟩)
  obtain ⟨S₂, hS₂, e₂⟩ := intermediate_value_Ioo hη₀.1.le
    (hcont.mono (Icc_subset_Icc_left (by linarith [hη₀.1])))
    (show c ∈ Ioo (D τ 0) (D τ η₀) from ⟨hm, hr⟩)
  have hI₁ : S₁ ∈ Icc (-η₀) η₀ := ⟨hS₁.1.le, by linarith [hS₁.2, hη₀.1]⟩
  have hI₂ : S₂ ∈ Icc (-η₀) η₀ := ⟨by linarith [hS₂.1, hη₀.1], hS₂.2.le⟩
  have hI0 : (0 : ℝ) ∈ Icc (-η₀) η₀ := ⟨by linarith [hη₀.1], hη₀.1.le⟩
  have hint : ∀ η ∈ Ioo S₁ S₂, D τ η < c := fun η hη => by
    have := hconv.lt_on_openSegment hI₁ hI₂ (hS₁.2.trans hS₂.1).ne
      (openSegment_eq_Ioo (hS₁.2.trans hS₂.1) ▸ hη)
    rwa [e₁, e₂, max_self] at this
  refine ⟨S₁, S₂, hS₁.1, hS₁.2, hS₂.1, hS₂.2, e₁, e₂, ?_, ?_, ?_, hint⟩
  · obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (D τ) (deriv (D τ)) hS₁.2
      (hcont.mono (Icc_subset_Icc hS₁.1.le hη₀.1.le))
      fun u hu => h1 u ⟨hS₁.1.le.trans hu.1.le, by linarith [hu.2, hη₀.1]⟩
    refine (hmono hI₁ ⟨hS₁.1.le.trans hu.1.le, by linarith [hu.2, hη₀.1]⟩ hu.1).trans ?_
    rw [hu', e₁]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith [hS₁.2])
  · obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (D τ) (deriv (D τ)) hS₂.1
      (hcont.mono (Icc_subset_Icc (by linarith [hη₀.1]) hS₂.2.le))
      fun u hu => h1 u ⟨by linarith [hu.1, hη₀.1], hu.2.le.trans hS₂.2.le⟩
    refine lt_trans ?_ (hmono ⟨by linarith [hu.1, hη₀.1], hu.2.le.trans hS₂.2.le⟩ hI₂ hu.2)
    rw [hu', e₂]
    exact div_pos (by linarith) (by linarith [hS₂.1])
  · refine Set.ext fun η => ⟨fun ⟨hη, hle⟩ => ⟨?_, ?_⟩, fun hη =>
      ⟨⟨hI₁.1.trans hη.1, hη.2.trans hI₂.2⟩, ?_⟩⟩
    · by_contra h
      have hη0 : η < 0 := (not_le.1 h).trans hS₁.2
      have := hconv.lt_on_openSegment hη hI0 hη0.ne
        ((openSegment_eq_Ioo hη0).symm ▸ ⟨not_le.1 h, hS₁.2⟩ : S₁ ∈ openSegment ℝ η 0)
      rw [e₁] at this
      exact this.not_ge (max_le hle hm.le)
    · by_contra h
      have hη0 : 0 < η := hS₂.1.trans (not_le.1 h)
      have := hconv.lt_on_openSegment hI0 hη hη0.ne
        ((openSegment_eq_Ioo hη0).symm ▸ ⟨hS₂.1, not_le.1 h⟩ : S₂ ∈ openSegment ℝ 0 η)
      rw [e₂] at this
      exact this.not_ge (max_le hm.le hle)
    · rcases hη.1.eq_or_lt with rfl | h₁
      · exact e₁.le
      rcases hη.2.eq_or_lt with rfl | h₂
      · exact e₂.le
      exact (hint η ⟨h₁, h₂⟩).le

end Canon
