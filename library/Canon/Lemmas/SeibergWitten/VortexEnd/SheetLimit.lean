/-
Limits of the solutions of the curvature equation near ends with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPotential
import Canon.Lemmas.SeibergWitten.VortexEnd.Start

/-!
# Limits of solutions near ends with many sheets

At an end with many sheets the sheets tend to the core of the end. The solutions of the curvature
equation converge to the vortex with all its zeros on the core.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_isEndVortex`.
-/

open Complex Filter Polynomial SeibergWitten.PlaneVortex Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S κ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The potentials depend smoothly on the zeros. -/
private theorem exists_abs_potential_sub_le (hκ : 0 < κ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {f : ℂ → Fin m → ℂ} {f' : ℂ →L[ℝ] Fin m → ℂ} {b : ℂ}, HasFDerivAt f f' b → ∀ w,
      |potential κ (∏ i, (X - C (f b i))) w - potential κ (X ^ m) w| ≤ A * ‖f b‖ ∧
        DifferentiableAt ℝ (fun p : ℂ × ℂ => potential κ (∏ i, (X - C (f p.1 i))) p.2) (b, w) ∧
        ‖fderiv ℝ (fun p : ℂ × ℂ => potential κ (∏ i, (X - C (f p.1 i))) p.2 -
          potential κ (X ^ m) p.2) (b, w)‖ ≤ A * (‖f b‖ + ‖f'‖) := by
  obtain ⟨A₁, h₁⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m one_ne_zero
  obtain ⟨A₂, h₂⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m two_ne_zero
  -- the potentials as a function of the zeros
  let F : (Fin m → ℂ) × ℂ → ℝ := familyPotential κ fun i t => t i
  have hp (i : Fin m) (j : ℕ) (t : Fin m → ℂ) (hj : 1 ≤ j) :
      ‖iteratedFDeriv ℝ j (fun t : Fin m → ℂ => t i) t‖ ≤ 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h1 : fderiv ℝ (fun t : Fin m → ℂ => t i) = fun _ => .proj i :=
      funext fun t => (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℝ] ℂ).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h1]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t =>
        (norm_le_pi_norm t i).trans_eq (one_mul _).symm
    · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
      exact zero_le_one
  have hF : ContDiff ℝ ∞ F := contDiff_familyPotential hκ fun i => contDiff_apply ℝ ℂ i
  have hF₁ (x : (Fin m → ℂ) × ℂ) : ‖fderiv ℝ F x‖ ≤ A₁ := by
    rw [← norm_iteratedFDeriv_one]
    exact h₁ (fun i => contDiff_apply ℝ ℂ i) (fun i j hj _ => hp i j _ hj) x.2
  have hF₂ (x : (Fin m → ℂ) × ℂ) : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ A₂ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂ (fun i => contDiff_apply ℝ ℂ i) (fun i j hj _ => hp i j _ hj) x.2
  have hA₁ : 0 ≤ A₁ := le_trans (by positivity) (hF₁ 0)
  have hA₂ : 0 ≤ A₂ := le_trans (by positivity) (hF₂ 0)
  have hX (w : ℂ) : F (0, w) = potential κ (X ^ m) w := by
    simp [F, familyPotential]
  refine ⟨A₁ + A₂, by positivity, fun {f f' b} hf w => ?_⟩
  let L : ℂ × ℂ →L[ℝ] (Fin m → ℂ) × ℂ := (f' ∘L .fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)
  have hL : HasFDerivAt (fun p : ℂ × ℂ => (f p.1, p.2)) L (b, w) :=
    (hf.comp (b, w) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hL' := (hF.differentiable (by simp) (f b, w)).hasFDerivAt.comp (b, w) hL
  refine ⟨?_, hL'.differentiableAt, ?_⟩
  · have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (x := (0, w))
      (y := (f b, w)) (fun x _ => hF.differentiable (by simp) x) (fun x _ => hF₁ x) (mem_univ _)
      (mem_univ _)
    rw [hX, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (norm_nonneg _))
  · have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ F)
      (x := (0, w)) (y := (f b, w)) (fun x _ => ((contDiff_infty.1 hF 2).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero x) (fun x _ => hF₂ x) (mem_univ _) (mem_univ _)
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _)] at h1
    let L₀ : ℂ × ℂ →L[ℝ] (Fin m → ℂ) × ℂ := (0 : ℂ × ℂ →L[ℝ] Fin m → ℂ).prod (.snd ℝ ℂ ℂ)
    have h3 := hL'.sub ((hF.differentiable (by simp) (0, w)).hasFDerivAt.comp (b, w) L₀.hasFDerivAt)
    have h4 : fderiv ℝ (fun p : ℂ × ℂ => potential κ (∏ i, (X - C (f p.1 i))) p.2 -
        potential κ (X ^ m) p.2) (b, w) = (fderiv ℝ F (f b, w)) ∘L (L - L₀) +
          (fderiv ℝ F (f b, w) - fderiv ℝ F (0, w)) ∘L L₀ := by
      refine (h3.congr_of_eventuallyEq (.of_forall fun p => ?_)).fderiv.trans ?_
      · exact congrArg (_ - ·) (hX p.2).symm
      · ext <;> simp
    have h5 : ‖L - L₀‖ ≤ ‖f'‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => by
      have h6 : (L - L₀) p = (f' p.1, 0) := Prod.ext (sub_zero _) (sub_self _)
      rw [h6, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact (f'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
    have h6 : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      have h7 : L₀ p = (0, p.2) := rfl
      rw [h7, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), one_mul]
      exact norm_snd_le p
    rw [h4]
    refine (norm_add_le _ _).trans ((add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hF₁ _) h5 (norm_nonneg _) hA₁))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1 h6 (norm_nonneg _)
        (by positivity)))).trans ?_)
    linarith [mul_nonneg hA₁ (norm_nonneg (f b)), mul_nonneg hA₂ (norm_nonneg f')]

/-- **Solutions near an end with many sheets** converge to the vortex on the core. -/
theorem IsSheets.exists_isEndVortex (ha : IsSheets τ φ S a) (hτ : 0 < τ) (hκ : 0 < κ) {ε : ℝ}
    (hε : 0 < ε) : ∃ S₀ C c : ℝ, S ≤ S₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ∃ g : ℂ → ℂ → ℝ, IsNearPotential κ ρ τ φ S₀ ε (sheetPolynomial ρ a) g ∧
      IsEndVortex κ ρ S₀ (sheetPolynomial ρ a) g ∧ ∀ b w : ℂ, S₀ < b.re →
        |g b w - potential κ (X ^ m) w| ≤ C * ρ * Real.exp (-(c * b.re)) ∧
        ‖fderiv ℝ (fun p : ℂ × ℂ => g p.1 p.2 - potential κ (X ^ m) p.2) (b, w)‖ ≤
          C * ρ ^ 2 * Real.exp (-(c * b.re)) := by
  obtain ⟨A, hA, hA'⟩ := exists_abs_potential_sub_le hκ m
  obtain ⟨μ, C, S₁, hμ, hS₁, h⟩ := ha.exists_laplacian_eq hτ hκ
  obtain ⟨ν, K, S₂, hν, hK, hS₂, haK⟩ := ha.exists_norm_le hτ
  have h1 : Tendsto (fun s => |C| * Real.exp (-(μ * s))) atTop (𝓝 (|C| * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨S₀, hS₀, hS₀', hS, hC⟩ := ((eventually_ge_atTop S₁).and
    ((eventually_ge_atTop (S₂ + 1)).and ((eventually_ge_atTop 0).and
      (h1.eventually_le_const hε)))).exists
  refine ⟨S₀, |C| + A * K * (1 + Real.exp ν), min μ ν, hS₁.trans hS₀, lt_min hμ hν, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨g, hg, hgφ, hgΔ, hgC⟩ := h ρ hρ
  refine ⟨g, ⟨hg.contDiffOn, fun b z _ => hgφ b z, fun n b z hn hb => ?_⟩,
    fun b z hb => hgΔ b z (hS₀.trans_lt hb), fun b w hb => ?_⟩
  · refine (hgC n b z hn (hS₀.trans_lt hb)).trans (le_trans ?_ hC)
    gcongr
    exact le_abs_self C
  -- the sheets and their derivatives
  set E := Real.exp (-(min μ ν * b.re))
  have hEμ : Real.exp (-(μ * b.re)) ≤ E := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))
  have hEν : Real.exp (-(ν * b.re)) ≤ E := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)))
  let f (b : ℂ) (i : Fin m) : ℂ := ρ * a i b
  let f' : ℂ →L[ℝ] Fin m → ℂ := .pi fun i => ((ρ * deriv (a i) b) • (1 : ℂ →L[ℝ] ℂ))
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have hf : HasFDerivAt f f' b := hasFDerivAt_pi.2 fun i => HasDerivAt.complexToReal_fderiv
    (((ha.differentiableOn i).differentiableAt
      (hU.mem_nhds (show S < b.re by linarith))).hasDerivAt.const_mul _)
  have hfb : ‖f b‖ ≤ ρ * (K * E) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    have := haK i b (by linarith)
    gcongr
    exact this.trans (by gcongr)
  have hfb' : ‖f'‖ ≤ ρ * (K * Real.exp ν * E) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 (c : ℂ) (hc : c ∈ Metric.closedBall b 1) : b.re - 1 ≤ c.re := by
      have h2 := (abs_re_le_norm (b - c)).trans (mem_closedBall_iff_norm'.1 hc)
      rw [sub_re] at h2
      linarith [(abs_le.1 h2).2]
    have h2 : ‖deriv (a i) b‖ ≤ K * Real.exp ν * E := by
      refine (norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
        (DifferentiableOn.diffContOnCl ((ha.differentiableOn i).mono fun c hc => ?_))
          fun c hc => ?_).trans_eq (div_one _)
      · rw [closure_ball b one_ne_zero] at hc
        exact (by linarith : S < b.re - 1).trans_le (h1 c hc)
      · have h3 := h1 c (Metric.sphere_subset_closedBall hc)
        refine (haK i c (by linarith)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hEν
          (Real.exp_pos ν).le)) hK
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        linarith [mul_le_mul_of_nonneg_left h3 hν.le]
    show ‖(ρ * deriv (a i) b) • p‖ ≤ _
    rw [norm_smul, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    gcongr
  obtain ⟨h2, h3, h4⟩ := hA' hf w
  have h5 := (hA' (hasFDerivAt_const (0 : Fin m → ℂ) b) w).2.1
  have h6 := hgC 0 b w zero_le_two (hS₀.trans_lt hb)
  have h7 := hgC 1 b w one_le_two (hS₀.trans_lt hb)
  rw [norm_iteratedFDeriv_zero] at h6
  rw [norm_iteratedFDeriv_one] at h7
  rw [mul_div_cancel_left₀ b (ofReal_ne_zero.2 hρ0.ne')] at h6
  have h8 := mul_le_mul (le_abs_self C) hEμ (Real.exp_pos _).le (abs_nonneg C)
  refine ⟨?_, ?_⟩
  · refine (abs_sub_le _ (potential κ (∏ i, (X - Polynomial.C (f b i))) w) _).trans
      ((add_le_add (h6.trans h8) (h2.trans (mul_le_mul_of_nonneg_left hfb hA))).trans ?_)
    have h9 : 0 ≤ |C| * E * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
    have h10 : 0 ≤ A * K * Real.exp ν * ρ * E := by positivity
    linarith
  · let H (p : ℂ × ℂ) : ℝ := g (p.1 / ρ) p.2 - potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ρ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)
    have hL : ‖L‖ ≤ ρ := ContinuousLinearMap.opNorm_le_bound _ hρ0.le fun p => by
      refine max_le ?_ ((norm_snd_le p).trans (le_mul_of_one_le_left (norm_nonneg p) hρ))
      show ‖ρ • p.1‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_le_mul_of_nonneg_left (norm_fst_le p) hρ0.le
    have hLD (p : ℂ × ℂ) : ((L p).1 / ρ, (L p).2) = p := by
      show (ρ • p.1 / ρ, p.2) = p
      rw [real_smul, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne')]
    have hH : (fun p : ℂ × ℂ => g p.1 p.2 - potential κ (sheetPolynomial ρ a p.1) p.2) = H ∘ L :=
      funext fun p => (congrArg (fun p : ℂ × ℂ => g p.1 p.2 -
        potential κ (sheetPolynomial ρ a p.1) p.2) (hLD p)).symm
    have h9 : DifferentiableAt ℝ (fun p : ℂ × ℂ => g p.1 p.2 -
        potential κ (sheetPolynomial ρ a p.1) p.2) (b, w) := (hg.differentiable (by simp) _).sub h3
    have h10 : DifferentiableAt ℝ H (L (b, w)) := by
      refine DifferentiableAt.comp (f := fun p : ℂ × ℂ => (p.1 / (ρ : ℂ), p.2)) (L (b, w))
        ((hLD (b, w)).symm ▸ h9) ?_
      fun_prop
    have h11 : DifferentiableAt ℝ (fun p : ℂ × ℂ => potential κ (sheetPolynomial ρ a p.1) p.2 -
        potential κ (X ^ m) p.2) (b, w) := h3.sub (by simpa using h5)
    have h12 : (fun p : ℂ × ℂ => g p.1 p.2 - potential κ (X ^ m) p.2) =
        (fun p : ℂ × ℂ => g p.1 p.2 - potential κ (sheetPolynomial ρ a p.1) p.2) +
          fun p => potential κ (sheetPolynomial ρ a p.1) p.2 - potential κ (X ^ m) p.2 :=
      funext fun p => (sub_add_sub_cancel ..).symm
    rw [h12, fderiv_add h9 h11, hH, fderiv_comp _ h10 L.differentiableAt, L.fderiv]
    refine (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h7.trans h8) hL (norm_nonneg _) (by positivity))) (h4.trans
        (mul_le_mul_of_nonneg_left (add_le_add hfb hfb') hA))).trans ?_)
    have h13 : 0 ≤ (|C| + A * K * (1 + Real.exp ν)) * ρ * E * (ρ - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

end SeibergWitten.VortexEnd
