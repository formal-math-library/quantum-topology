/-
Two vortex sections of the same length differ near each point by a phase.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.LongSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Coordinates
import Canon.Lemmas.SeibergWitten.VortexPosition.SamePhase
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Phases between vortex sections

If two vortex sections have nearly the same length and their zeros have bounded mass, then in each
ball whose radius is a multiple of `1 / √r` they differ by a phase, up to small errors.

## Main result

* `SeibergWitten.VortexPosition.exists_phase_of_isVortexSection`
-/

open Complex EmbeddedContact MeasureTheory Metric
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- **Local phases** of vortex sections of the same length. -/
theorem exists_phase_of_isVortexSection (K : ℝ) {t R ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ K', 0 < K' ∧ ∀ J r U (w : Fin 2 → ℂ × ℂ → ℂ) (A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) c,
      K' ≤ r → IsOpen U → IsNearlyStandard J K U → (∀ i, IsVortexSection J K r U (w i) (A i)) →
      ball c t ⊆ U → ∫ q in ball c t, ‖windingForm (w 0) (A 0) q‖ ≤ K →
      (∀ p ∈ U, |‖w 0 p‖ - ‖w 1 p‖| ≤ 1 / K') →
        ∃ g : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ g (ball c (R / √r)) ∧ ∀ p ∈ ball c (R / √r), ‖g p‖ = 1 ∧
          ‖g p * w 0 p - w 1 p‖ ≤ ε ∧ ∀ x,
            |A 0 p x - (conj (g p) * fderiv ℝ g p x).im - A 1 p x| ≤ ε * √r * ‖x‖ := by
  obtain ⟨ρ, K₁, hρ, h₁⟩ := exists_lt_norm_sq K ht
  set S := 2 * (|R| + ρ) + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ 2 * (|R| + ρ) := by positivity
    exact le_add_of_nonneg_left this
  have hS0 : 0 < S := one_pos.trans_le hS1
  set K₂ := 2 + 2 * |K| * S + 4 * |K| * S ^ 2
  obtain ⟨δ, hδ, h₂⟩ := exists_phase_of_abs_norm_sub_le K₂ (ε := ε / 2) (by positivity)
  set D := 2 * |K| * S * (1 + 4 * |K| * S)
  refine ⟨|K₁| + 1 / δ + (4 * S / t) ^ 2 + (D / δ) ^ 2 + 1, by positivity,
    fun J r U w A c hr hU hJ hw hc hm hl => ?_⟩
  have hδ0 : 0 < 1 / δ := by positivity
  have b₁ := le_abs_self K₁
  have b₂ := abs_nonneg K₁
  have b₃ := sq_nonneg (4 * S / t)
  have b₄ := sq_nonneg (D / δ)
  have hr0 : 0 < r := by linarith
  have hr' : 0 < √r := Real.sqrt_pos.2 hr0
  have hcU := hc (mem_ball_self ht)
  -- coordinates in lengths `1 / √r`
  have hm0 : 0 < √r / S := by positivity
  obtain ⟨T, hT0, hT⟩ := exists_equiv_apply_smul (hJ.apply_apply c hcU) (θ := 1 / 16) (by norm_num)
    (fun x => (hJ.norm_sub_smul_le c hcU x).trans_eq (by ring)) hm0
  have hT' (y) : ‖(√r / S) • T y - y‖ ≤ ‖y‖ / 2 := (hT y).trans (by linarith [norm_nonneg y])
  have hn (y) : √r * ‖T y‖ ≤ 2 * S * ‖y‖ := by
    have h := ContinuousLinearMap.le_of_opNorm_le _ (norm_le_div hm0 hT') y
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hr'] at h
    exact h
  have hn' (y) : ‖T.symm y‖ ≤ 2 * (√r / S) * ‖y‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (norm_symm_le hm0 hT') y
  have hsymm (q : ℂ × ℂ) (s : ℝ) (hs : s ≤ |R| + ρ) (hq : q ∈ ball c (s / √r)) :
      T.symm (q - c) ∈ ball 0 1 := by
    rw [mem_ball_iff_norm, lt_div_iff₀ hr'] at hq
    rw [mem_ball_zero_iff]
    refine (hn' _).trans_lt ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_one hS0]
    linarith
  let ψ (y : ℂ × ℂ) : ℂ × ℂ := c + T y
  have hψ (y) : HasFDerivAt ψ (T : ℂ × ℂ →L[ℝ] ℂ × ℂ) y := T.hasFDerivAt.const_add c
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add T.contDiff
  have hψc (q) : ψ (T.symm (q - c)) = q := by simp [ψ]
  have hψt (y) (hy : y ∈ ball 0 2) : √r * ‖ψ y - c‖ ≤ 4 * S := by
    rw [mem_ball_zero_iff] at hy
    simp only [ψ, add_sub_cancel_left]
    nlinarith [hn y]
  have hψU (y) (hy : y ∈ ball 0 2) : ψ y ∈ U := by
    refine hc (mem_ball_iff_norm.2 ?_)
    have h3 : 4 * S / t < √r := Real.lt_sqrt_of_sq_lt (by linarith)
    rw [div_lt_iff₀ ht] at h3
    exact lt_of_mul_lt_mul_left ((hψt y hy).trans_lt h3) hr'.le
  have hw1 (i y) (hy : y ∈ ball 0 2) : DifferentiableAt ℝ (w i) (ψ y) :=
    ((hw i).contDiffOn.contDiffAt (hU.mem_nhds (hψU y hy))).differentiableAt (by simp)
  have hA1 (i y) (hy : y ∈ ball 0 2) : DifferentiableAt ℝ (A i) (ψ y) :=
    ((hw i).contDiffOn_form.contDiffAt (hU.mem_nhds (hψU y hy))).differentiableAt (by simp)
  have hK := le_abs_self K
  have hK0 := abs_nonneg K
  have h3 (i y) (hy : y ∈ ball 0 2) (x) :
      ‖covariantDeriv (fun y => (A i (ψ y)).comp (fderiv ℝ ψ y)) (fun y => w i (ψ y)) y x‖ ≤
        K₂ * ‖x‖ := by
    rw [covariantDeriv_comp (hw1 i y hy) (hψ y).differentiableAt, (hψ y).fderiv]
    calc
      _ ≤ K * √r * ‖T x‖ := (hw i).norm_covariantDeriv_le _ (hψU y hy) _
      _ ≤ |K| * (√r * ‖T x‖) := by
        rw [mul_assoc]
        gcongr
      _ ≤ |K| * (2 * S * ‖x‖) := mul_le_mul_of_nonneg_left (hn x) hK0
      _ = 2 * |K| * S * ‖x‖ := by ring
      _ ≤ K₂ * ‖x‖ := by
        gcongr
        linarith [(by positivity : 0 ≤ 4 * |K| * S ^ 2)]
  have h4 (i y) (hy : y ∈ ball 0 2) (x) :
      ‖covariantDeriv (fun y => (A i (ψ y)).comp (fderiv ℝ ψ y)) (fun y => w i (ψ y)) y (I • x) -
        I * covariantDeriv (fun y => (A i (ψ y)).comp (fderiv ℝ ψ y)) (fun y => w i (ψ y)) y x‖ ≤
          δ * ‖x‖ := by
    rw [covariantDeriv_comp (hw1 i y hy) (hψ y).differentiableAt,
      covariantDeriv_comp (hw1 i y hy) (hψ y).differentiableAt, (hψ y).fderiv]
    have e : covariantDeriv (A i) (w i) (ψ y) (T (I • x)) =
        covariantDeriv (A i) (w i) (ψ y) (J (ψ y) (T x)) +
          covariantDeriv (A i) (w i) (ψ y) ((J c - J (ψ y)) (T x)) := by
      simp only [covariantDeriv, sub_apply, map_sub, hT0, ofReal_sub]
      ring
    refine le_of_mul_le_mul_left ?_ hr'
    calc
      _ ≤ √r * (|K| * ‖T x‖ + |K| * √r * (|K| * ‖ψ y - c‖ * ‖T x‖)) := by
        gcongr
        change ‖covariantDeriv (A i) (w i) (ψ y) (T (I • x)) - _‖ ≤ _
        rw [e, add_sub_right_comm]
        refine (norm_add_le _ _).trans (add_le_add (((hw i).norm_sub_le _ (hψU y hy) _).trans
          (by gcongr)) (((hw i).norm_covariantDeriv_le _ (hψU y hy) _).trans ?_))
        gcongr
        refine ContinuousLinearMap.le_of_opNorm_le _
          ((hJ.norm_sub_le _ _ hcU (hψU y hy)).trans ?_) _
        rw [norm_sub_rev]
        gcongr
      _ = |K| * (√r * ‖T x‖) * (1 + |K| * (√r * ‖ψ y - c‖)) := by ring
      _ ≤ |K| * (2 * S * ‖x‖) * (1 + |K| * (4 * S)) := by
        have := hn x
        have := hψt y hy
        gcongr
      _ = D * ‖x‖ := by ring
      _ ≤ √r * δ * ‖x‖ := by
        gcongr
        rw [← div_le_iff₀ hδ]
        exact Real.le_sqrt_of_sq_le (by linarith)
      _ = _ := mul_assoc _ _ _
  have h5 (i y) (hy : y ∈ ball 0 2) (x x' : ℂ × ℂ) :
      |connectionCurvature (fun y => (A i (ψ y)).comp (fderiv ℝ ψ y)) y x x'| ≤
        K₂ * ‖x‖ * ‖x'‖ := by
    rw [connectionCurvature_comp (hA1 i y hy) (hψs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
      (hψ y).fderiv]
    calc
      _ ≤ K * r * ‖T x‖ * ‖T x'‖ := (hw i).abs_curvature_le _ (hψU y hy) _ _
      _ ≤ |K| * r * ‖T x‖ * ‖T x'‖ := by gcongr
      _ = |K| * ((√r * ‖T x‖) * (√r * ‖T x'‖)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hr0.le]
        ring
      _ ≤ |K| * ((2 * S * ‖x‖) * (2 * S * ‖x'‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hn x) (hn x') (by positivity) (by positivity)) hK0
      _ = 4 * |K| * S ^ 2 * ‖x‖ * ‖x'‖ := by ring
      _ ≤ K₂ * ‖x‖ * ‖x'‖ := by
        gcongr
        linarith [(by positivity : 0 ≤ 2 * |K| * S)]
  obtain ⟨q₀, hq₀, hq₀'⟩ := h₁ J r U (w 0) (A 0) c (by linarith) hU hJ (hw 0) hc hm
  -- the phase in these coordinates
  obtain ⟨g, hg, hg1⟩ := h₂ (fun i y => w i (ψ y)) (fun i y => (A i (ψ y)).comp (fderiv ℝ ψ y))
    (fun i => ⟨(hw i).contDiffOn.comp hψs.contDiffOn hψU,
      ((hw i).contDiffOn_form.comp hψs.contDiffOn hψU).clm_comp
        (hψs.fderiv_right (m := ∞) (by simp)).contDiffOn⟩)
    (fun i y hy => ⟨((hw i).norm_le _ (hψU y hy)).trans (by
      linarith [(by positivity : 0 ≤ 2 * |K| * S + 4 * |K| * S ^ 2)]),
      (hl _ (hψU y hy)).trans ((one_div_le (by positivity) hδ).2 (by linarith)),
      fun x x' => ⟨h3 i y hy x, h4 i y hy x, h5 i y hy x x'⟩⟩)
    ⟨T.symm (q₀ - c), hsymm q₀ ρ (le_add_of_nonneg_left (abs_nonneg R)) hq₀, by
      rw [hψc]
      have h6 : 1 / 2 ≤ ‖w 0 q₀‖ := by nlinarith [norm_nonneg (w 0 q₀)]
      have h7 : 2 ≤ K₂ := by linarith [(by positivity : 0 ≤ 2 * |K| * S + 4 * |K| * S ^ 2)]
      nlinarith⟩
  have hs (p) (hp : p ∈ ball c (R / √r)) := hsymm p R (le_add_of_le_of_nonneg (le_abs_self R) hρ.le)
      hp
  refine ⟨fun p => g (T.symm (p - c)), hg.comp
    (T.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn hs, fun p hp => ?_⟩
  obtain ⟨h6, h7, h8⟩ := hg1 _ (hs p hp)
  rw [hψc] at h7
  refine ⟨h6, h7.trans (half_le_self hε.le), fun x => ?_⟩
  have e : fderiv ℝ (fun p => g (T.symm (p - c))) p = _ :=
    (((hg.contDiffAt (isOpen_ball.mem_nhds (hs p hp))).differentiableAt (by simp)).hasFDerivAt.comp
      p (T.symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c))).fderiv
  have h9 := h8 (T.symm x)
  rw [(hψ _).fderiv, hψc] at h9
  rw [e]
  refine (Eq.trans_le ?_ h9).trans ?_
  · simp
  · refine (mul_le_mul_of_nonneg_left (hn' x) (by positivity)).trans ?_
    calc
      _ = ε * √r * ‖x‖ / S := by ring
      _ ≤ _ := div_le_self (by positivity) hS1

end SeibergWitten.VortexPosition
