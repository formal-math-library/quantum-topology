/-
Solutions of the Seiberg-Witten equations in boxes, in other coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic
import Canon.Lemmas.SeibergWitten.VortexPosition.TestFunctions

/-!
# Vortex sections in other coordinates

The properties of solutions of the Seiberg-Witten equations in boxes do not depend on the
coordinates, up to the constants.

## Main results

* `SeibergWitten.VortexPosition.apply_le_trace`: forms that are nearly positive on complex lines are
  bounded on them by their trace.
* `SeibergWitten.VortexPosition.exists_isVortexSection_comp`: other coordinates.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- A two-form that is nearly positive on complex lines is bounded on them by its trace. -/
theorem apply_le_trace {T : LinearMap.BilinForm ℝ (ℂ × ℂ)} (hT : ∀ x y, T y x = -T x y)
    {J : ℂ × ℂ →L[ℝ] ℂ × ℂ} {k : ℝ} (hJ : ∀ x, J (J x) = -x)
    (hi : ∀ x, ‖J x - I • x‖ ≤ ‖x‖ / 8) (hk : 0 ≤ k) (hp : ∀ x, -(k * ‖x‖ ^ 2) ≤ T x (J x))
    (x : ℂ × ℂ) : T x (J x) ≤
      (7 * (T (1, 0) (J (1, 0)) + T (0, 1) (J (0, 1))) + 34 * k) * ‖x‖ ^ 2 := by
  set B : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
    (1 / 2 : ℝ) • (T.compl₂ J.toLinearMap + (T.compl₂ J.toLinearMap).flip) + k • euclid
  have hB (x : ℂ × ℂ) : B x x = T x (J x) + k * euclid x x := by
    change 1 / 2 * (T x (J x) + T x (J x)) + k * euclid x x = _
    ring
  have hB0 (x : ℂ × ℂ) : 0 ≤ B x x := by
    rw [hB]
    nlinarith [hp x, sq_norm_le_euclid x]
  set H := B (1, 0) (1, 0) + B (I, 0) (I, 0) + B (0, 1) (0, 1) + B (0, I) (0, I) with hH
  have hH0 : 0 ≤ H := by linarith [hB0 (1, 0), hB0 (I, 0), hB0 (0, 1), hB0 (0, I)]
  have htr (x : ℂ × ℂ) : B x x ≤ 2 * ‖x‖ ^ 2 * H :=
    (apply_self_le_trace hB0 x).trans (mul_le_mul_of_nonneg_right (euclid_le x) hH0)
  have hb (b : ℂ × ℂ) (hb : ‖b‖ = 1) :
      B b b + B (I • b) (I • b) ≤ 3 * T b (J b) + 29 / 4 * k + H / 16 := by
    have h₁ := hi b
    have h₂ := norm_add_le (J b - I • b) (I • b)
    rw [sub_add_cancel, norm_smul, norm_I] at h₂
    have h₃ : B (J b) (J b) = T b (J b) + k * euclid (J b) (J b) := by
      rw [hB, hJ, map_neg, hT b (J b), neg_neg]
    have h₄ : k * euclid (J b) (J b) ≤ k * (81 / 32) :=
      mul_le_mul_of_nonneg_left ((euclid_le _).trans (by nlinarith [norm_nonneg (J b)])) hk
    have h₅ : k * euclid b b ≤ k * 2 :=
      mul_le_mul_of_nonneg_left ((euclid_le _).trans (by simp [hb])) hk
    have h₆ : B (J b - I • b) (J b - I • b) ≤ H / 32 :=
      (htr _).trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h₁.trans_eq (by rw [hb])) 2])
    have h₇ := hB0 (J b + (J b - I • b))
    have h₈ : B (I • b) (I • b) = 2 * B (J b) (J b) + 2 * B (J b - I • b) (J b - I • b) -
        B (J b + (J b - I • b)) (J b + (J b - I • b)) := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      ring
    rw [h₈, hB b]
    linarith
  have h₁ := hb (1, 0) (by simp)
  have h₂ := hb (0, 1) (by simp)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h₁ h₂
  have h₃ := hp (1, 0)
  have h₄ := hp (0, 1)
  simp only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
    one_pow, mul_one] at h₃ h₄
  have h₅ := mul_nonneg hk ((sq_nonneg _).trans (sq_norm_le_euclid x))
  have h₆ : 2 * H ≤ 7 * (T (1, 0) (J (1, 0)) + T (0, 1) (J (0, 1))) + 34 * k := by linarith
  calc T x (J x) ≤ B x x := by linarith [hB x]
    _ ≤ 2 * H * ‖x‖ ^ 2 := (htr x).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₆ (sq_nonneg _)

section Change

variable {J J' L L' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K K' r : ℝ} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {ψ : ℂ × ℂ → ℂ × ℂ}

namespace IsChange

/-- The curvature in other coordinates. -/
theorem connectionCurvature_eq (hψ : IsChange ψ K) (hA : ContDiffOn ℝ ∞ A (ball 0 1)) {p : ℂ × ℂ}
    (hp : p ∈ ball 0 2) (x y : ℂ × ℂ) :
    connectionCurvature (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) p x y =
      connectionCurvature A (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y) :=
  connectionCurvature_comp ((hA.contDiffAt (isOpen_ball.mem_nhds (hψ.mem_ball hp))).differentiableAt
    (by simp)) ((hψ.contDiffAt hp).of_le (WithTop.coe_le_coe.2 le_top)) x y

/-- Bounds of two-forms in other coordinates. -/
theorem mul_norm_mul_norm_le (hψ : IsChange ψ K) {p : ℂ × ℂ} (hp : p ∈ ball 0 2)
    (hK' : K ^ 3 ≤ K') {c : ℝ} (hc : 0 ≤ c) (x y : ℂ × ℂ) :
    K * c * ‖fderiv ℝ ψ p x‖ * ‖fderiv ℝ ψ p y‖ ≤ K' * c * ‖x‖ * ‖y‖ := by
  have hK := hψ.one_le
  calc K * c * ‖fderiv ℝ ψ p x‖ * ‖fderiv ℝ ψ p y‖ ≤ K * c * (K * ‖x‖) * (K * ‖y‖) := by
        gcongr <;> exact hψ.norm_fderiv_apply_le hp _
    _ = K ^ 3 * c * ‖x‖ * ‖y‖ := by ring
    _ ≤ K' * c * ‖x‖ * ‖y‖ := by gcongr

/-- **Vortex sections in other coordinates.** -/
theorem isVortexSection_comp (hψ : IsChange ψ K) (hJ' : IsNearlyStandard J' K (ball 0 2))
    (hJ : ∀ p ∈ ball 0 2, ∀ x, fderiv ℝ ψ p (J' p x) = J (ψ p) (fderiv ℝ ψ p x))
    (hK' : 16 * K ^ 8 ≤ K') (hr : K' ≤ r) (h : IsVortexSection J K r (ball 0 1) w A) :
    IsVortexSection J' K' r (ball 0 2) (fun p => w (ψ p))
      fun p => (A (ψ p)).comp (fderiv ℝ ψ p) := by
  have hK := hψ.one_le
  have hpow (n : ℕ) (hn : n ≤ 8) : 16 * K ^ n ≤ K' :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hn) (by norm_num)).trans hK'
  have hK₀ : 16 ≤ K' := by simpa using hpow 0 (by norm_num)
  have hK₂ : K ^ 2 ≤ K' := by nlinarith [hpow 2 (by norm_num)]
  have hK₃ : K ^ 3 ≤ K' := by nlinarith [hpow 3 (by norm_num), pow_pos (one_pos.trans_le hK) 3]
  have hK'0 : 0 ≤ K' := by linarith
  have hr0 : 0 < r := by linarith
  have hψm : MapsTo ψ (ball 0 2) (ball 0 1) := fun p hp => hψ.mem_ball hp
  have hw (p) (hp : p ∈ ball 0 2) (x : ℂ × ℂ) :
      covariantDeriv (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) (fun q => w (ψ q)) p x =
        covariantDeriv A w (ψ p) (fderiv ℝ ψ p x) :=
    covariantDeriv_comp ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
      (hψm hp))).differentiableAt (by simp)) ((hψ.contDiffAt hp).differentiableAt (by simp)) x
  have hF := fun p hp => hψ.connectionCurvature_eq h.contDiffOn_form (p := p) hp
  have hle (p) (hp : p ∈ ball 0 2) (c : ℝ) (hc : 0 ≤ c) (x : ℂ × ℂ) :
      K * c * ‖fderiv ℝ ψ p x‖ ≤ K' * c * ‖x‖ :=
    calc K * c * ‖fderiv ℝ ψ p x‖ ≤ K * c * (K * ‖x‖) := by
          gcongr
          exact hψ.norm_fderiv_apply_le hp x
      _ = K ^ 2 * c * ‖x‖ := by ring
      _ ≤ K' * c * ‖x‖ := by gcongr
  constructor
  · exact h.contDiffOn.comp hψ.contDiffOn hψm
  · exact (h.contDiffOn_form.comp hψ.contDiffOn hψm).clm_comp
      (hψ.contDiffOn.fderiv_of_isOpen isOpen_ball (by simp))
  · exact fun p hp => h.norm_le _ (hψm hp)
  · intro p hp x
    rw [hw p hp]
    exact (h.norm_covariantDeriv_le _ (hψm hp) _).trans (hle p hp _ (Real.sqrt_nonneg r) x)
  · intro p hp x
    rw [hw p hp, hw p hp, hJ p hp]
    exact (h.norm_sub_le _ (hψm hp) _).trans (by simpa using hle p hp 1 zero_le_one x)
  · intro p hp x y
    rw [hF p hp]
    exact (h.abs_curvature_le _ (hψm hp) _ _).trans (hψ.mul_norm_mul_norm_le hp hK₃ hr0.le x y)
  · intro p hp x
    rw [hF p hp, hJ p hp]
    have := hψ.mul_norm_mul_norm_le hp hK₃ (Real.sqrt_nonneg r) x x
    refine (h.curvature_le _ (hψm hp) _).trans (le_trans (le_of_eq ?_) (this.trans_eq ?_)) <;> ring
  · intro p hp x y
    rw [hF p hp, hF p hp, hJ p hp, hJ p hp]
    exact (h.abs_curvature_sub_le _ (hψm hp) _ _).trans
      (hψ.mul_norm_mul_norm_le hp hK₃ (Real.sqrt_nonneg r) x y)
  · intro p hp
    let F := fderiv ℝ A (ψ p)
    let M := fderiv ℝ ψ p
    let T : LinearMap.BilinForm ℝ (ℂ × ℂ) := (F.bilinearComp M M).flip.toLinearMap₁₂ -
      (F.bilinearComp M M).toLinearMap₁₂
    have hT (x y : ℂ × ℂ) : connectionCurvature A (ψ p) (M x) (M y) = -T x y :=
      (neg_sub _ _).symm
    have hTJ (x : ℂ × ℂ) : T x (J' p x) = -connectionCurvature A (ψ p) (M x) (J (ψ p) (M x)) := by
      rw [← hJ p hp, hT, neg_neg]
    have hneg (x : ℂ × ℂ) : -(K ^ 3 * √r * ‖x‖ ^ 2) ≤ T x (J' p x) := by
      rw [hTJ]
      refine neg_le_neg ((h.curvature_le _ (hψm hp) _).trans ?_)
      have := hψ.mul_norm_mul_norm_le hp le_rfl (Real.sqrt_nonneg r) x x
      exact (this.trans_eq' (by ring)).trans_eq (by ring)
    have htr := apply_le_trace (T := T) (J := J' p) (k := K ^ 3 * √r)
      (fun x y => (neg_sub _ _).symm)
      (hJ'.apply_apply p hp) (hJ'.norm_sub_smul_le p hp) (by positivity) hneg
    have h₁ := hneg (1, 0)
    have h₂ := hneg (0, 1)
    simp only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one,
      max_eq_right zero_le_one, one_pow, mul_one] at h₁ h₂
    obtain ⟨e, he, he'⟩ := hψ.exists_equiv hp
    have hv (x : ℂ × ℂ) (hx : ‖x‖ = 1) : -connectionCurvature A (ψ p) x (J (ψ p) x) ≤
        (7 * (T (1, 0) (J' p (1, 0)) + T (0, 1) (J' p (0, 1))) + 34 * (K ^ 3 * √r)) * K ^ 2 := by
      have h₃ := hTJ (e.symm x)
      rw [show M (e.symm x) = x by simp [M, he]] at h₃
      rw [← h₃]
      refine (htr _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · exact pow_le_pow_left₀ (norm_nonneg _) ((he' x).trans_eq (by rw [hx, mul_one])) 2
      · have : 0 ≤ K ^ 3 * √r := by positivity
        linarith
    have h₃ := hv (1, 0) (by simp)
    have h₄ := hv (0, 1) (by simp)
    have h₅ := h.le_neg_curvature _ (hψm hp)
    have h₆ : 0 ≤ (K' - 14 * K ^ 3) *
        (T (1, 0) (J' p (1, 0)) + T (0, 1) (J' p (0, 1)) + 2 * (K ^ 3 * √r)) :=
      mul_nonneg (by nlinarith [hpow 3 (by norm_num)]) (by linarith)
    have h₇ : 0 ≤ √r * (K' ^ 2 - 2 * K ^ 3 * K' - K ^ 2 - 40 * K ^ 6) :=
      mul_nonneg (Real.sqrt_nonneg r) (by
        have h₈ := pow_le_pow_right₀ hK (show 2 ≤ 6 by norm_num)
        nlinarith [hpow 3 (by norm_num), pow_pos (one_pos.trans_le hK) 3])
    have h₈ := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (zero_le_one.trans hK)
    rw [hF p hp, hF p hp, hT, hT]
    linarith
  · intro p hp hwp
    have hs : 0 < √r := Real.sqrt_pos.2 hr0
    have hs₄ : 4 * K ^ 4 ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
    have h₁ : 2 * K ^ 2 / √r ≤ K' / √r := by
      gcongr
      nlinarith [hpow 2 (by norm_num)]
    have h₂ : 2 * K ^ 2 / √r ≤ 1 / (2 * K ^ 2) := by
      rw [div_le_div_iff₀ hs (by positivity)]
      nlinarith
    have h₃ := hψ.closedBall_subset_image (by positivity) h₂
      ((closedBall_subset_closedBall h₁).trans hp)
    rw [show 2 * K ^ 2 / √r / (2 * K) = K / √r by field_simp] at h₃
    have hp0 : p ∈ ball (0 : ℂ × ℂ) 2 := hp (mem_closedBall_self (by positivity))
    have h₄ : K / √r ≤ 1 / K := by
      rw [div_le_div_iff₀ hs (one_pos.trans_le hK)]
      nlinarith [pow_le_pow_right₀ hK (show 2 ≤ 4 by norm_num)]
    obtain ⟨q, hq, hwq⟩ := h.exists_norm_sq_lt (ψ p)
      ((closedBall_subset_closedBall h₄).trans (hψ.closedBall_subset p hp0)) hwp
    obtain ⟨q', hq', rfl⟩ := h₃ hq
    exact ⟨q', closedBall_subset_closedBall h₁ hq', hwq⟩

/-- The length of the section and the curvature far from the zeros, in other coordinates. -/
theorem le_exp_comp (hψ : IsChange ψ K) (hK' : 16 * K ^ 8 ≤ K') (hr : K' ≤ r)
    (h : IsVortexSection J K r (ball 0 1) w A) (ht : HasSmallTorsion J K r (ball 0 1) w A)
    {p : ℂ × ℂ} {s : ℝ} (hs : 0 ≤ s) (hp : closedBall p s ⊆ ball 0 2)
    (hw : ∀ q ∈ closedBall p s, 3 / 4 ≤ ‖w (ψ q)‖ ^ 2) :
    1 - ‖w (ψ p)‖ ^ 2 ≤ K' * (Real.exp (-(√r * s / K')) + 1 / r) ∧
      ∀ x y, |connectionCurvature (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) p x y| ≤
        K' * (r * Real.exp (-(√r * s / K')) + 1) * ‖x‖ * ‖y‖ := by
  have hK := hψ.one_le
  have hpow (n : ℕ) (hn : n ≤ 8) : 16 * K ^ n ≤ K' :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hn) (by norm_num)).trans hK'
  have hK₀ : 16 ≤ K' := by simpa using hpow 0 (by norm_num)
  have hK₁ : K ≤ K' := by linarith [hpow 1 (by norm_num)]
  have hK₃ : K ^ 3 ≤ K' := by nlinarith [hpow 3 (by norm_num), pow_pos (one_pos.trans_le hK) 3]
  have hr0 : 0 < r := by linarith
  have hp0 := hp (mem_closedBall_self hs)
  have hs2 : s < 2 := by
    have h₁ (c : ℝ) (hc : |c| = s) : ‖p + c • ((1 : ℂ), (0 : ℂ))‖ < 2 := by
      refine mem_ball_zero_iff.1 (hp (mem_closedBall_iff_norm.2 ?_))
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hc]
      simp
    have h₂ := _root_.norm_sub_le (p + s • ((1 : ℂ), (0 : ℂ))) (p + (-s) • ((1 : ℂ), (0 : ℂ)))
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at h₂
    simp only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at h₂
    linarith [h₁ s (abs_of_nonneg hs), h₁ (-s) (by rw [abs_neg, abs_of_nonneg hs])]
  set t := min s (1 / (2 * K ^ 2)) with ht'
  have ht0 : 0 ≤ t := le_min hs (by positivity)
  have hst : closedBall p t ⊆ closedBall p s := closedBall_subset_closedBall (min_le_left _ _)
  have h₁ := hψ.closedBall_subset_image ht0 (min_le_right _ _) (hst.trans hp)
  have h₂ := ht.le_exp (ψ p) (t / (2 * K)) (by positivity)
    (h₁.trans (image_subset_iff.2 fun q hq => hψ.mem_ball (hp (hst hq)))) fun q hq => by
      obtain ⟨q', hq', rfl⟩ := h₁ hq
      exact hw q' (hst hq')
  have h₃ : Real.exp (-(√r * (t / (2 * K)) / K)) ≤ Real.exp (-(√r * s / K')) := by
    have h₄ : s * (2 * K ^ 2) / K' ≤ t := by
      refine le_min ?_ ?_
      · rw [div_le_iff₀ (by linarith)]
        gcongr
        nlinarith [hpow 2 (by norm_num)]
      · rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [hpow 4 (by norm_num), pow_pos (one_pos.trans_le hK) 4]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc √r * s / K' = √r * (s * (2 * K ^ 2) / K') / (2 * K ^ 2) := by field_simp
      _ ≤ √r * t / (2 * K ^ 2) := by gcongr
      _ = √r * (t / (2 * K)) / K := by field_simp
  refine ⟨h₂.1.trans (by gcongr), fun x y => ?_⟩
  rw [hψ.connectionCurvature_eq h.contDiffOn_form hp0]
  refine (h₂.2 _ _).trans ((hψ.mul_norm_mul_norm_le hp0 hK₃ (by positivity) x y).trans ?_)
  gcongr

/-- **The vortex equation for the trace** in other coordinates. -/
theorem hasVortexTrace_comp (hψ : IsChange ψ K)
    (hL : ∀ p ∈ ball 0 2, ∀ x, fderiv ℝ ψ p (L' p x) = L (ψ p) x) (hK' : 16 * K ^ 8 ≤ K')
    (hr : K' ≤ r) (h : IsVortexSection J K r (ball 0 1) w A)
    (ht : HasVortexTrace L K r (ball 0 1) w A) :
    HasVortexTrace L' K' r (ball 0 2) (fun p => w (ψ p))
      fun p => (A (ψ p)).comp (fderiv ℝ ψ p) := by
  have hK := hψ.one_le
  have hpow (n : ℕ) (hn : n ≤ 8) : 16 * K ^ n ≤ K' :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hn) (by norm_num)).trans hK'
  have hK₀ : 16 ≤ K' := by simpa using hpow 0 (by norm_num)
  have hK₂ : K ^ 2 ≤ K' := by nlinarith [hpow 2 (by norm_num)]
  have hr0 : 0 < r := by linarith
  intro p hp
  obtain ⟨h₁, h₂⟩ := ht (ψ p) (hψ.mem_ball hp)
  have hL' (x : ℂ × ℂ) : ‖L' p x‖ ≤ K ^ 2 * ‖x‖ :=
    calc ‖L' p x‖ ≤ K * ‖L (ψ p) x‖ := hL p hp x ▸ hψ.le_norm p hp (L' p x)
      _ ≤ K * (K * ‖x‖) := by
          gcongr
          exact (h₁ x).2
      _ = K ^ 2 * ‖x‖ := by ring
  refine ⟨fun x => ⟨?_, (hL' x).trans (by gcongr)⟩, fun q hq => ?_⟩
  · calc ‖x‖ ≤ K * ‖fderiv ℝ ψ p (L' p x)‖ := by
          rw [hL p hp]
          exact (h₁ x).1
      _ ≤ K * (K * ‖L' p x‖) := by
          gcongr
          exact hψ.norm_fderiv_apply_le hp _
      _ = K ^ 2 * ‖L' p x‖ := by ring
      _ ≤ K' * ‖L' p x‖ := by gcongr
  · have h₃ (x y : ℂ × ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
        |connectionCurvature (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) q (L' p x) (L' p y) -
          connectionCurvature A (ψ q) (L (ψ p) x) (L (ψ p) y)| ≤ 2 * K ^ 7 * (r * ‖q - p‖) := by
      have hd (x : ℂ × ℂ) (hx : ‖x‖ = 1) :
          ‖fderiv ℝ ψ q (L' p x) - L (ψ p) x‖ ≤ K ^ 3 * ‖q - p‖ :=
        calc ‖fderiv ℝ ψ q (L' p x) - L (ψ p) x‖ = ‖(fderiv ℝ ψ q - fderiv ℝ ψ p) (L' p x)‖ := by
              rw [sub_apply, hL p hp]
          _ ≤ K * ‖q - p‖ * (K ^ 2 * ‖x‖) := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (hψ.norm_fderiv_sub_le hp hq) (hL' x) (norm_nonneg _) (by positivity))
          _ = K ^ 3 * ‖q - p‖ := by rw [hx]; ring
      have hy' : ‖fderiv ℝ ψ q (L' p y)‖ ≤ K ^ 3 := (hψ.norm_fderiv_apply_le hq _).trans
        ((mul_le_mul_of_nonneg_left (hL' y) (by positivity)).trans_eq (by rw [hy]; ring))
      have hx' : ‖L (ψ p) x‖ ≤ K ^ 3 := (h₁ x).2.trans
        (by rw [hx, mul_one]; exact le_self_pow₀ hK (by norm_num))
      have hc (a b : ℂ × ℂ) (c d : ℝ) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
          |connectionCurvature A (ψ q) a b| ≤ K * r * c * d := by
        have hc := (norm_nonneg a).trans ha
        exact (h.abs_curvature_le _ (hψ.mem_ball hq) a b).trans (by gcongr)
      have h₃ := hc _ _ _ _ (hd x hx) hy'
      have h₄ := hc _ _ _ _ hx' (hd y hy)
      rw [hψ.connectionCurvature_eq h.contDiffOn_form hq]
      refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring)))
      simp only [connectionCurvature, map_sub, sub_apply]
      ring_nf
    have h₄ := h₂ (ψ q) (hψ.mem_ball hq)
    have h₅ := h₃ (1, 0) (I, 0) (by simp) (by simp)
    have h₆ := h₃ (0, 1) (0, I) (by simp) (by simp)
    have h₇ : K * (√r + r * ‖ψ q - ψ p‖) ≤ K * √r + K ^ 2 * (r * ‖q - p‖) :=
      calc K * (√r + r * ‖ψ q - ψ p‖) ≤ K * (√r + r * (K * ‖q - p‖)) := by
            gcongr
            exact hψ.norm_sub_le hp hq
        _ = _ := by ring
    rw [abs_le] at h₄ h₅ h₆ ⊢
    have h₈ : K * √r + K ^ 2 * (r * ‖q - p‖) + 4 * K ^ 7 * (r * ‖q - p‖) ≤
        K' * (√r + r * ‖q - p‖) := by
      have h₉ : K ^ 2 + 4 * K ^ 7 ≤ K' := by
        nlinarith [hpow 7 (by norm_num), pow_le_pow_right₀ hK (show 2 ≤ 7 by norm_num),
          pow_pos (one_pos.trans_le hK) 7]
      have h₁₀ : K ≤ K' := by linarith [hpow 1 (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right h₁₀ (Real.sqrt_nonneg r),
        mul_le_mul_of_nonneg_right h₉ (show 0 ≤ r * ‖q - p‖ by positivity)]
    constructor <;> linarith

end IsChange

/-- **The part of type `(0, 2)` of the curvature** in other coordinates. -/
theorem exists_hasSmallTorsion_comp (K : ℝ) : ∃ C, ∀ {K' r J J' w A ψ}, C ≤ K' → K' ≤ r →
    IsChange ψ K → IsNearlyStandard J K (ball 0 1) →
    (∀ p ∈ ball 0 2, ∀ x, fderiv ℝ ψ p (J' p x) = J (ψ p) (fderiv ℝ ψ p x)) →
    IsVortexSection J K r (ball 0 1) w A → HasSmallTorsion J K r (ball 0 1) w A →
    HasSmallTorsion J' K' r (ball 0 2) (fun p => w (ψ p))
      fun p => (A (ψ p)).comp (fderiv ℝ ψ p) := by
  obtain ⟨C, hC, hG⟩ := exists_abs_integral_le K
  refine ⟨max C (16 * K ^ 8), fun {K' r J J' w A ψ} hK' hr hψ hJ hJJ h ht => ?_⟩
  have hK := hψ.one_le
  have hCK := (le_max_left _ _).trans hK'
  have hKK := (le_max_right _ _).trans hK'
  have hr0 : 0 < r := by
    have := pow_le_pow_right₀ hK (show 0 ≤ 8 by norm_num)
    linarith
  have hψm : MapsTo ψ (ball 0 2) (ball 0 1) := fun p hp => hψ.mem_ball hp
  have hF := fun p hp => hψ.connectionCurvature_eq h.contDiffOn_form (p := p) hp
  have hKr : K / r ≤ K' / r := by
    gcongr
    have := pow_le_pow_right₀ hK (show 1 ≤ 8 by norm_num)
    linarith
  constructor
  · intro p hp
    linarith [ht.le_one_sub (ψ p) (hψm hp)]
  · exact fun p s hs hp hw => hψ.le_exp_comp hKK hr h ht hs hp hw
  · intro f hf hc hs x y
    let F (q : ℂ × ℂ) := fderiv ℝ A q - (fderiv ℝ A q).flip
    let G (q : ℂ × ℂ) := (F q).bilinearComp (J q) (J q) - F q
    have hGc : ContinuousOn G (ball 0 1) := by
      have hA := h.contDiffOn_form.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
      refine continuousOn_clm_apply.2 fun x => continuousOn_clm_apply.2 fun y => ?_
      have hJx (x) := hJ.continuousOn.clm_apply (continuousOn_const (c := x))
      exact (((hA.clm_apply (hJx x)).clm_apply (hJx y)).sub
        ((hA.clm_apply (hJx y)).clm_apply (hJx x))).sub
          (((hA.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
            ((hA.clm_apply continuousOn_const).clm_apply continuousOn_const))
    have hm (c : ℝ) : ContinuousOn (fun q => 1 - ‖w q‖ ^ 2 + c) (ball 0 1) :=
      (continuousOn_const.sub (h.contDiffOn.continuousOn.norm.pow 2)).add continuousOn_const
    have hmψ (c : ℝ) : ContinuousOn (fun p => 1 - ‖w (ψ p)‖ ^ 2 + c) (tsupport f) :=
      ((hm c).comp hψ.contDiffOn.continuousOn hψm).mono hs
    have h₁ := hG hψ hGc (hm (K / r)) (fun q hq => ⟨ht.le_one_sub q hq, by
      nlinarith [sq_nonneg ‖w q‖, hKr.trans ((div_le_one hr0).2 hr)]⟩)
        ht.abs_integral_le hf hc hs x y
    have h₂ (p) : f p * (connectionCurvature (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) p (J' p x)
        (J' p y) - connectionCurvature (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) p x y) =
          f p * G (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y) := by
      by_cases hp : p ∈ tsupport f
      · rw [hF p (hs hp), hF p (hs hp), hJJ p (hs hp), hJJ p (hs hp)]
        rfl
      · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_mul]
    simp only [h₂]
    refine h₁.trans (mul_le_mul (by gcongr) (integral_mono (integrable_add_mul hf hc (hmψ _))
      (integrable_add_mul hf hc (hmψ _)) fun p => by gcongr) (integral_nonneg fun p => ?_) ?_)
    · by_cases hp : p ∈ tsupport f
      · have := ht.le_one_sub _ (hψm (hs hp))
        positivity
      · exact (abs_add_mul_eq_zero hp _).ge
    · have := hC.trans hCK
      positivity

/-- **Other coordinates**: the properties of solutions in boxes do not depend on the coordinates. -/
theorem exists_isVortexSection_comp (K : ℝ) : ∃ K', ∀ r, K' ≤ r → ∀ J J' L L' w A
    (ψ : ℂ × ℂ → ℂ × ℂ), IsNearlyStandard J K (ball 0 1) → IsVortexSection J K r (ball 0 1) w A →
    HasSmallTorsion J K r (ball 0 1) w A → HasVortexTrace L K r (ball 0 1) w A →
    ContDiffOn ℝ ∞ ψ (ball 0 2) → InjOn ψ (ball 0 2) →
    (∀ p ∈ ball (0 : ℂ × ℂ) 2, closedBall (ψ p) (1 / K) ⊆ ball 0 1 ∧
      (∀ x, ‖x‖ ≤ K * ‖fderiv ℝ ψ p x‖) ∧ (∀ x, fderiv ℝ ψ p (J' p x) = J (ψ p) (fderiv ℝ ψ p x)) ∧
      (∀ x, fderiv ℝ ψ p (L' p x) = L (ψ p) x) ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k ψ p‖ ≤ K) →
    IsNearlyStandard J' K (ball 0 2) →
    let w' := fun p => w (ψ p)
    let A' := fun p => (A (ψ p)).comp (fderiv ℝ ψ p)
    IsVortexSection J' K' r (ball 0 2) w' A' ∧ HasSmallTorsion J' K' r (ball 0 2) w' A' ∧
      HasVortexTrace L' K' r (ball 0 2) w' A' := by
  obtain ⟨C, hC⟩ := exists_hasSmallTorsion_comp K
  refine ⟨max C (16 * K ^ 8), fun r hr J J' L L' w A ψ hJ h ht hL hψ hi hψ' hJ' => ?_⟩
  have hc : IsChange ψ K := ⟨hψ, hi, fun p hp => (hψ' p hp).1, fun p hp => (hψ' p hp).2.1,
    fun p hp => (hψ' p hp).2.2.2.2⟩
  have hJJ := fun p hp => (hψ' p hp).2.2.1
  exact ⟨hc.isVortexSection_comp hJ' hJJ (le_max_right _ _) hr h,
    hC (le_max_left _ _) hr hc hJ hJJ h ht,
    hc.hasVortexTrace_comp (fun p hp => (hψ' p hp).2.2.2.1) (le_max_right _ _) hr h hL⟩

end Change

end SeibergWitten.VortexPosition
