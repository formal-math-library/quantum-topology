/-
The spinor over the fibres of a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.RadialGauge
import Canon.Lemmas.SeibergWitten.ZeroLine.SecondPart
import Canon.Lemmas.SeibergWitten.ZeroLine.Solution

/-!
# The second part of the spinor near a line of zeros

Consider a solution of the Seiberg-Witten equations near a line of zeros, over a fibre on which the
product of the two parts of the spinor is nearly `m z̄`.  In the radial gauge of the fibre the parts
have bounded derivatives.  So the second part is bounded below.

## Main result

* `SeibergWitten.ZeroLine.exists_le_norm_snd_of_isAlongZeros`
-/

open Complex EmbeddedContact Metric SeibergWitten.VortexLine Set StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c K δ R : ℝ} {m : ℂ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}

/-- The radial gauge of a fibre. -/
private theorem exists_gauge (hA : ContDiffOn ℝ ∞ A (ball 0 R)) {b : ℂ} (hb : ‖b‖ < R) {C r : ℝ}
    (hr : r < R) (hC : ∀ z : ℂ, ‖z‖ ≤ r → |connectionCurvature A (b, z) (0, 1) (0, I)| ≤ C) :
    ∃ φ : ℂ → ℝ, DifferentiableOn ℝ φ (ball 0 R) ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∀ x : ℂ,
      |A (b, z) (0, x) - fderiv ℝ φ z x| ≤ C * ‖z‖ * ‖x‖ := by
  let q (z : ℂ) : ℂ := A (b, z) (0, 1) + I * A (b, z) (0, I)
  have hbz {z : ℂ} (hz : ‖z‖ < R) : (b, z) ∈ ball (0 : ℂ × ℂ) R :=
    mem_ball_zero_iff.2 (max_lt hb hz)
  have hA' {z : ℂ} (hz : ‖z‖ < R) : ContDiffAt ℝ ∞ A (b, z) :=
    hA.contDiffAt (isOpen_ball.mem_nhds (hbz hz))
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => q p.2) {p | ‖p.2‖ < R} := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => A (b, p.2)) p :=
      (hA' hp).comp p (contDiffAt_const.prodMk contDiffAt_snd)
    exact ((ofRealCLM.contDiff.contDiffAt.comp p (h1.clm_apply contDiffAt_const)).add
      (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p
        (h1.clm_apply contDiffAt_const)))).contDiffWithinAt
  have h2 {z : ℂ} (hz : ‖z‖ < R) : DifferentiableAt ℝ
      (fun p : ℝ × ℂ => rayIntegral (fun _ => q) p.1 p.2) (0, z) :=
    ((contDiffOn_rayIntegral hq).contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      hz)).differentiableAt (by simp)
  refine ⟨rayIntegral (fun _ => q) 0, fun z hz => ((h2 (mem_ball_zero_iff.1 hz)).comp z
    ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).differentiableWithinAt,
    fun z hz x => ?_⟩
  have hzR := hz.trans_lt hr
  have h3 := sub_fderiv_rayIntegral (q := fun _ => q) (t := 0) hq hzR x
  rw [(fderiv_apply_pair (h2 hzR) x).1] at h3
  have h4 : (conj x * q z).re = A (b, z) (0, x) := by
    have h5 : ((0, x) : ℂ × ℂ) = x.re • (0, 1) + x.im • (0, I) := by
      ext <;> simp
    rw [h5, map_add, map_smul, map_smul]
    simp [q]
  have h5 (y : ℂ) (hy : ‖y‖ ≤ r) : 2 * (wirtinger q y).im =
      connectionCurvature A (b, y) (0, 1) (0, I) := by
    have h6 : HasFDerivAt (fun z => A (b, z)) ((fderiv ℝ A (b, y)).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)) y :=
      ((hA' (hy.trans_lt hr)).differentiableAt (by simp)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right b y)
    have h7 (v : ℂ) : fderiv ℝ q y v =
        fderiv ℝ A (b, y) (0, v) (0, 1) + I * fderiv ℝ A (b, y) (0, v) (0, I) := by
      have h8 (u : ℂ × ℂ) := ofRealCLM.hasFDerivAt.comp y (h6.clm_apply (hasFDerivAt_const u y))
      refine (congrArg (· v) ((h8 (0, 1)).add ((h8 (0, I)).const_mul I)).fderiv).trans ?_
      simp
    rw [wirtinger, h7, h7, connectionCurvature]
    simp
    ring
  have h6 : ‖∫ r in (0 : ℝ)..1, r * (2 * (wirtinger q (r * z)).im)‖ ≤ C * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have h7 : ‖(t : ℂ) * z‖ ≤ r := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
    rw [h5 _ h7, norm_mul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hC _ h7)
  have h7 : |(conj x * (I * z)).re| ≤ ‖z‖ * ‖x‖ := by
    refine (abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_I, one_mul, mul_comm]
  rw [h4] at h3
  rw [h3, abs_mul, mul_comm, mul_assoc]
  rw [sub_zero, abs_one, mul_one] at h6
  exact mul_le_mul h6 h7 (abs_nonneg _) ((norm_nonneg _).trans h6)

/-- In the radial gauge sections with bounded covariant derivatives are Lipschitz. -/
private theorem norm_sub_le {φ : ℂ → ℝ} (hφ : DifferentiableOn ℝ φ (ball 0 R)) {η : ℂ × ℂ → ℂ}
    (hη : ContDiffOn ℝ ∞ η (ball 0 R)) {b : ℂ} (hb : ‖b‖ < R) {C D M r : ℝ} (hr : r < R)
    (hC : ∀ z : ℂ, ‖z‖ ≤ r → ∀ x : ℂ, |A (b, z) (0, x) - fderiv ℝ φ z x| ≤ C * ‖x‖)
    (hD : ∀ z : ℂ, ‖z‖ ≤ r → ‖η (b, z)‖ ≤ M ∧ ∀ x : ℂ,
      ‖covariantDeriv A η (b, z) (0, x)‖ ≤ D * ‖x‖) {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖exp (I * φ x) * η (b, x) - exp (I * φ y) * η (b, y)‖ ≤ (D + C * M) * ‖x - y‖ := by
  have h1 (z : ℂ) (hz : ‖z‖ ≤ r) := (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hz.trans_lt hr)))).hasFDerivAt)).const_mul I
  have h2 (z : ℂ) (hz : ‖z‖ ≤ r) : HasFDerivAt (fun z => η (b, z))
      ((fderiv ℝ η (b, z)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) z :=
    ((hη.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      (max_lt hb (hz.trans_lt hr))))).differentiableAt (by simp)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right b z)
  refine (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((h1 z (mem_closedBall_zero_iff.1 hz)).cexp.mul
      (h2 z (mem_closedBall_zero_iff.1 hz))).hasFDerivWithinAt) (fun z hz => ?_)
    (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx)
  have hz' := mem_closedBall_zero_iff.1 hz
  obtain ⟨h3, h4⟩ := hD z hz'
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC z hz' 1)
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (h4 1)
  have hM0 := (norm_nonneg _).trans h3
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h5 : ‖exp (I * φ z)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
  have h6 : ‖exp (I * φ z) * (covariantDeriv A η (b, z) (0, v) -
      I * (A (b, z) (0, v) - fderiv ℝ φ z v : ℝ) * η (b, z))‖ ≤ (D + C * M) * ‖v‖ := by
    rw [norm_mul, h5, one_mul]
    refine (norm_sub_le_of_le (h4 v) ?_).trans_eq (by ring : D * ‖v‖ + C * ‖v‖ * M = _)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul (hC z hz' v) h3 (norm_nonneg _) (by positivity)
  refine (congrArg norm ?_).trans_le h6
  rw [covariantDeriv]
  simp
  ring

/-- **The second part of the spinor** has no zeros over the fibres on which the product of the two
parts is nearly `m z̄`. -/
theorem exists_le_norm_snd_of_isAlongZeros {r : ℝ} (hm : m ≠ 0) (hK : 0 < K) (hr : K < r) :
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ ∀ {δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {α β : ℂ × ℂ → ℂ}, IsAlongZeros κ c m K δ R w A α β → r < R → ∀ b : ℂ, ‖b‖ < R →
        (∀ z : ℂ, ‖z‖ ≤ r → ‖conj (α (b, z)) * β (b, z) - m * conj z‖ ≤ ε) →
          ∀ z : ℂ, ‖z‖ ≤ r → δ₀ ≤ ‖β (b, z)‖ := by
  have hr0 : 0 < r := hK.trans hr
  set N : ℝ := K * (1 + r)
  set Λ : ℝ := N + N * r * (1 + N)
  set L : ℝ := 2 + N + Λ * r
  have hN : 0 < N := by positivity
  have hΛ : 0 < Λ := by positivity
  have hL : 0 < L := by positivity
  set t : ℝ := r / L
  have ht : 0 < t := by positivity
  have htL : t * L = r := div_mul_cancel₀ r hL.ne'
  obtain ⟨ε, δ₀, hε, hδ₀, h0⟩ := exists_le_norm_second (m := t * m) (K := L)
    (mul_ne_zero (ofReal_ne_zero.2 ht.ne') hm) hL
  refine ⟨ε, δ₀, hε, hδ₀, fun {δ R w A α β} h hrR b hb hQ z hz => ?_⟩
  obtain ⟨c', hs, -⟩ := h.exists_isSolutionOn
  obtain ⟨ξ, hξ, hξα⟩ := h.exists_phase
  have hbz {z : ℂ} (hz : ‖z‖ ≤ r) : (b, z) ∈ ball (0 : ℂ × ℂ) R :=
    mem_ball_zero_iff.2 (max_lt hb (hz.trans_lt hrR))
  have hzN {z : ℂ} (hz : ‖z‖ ≤ r) : K * (1 + ‖z‖) ≤ N :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  have hx (x : ℂ) : ‖((0, x) : ℂ × ℂ)‖ = ‖x‖ := by simp [Prod.norm_def]
  obtain ⟨φ, hφ, hφA⟩ := exists_gauge (C := N) hs.contDiffOn_form hb hrR fun z hz => by
    refine (h.abs_curvature_le _ (hbz hz) _ _).trans ?_
    rw [hx, hx, norm_one, norm_I, mul_one, mul_one]
    exact hzN hz
  have hA (z : ℂ) (hz : ‖z‖ ≤ r) (x : ℂ) : |A (b, z) (0, x) - fderiv ℝ φ z x| ≤ N * r * ‖x‖ :=
    (hφA z hz x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hN.le)
      (norm_nonneg x))
  have hη (z : ℂ) (hz : ‖z‖ ≤ r) : ‖α (b, z)‖ ≤ 1 + N ∧ ‖β (b, z)‖ ≤ 1 + N := by
    have h1 := (h.norm_sq_le _ (hbz hz)).trans (hzN hz)
    constructor <;> nlinarith [sq_nonneg (‖α (b, z)‖ - 1), sq_nonneg (‖β (b, z)‖ - 1)]
  have hD (z : ℂ) (hz : ‖z‖ ≤ r) (x : ℂ) : ‖covariantDeriv A α (b, z) (0, x)‖ ≤ N * ‖x‖ ∧
      ‖covariantDeriv A β (b, z) (0, x)‖ ≤ N * ‖x‖ := by
    have h1 := h.norm_covariantDeriv_le _ (hbz hz) (0, x)
    rw [hx] at h1
    exact h1.imp (·.trans (mul_le_mul_of_nonneg_right (hzN hz) (norm_nonneg x)))
      (·.trans (mul_le_mul_of_nonneg_right (hzN hz) (norm_nonneg x)))
  have h1 (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) L) : ‖(t : ℂ) * x‖ ≤ r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le, ← htL]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) ht.le
  have h2 (x y : ℂ) : Λ * ‖(t : ℂ) * x - t * y‖ ≤ L * ‖x - y‖ := by
    rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg ht.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h3 : Λ * t * L = Λ * r := by rw [mul_assoc, htL]
    have h4 : 0 < Λ * t := by positivity
    have h5 : 0 < Λ * r := by positivity
    nlinarith
  have h3 (x : ℝ) : ‖exp (I * x)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
  have h4 (x : ℂ) (hx : x ∈ sphere (0 : ℂ) L) : ‖(t : ℂ) * x‖ = r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.1 hx, htL]
  have h5 := h0 (fun x => exp (I * φ (t * x)) * α (b, t * x))
    (fun x => exp (I * φ (t * x)) * β (b, t * x)) (fun x => ξ (b, t * x) + φ (t * x))
    (fun x hx => ⟨?_, ?_, fun y hy => ⟨?_, ?_⟩⟩) ?_ (fun x hx => ?_) ((t : ℂ)⁻¹ * z) ?_
  · rwa [mul_inv_cancel_left₀ (ofReal_ne_zero.2 ht.ne'), norm_mul, h3, one_mul] at h5
  · rw [norm_mul, h3, one_mul]
    exact (hη _ (h1 x hx)).1.trans (by linarith [mul_pos hΛ hr0])
  · refine (congrArg norm ?_).trans_le (hQ _ (h1 x hx))
    have h6 := conj_mul' (exp (I * φ (t * x)))
    rw [h3, ofReal_one, one_pow] at h6
    rw [map_mul, map_mul, conj_ofReal]
    linear_combination conj (α (b, t * x)) * β (b, t * x) * h6
  · exact (norm_sub_le hφ hs.contDiffOn_first hb hrR hA (fun z hz => ⟨(hη z hz).1,
      fun x => (hD z hz x).1⟩) (h1 x hx) (h1 y hy)).trans (h2 x y)
  · exact (norm_sub_le hφ hs.contDiffOn_second hb hrR hA (fun z hz => ⟨(hη z hz).2,
      fun x => (hD z hz x).2⟩) (h1 x hx) (h1 y hy)).trans (h2 x y)
  · refine ContinuousOn.add (hξ.continuousOn.comp (by fun_prop) fun x hx => ?_)
      (hφ.continuousOn.comp (by fun_prop) fun x hx => ?_)
    · exact ⟨hbz (h4 x hx).le, hr.trans_eq (h4 x hx).symm⟩
    · exact mem_ball_zero_iff.2 ((h4 x hx).trans_lt hrR)
  · have h6 := hξα _ (hbz (h4 x hx).le) (hr.trans_eq (h4 x hx).symm)
    rw [h4 x hx, ← htL] at h6
    rw [norm_mul, h3, one_mul]
    refine mul_left_cancel₀ (ofReal_ne_zero.2 ht.ne') ?_
    push_cast at h6 ⊢
    rw [mul_add, exp_add]
    linear_combination exp (I * φ (t * x)) * h6
  · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht.le,
      inv_mul_le_iff₀ ht, htL]
    exact hz

end SeibergWitten.ZeroLine
