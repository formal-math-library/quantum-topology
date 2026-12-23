/-
Solutions near a simple sheet are nearly pullbacks of vortices.
-/
import Canon.Lemmas.Order.DiagonalSequence
import Canon.Lemmas.SeibergWitten.VortexPosition.AdaptedFrame
import Canon.Lemmas.SeibergWitten.VortexPosition.Coordinates
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatMoment

/-!
# Solutions near a simple sheet

A section with one sheet of zeros near `ℂ × {0}` obeys in lengths `1 / √r` the vortex equations up
to small errors, in coordinates centred at the zeros of a fibre in which the metric is standard.

## Main result

* `SeibergWitten.VortexPosition.exists_isNearPullback`
-/

open Complex EmbeddedContact Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

section Single

variable {κ K K' ε ρ d R : ℝ} {J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {ζ : ℂ} {q₀ : ℂ × ℂ} {M : ℂ × ℂ →L[ℂ] ℂ × ℂ}

/-- One section in scaled coordinates, with explicit bounds. -/
private theorem isNearPullback_of_le (hκ : 0 < κ) (hK : 1 ≤ K) (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hJ : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ x, ‖J p x - I • x‖ ≤ K * ‖p.2‖ * ‖x‖ ∧ ‖J p x‖ ≤ 2 * ‖x‖)
    (h : IsVortexSection J K (2 * κ * ρ ^ 2) (ball 0 2) w A)
    (h0 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ‖w p‖ ^ 2 ≤ 1 + ε)
    (ht : ∀ q ∈ ball (0 : ℂ × ℂ) 1, |connectionCurvature A q (M (1, 0)) (M (I, 0)) +
      connectionCurvature A q (M (0, 1)) (M (0, I)) + κ * ρ ^ 2 * (1 - ‖w q‖ ^ 2)| ≤
        K * (√(2 * κ * ρ ^ 2) + 2 * κ * ρ ^ 2 * ‖q - (ζ, 0)‖))
    (hM : ∀ x, ‖M x‖ ≤ 2 * K * ‖x‖) (hε : 24 * K ^ 4 * (1 + √(2 * κ) + 2 * κ) * (1 / ρ + d) ≤ ε)
    (hK' : 2 * K ^ 2 * √(2 * κ) ≤ K') :
    let N := ρ⁻¹ • M.restrictScalars ℝ
    let φ := fun p => q₀ + N p
    (∀ p ∈ ball (0 : ℂ × ℂ) R, φ p ∈ ball 0 1 ∧ ‖φ p - (ζ, 0)‖ ≤ d ∧
      1 - ‖w (φ p)‖ ^ 2 ≤ K' * Real.exp (-(‖p.2‖ / K')) + ε) →
    IsNearPullback κ K' ε R (fun p => w (φ p)) fun p => (A (φ p)).comp N := by
  intro N φ hφ
  set s := √(2 * κ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : 2 * κ = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hr : √(2 * κ * ρ ^ 2) = s * ρ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]
  set k := 1 + s + 2 * κ with hk
  have hk1 : 1 ≤ k := by linarith
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hab {a b : ℝ} {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) (ha : a ≤ 24 * k) (hb : b ≤ 24 * k) :
      a * K ^ m * (1 / ρ) + b * K ^ n * d ≤ ε := by
    refine le_trans ?_ hε
    have h1 {c : ℝ} {n : ℕ} (hn : n ≤ 4) (hc : c ≤ 24 * k) : c * K ^ n ≤ 24 * K ^ 4 * k :=
      (mul_le_mul hc (pow_le_pow_right₀ hK hn) (by positivity) (by positivity)).trans_eq (by ring)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (h1 hm ha) (by positivity))
      (mul_le_mul_of_nonneg_right (h1 hn hb) hd)
  -- the chain rule
  have hφd (p : ℂ × ℂ) : HasFDerivAt φ N p := N.hasFDerivAt.const_add q₀
  have hφc : ContDiff ℝ ∞ φ := contDiff_const.add N.contDiff
  have hA' : (fun p => (A (φ p)).comp N) = fun p => (A (φ p)).comp (fderiv ℝ φ p) :=
    funext fun p => by rw [(hφd p).fderiv]
  have h12 : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have hD (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
      covariantDeriv (fun p => (A (φ p)).comp N) (fun p => w (φ p)) p x =
        covariantDeriv A w (φ p) (N x) := by
    rw [hA', covariantDeriv_comp ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
      (h12 (hφ p hp).1))).differentiableAt (by simp)) (hφd p).differentiableAt, (hφd p).fderiv]
  have hF (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x y : ℂ × ℂ) :
      connectionCurvature (fun p => (A (φ p)).comp N) p x y =
        connectionCurvature A (φ p) (N x) (N y) := by
    rw [hA', connectionCurvature_comp ((h.contDiffOn_form.contDiffAt (isOpen_ball.mem_nhds
      (h12 (hφ p hp).1))).differentiableAt (by simp))
        (hφc.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), (hφd p).fderiv]
  have hN (x : ℂ × ℂ) : ‖N x‖ ≤ 2 * K / ρ * ‖x‖ := by
    change ‖ρ⁻¹ • M x‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, div_mul_eq_mul_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM x) hρ.le
  have hNI (x : ℂ × ℂ) : N (I • x) = I • N x := by
    change ρ⁻¹ • M (I • x) = I • ρ⁻¹ • M x
    rw [map_smul, smul_comm]
  -- multiplication by `i` at the points of the ball
  have hJp (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
      ‖J (φ p) x - I • x‖ ≤ K * d * ‖x‖ ∧ ‖J (φ p) x‖ ≤ 2 * ‖x‖ := by
    obtain ⟨h1, h2, -⟩ := hφ p hp
    refine ⟨(hJ _ h1 x).1.trans ?_, (hJ _ h1 x).2⟩
    gcongr
    simpa using (norm_snd_le _).trans h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.contDiffOn.comp hφc.contDiffOn fun p hp => h12 (hφ p hp).1
  · exact (h.contDiffOn_form.comp hφc.contDiffOn fun p hp => h12 (hφ p hp).1).clm_comp
      contDiffOn_const
  · intro p hp
    have h1 := h0 _ (hφ p hp).1
    by_contra! h2
    nlinarith
  · intro p hp x
    rw [hD p hp]
    refine (h.norm_covariantDeriv_le _ (h12 (hφ p hp).1) _).trans ?_
    rw [hr]
    calc K * (s * ρ) * ‖N x‖ ≤ K * (s * ρ) * (2 * K / ρ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hN x) (by positivity)
      _ = 2 * K ^ 2 * s * ‖x‖ := by field_simp
      _ ≤ K' * ‖x‖ := mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
  · intro p hp x
    rw [hD p hp, hD p hp, hNI]
    set y := N x
    have e : covariantDeriv A w (φ p) (I • y) - I * covariantDeriv A w (φ p) y =
        covariantDeriv A w (φ p) (J (φ p) y) - I * covariantDeriv A w (φ p) y -
          covariantDeriv A w (φ p) (J (φ p) y - I • y) := by
      simp only [covariantDeriv, map_sub, ofReal_sub]
      ring
    have h1 := h.norm_sub_le _ (h12 (hφ p hp).1) y
    have h2 := h.norm_covariantDeriv_le _ (h12 (hφ p hp).1) (J (φ p) y - I • y)
    rw [hr] at h2
    rw [e]
    calc _ ≤ K * ‖y‖ + K * (s * ρ) * (K * d * ‖y‖) := norm_sub_le_of_le h1 (h2.trans
          (mul_le_mul_of_nonneg_left (hJp p hp y).1 (by positivity)))
      _ = (K + K ^ 2 * s * ρ * d) * ‖y‖ := by ring
      _ ≤ (K + K ^ 2 * s * ρ * d) * (2 * K / ρ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hN x) (by positivity)
      _ = (2 * K ^ 2 * (1 / ρ) + 2 * s * K ^ 3 * d) * ‖x‖ := by field_simp
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right (hab (by norm_num) (by norm_num) (by linarith)
          (by linarith)) (norm_nonneg _)
  · intro p hp x
    rw [hF p hp, hNI]
    set y := N x
    have e : connectionCurvature A (φ p) y (I • y) = connectionCurvature A (φ p) y (J (φ p) y) -
        connectionCurvature A (φ p) y (J (φ p) y - I • y) := by
      simp only [connectionCurvature, map_sub, sub_apply]
      ring
    have h1 := h.curvature_le _ (h12 (hφ p hp).1) y
    have h2 := h.abs_curvature_le _ (h12 (hφ p hp).1) y (J (φ p) y - I • y)
    have h3 := neg_abs_le (connectionCurvature A (φ p) y (J (φ p) y - I • y))
    rw [hr] at h1
    have h4 : K * (2 * κ * ρ ^ 2) * ‖y‖ * ‖J (φ p) y - I • y‖ ≤
        K * (2 * κ * ρ ^ 2) * ‖y‖ * (K * d * ‖y‖) :=
      mul_le_mul_of_nonneg_left (hJp p hp y).1 (by positivity)
    rw [e]
    calc _ ≤ K * (s * ρ) * ‖y‖ ^ 2 + K * (2 * κ * ρ ^ 2) * ‖y‖ * (K * d * ‖y‖) := by linarith
      _ = (K * s * ρ + K ^ 2 * (2 * κ) * ρ ^ 2 * d) * ‖y‖ ^ 2 := by ring
      _ ≤ (K * s * ρ + K ^ 2 * (2 * κ) * ρ ^ 2 * d) * (2 * K / ρ * ‖x‖) ^ 2 := by
          gcongr
          exact hN x
      _ = (4 * s * K ^ 3 * (1 / ρ) + 4 * (2 * κ) * K ^ 4 * d) * ‖x‖ ^ 2 := by
          field_simp
          ring
      _ ≤ ε * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (hab (by norm_num) le_rfl (by linarith)
          (by linarith)) (by positivity)
  · intro p hp x y
    rw [hF p hp, hF p hp, hNI, hNI]
    set a := N x
    set b := N y
    have hIa : ‖I • a‖ = ‖a‖ := by rw [norm_smul, norm_I, one_mul]
    have e : connectionCurvature A (φ p) (I • a) (I • b) - connectionCurvature A (φ p) a b =
        connectionCurvature A (φ p) (J (φ p) a) (J (φ p) b) - connectionCurvature A (φ p) a b -
          connectionCurvature A (φ p) (J (φ p) a - I • a) (J (φ p) b) -
            connectionCurvature A (φ p) (I • a) (J (φ p) b - I • b) := by
      simp only [connectionCurvature, map_sub, sub_apply]
      ring
    have h0' := h12 (hφ p hp).1
    have h1 := h.abs_curvature_sub_le _ h0' a b
    have h2 := h.abs_curvature_le _ h0' (J (φ p) a - I • a) (J (φ p) b)
    have h3 := h.abs_curvature_le _ h0' (I • a) (J (φ p) b - I • b)
    have h4 : K * (2 * κ * ρ ^ 2) * ‖J (φ p) a - I • a‖ * ‖J (φ p) b‖ ≤
        K * (2 * κ * ρ ^ 2) * (K * d * ‖a‖) * (2 * ‖b‖) := by
      gcongr
      exacts [(hJp p hp a).1, (hJp p hp b).2]
    have h5 : K * (2 * κ * ρ ^ 2) * ‖I • a‖ * ‖J (φ p) b - I • b‖ ≤
        K * (2 * κ * ρ ^ 2) * ‖a‖ * (K * d * ‖b‖) := by
      rw [hIa]
      gcongr
      exact (hJp p hp b).1
    rw [hr] at h1
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 (h2.trans h4)))
      (h3.trans h5)).trans ?_)
    calc _ = (K * s * ρ + 3 * K ^ 2 * (2 * κ) * ρ ^ 2 * d) * (‖a‖ * ‖b‖) := by ring
      _ ≤ (K * s * ρ + 3 * K ^ 2 * (2 * κ) * ρ ^ 2 * d) *
          (2 * K / ρ * ‖x‖ * (2 * K / ρ * ‖y‖)) := by
          gcongr
          exacts [hN x, hN y]
      _ = (4 * s * K ^ 3 * (1 / ρ) + 12 * (2 * κ) * K ^ 4 * d) * (‖x‖ * ‖y‖) := by
          field_simp
          ring
      _ ≤ ε * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right (hab (by norm_num) le_rfl (by linarith)
          (by linarith)) (by positivity)
      _ = ε * ‖x‖ * ‖y‖ := by ring
  · intro p hp
    rw [hF p hp, hF p hp]
    have e (a b : ℂ × ℂ) : connectionCurvature A (φ p) (N a) (N b) =
        (ρ ^ 2)⁻¹ * connectionCurvature A (φ p) (M a) (M b) := by
      change connectionCurvature A (φ p) (ρ⁻¹ • M a) (ρ⁻¹ • M b) = _
      simp only [connectionCurvature, map_smul, smul_apply, smul_eq_mul]
      ring
    have h1 := ht _ (hφ p hp).1
    have h2 : connectionCurvature A (φ p) (N (1, 0)) (N (I, 0)) +
        connectionCurvature A (φ p) (N (0, 1)) (N (0, I)) + κ * (1 - ‖w (φ p)‖ ^ 2) =
        (ρ ^ 2)⁻¹ * (connectionCurvature A (φ p) (M (1, 0)) (M (I, 0)) +
          connectionCurvature A (φ p) (M (0, 1)) (M (0, I)) +
            κ * ρ ^ 2 * (1 - ‖w (φ p)‖ ^ 2)) := by
      rw [e, e]
      field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    rw [hr] at h1
    calc _ ≤ (ρ ^ 2)⁻¹ * (K * (s * ρ + 2 * κ * ρ ^ 2 * d)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          gcongr
          exact (hφ p hp).2.1
      _ = s * K ^ 1 * (1 / ρ) + 2 * κ * K ^ 1 * d := by field_simp
      _ ≤ ε := hab (by norm_num) (by norm_num) (by linarith) (by linarith)
  · exact fun p hp => (hφ p hp).2.2

/-- Away from the axis the section has length one, up to an exponentially small error. -/
private theorem one_sub_le_exp {δ C₁ a : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hρ : 0 < ρ)
    (hC₁ : 0 ≤ C₁) (h : IsNearAxis J K (2 * κ * ρ ^ 2) δ w A) (hδ : δ < 1)
    (hzero : ∀ x ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, ‖w (x, z)‖ ^ 2 < 3 / 4 →
      ‖z - zeroMoment w A x‖ ≤ C₁ / √(2 * κ * ρ ^ 2))
    (hflat : ∀ x, ‖x - ζ‖ ≤ 2 * a →
      ‖zeroMoment w A x - zeroMoment w A ζ‖ ≤ 1 / √(2 * κ * ρ ^ 2))
    (ha : ‖ζ‖ + 2 * a < 1) {p : ℂ × ℂ} (hMp : ‖p.2‖ ≤ 2 * K * ‖(M p).2‖)
    (hp : ‖ρ⁻¹ • M p‖ ≤ a) (hφ : (ζ, zeroMoment w A ζ) + ρ⁻¹ • M p ∈ ball 0 1)
    (hK' : 3 + 4 * K * (C₁ + 1) / √(2 * κ) + 2 * K ^ 2 / √(2 * κ) +
      K * Real.exp (2 * (C₁ + 1) / K) ≤ K') :
    1 - ‖w ((ζ, zeroMoment w A ζ) + ρ⁻¹ • M p)‖ ^ 2 ≤
      K' * Real.exp (-(‖p.2‖ / K')) + K / (2 * κ * ρ ^ 2) := by
  set q := (ζ, zeroMoment w A ζ) + ρ⁻¹ • M p with hq
  set s := √(2 * κ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hr : √(2 * κ * ρ ^ 2) = s * ρ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]
  rw [hr] at hzero hflat
  have hK0 : 0 < K := by linarith
  have h1 : 0 ≤ 4 * K * (C₁ + 1) / s := by positivity
  have h2 : 0 ≤ 2 * K ^ 2 / s := by positivity
  have h3 : 0 ≤ K * Real.exp (2 * (C₁ + 1) / K) := by positivity
  have hK'0 : 0 < K' := by linarith
  set u := ‖(ρ⁻¹ • M p).2‖ with hu
  have hu' : u = ‖(M p).2‖ / ρ := by
    rw [hu, Prod.smul_snd, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]
  have hua : u ≤ a := (norm_snd_le _).trans hp
  set e := (C₁ + 1) / (s * ρ) with he
  have he0 : 0 < e := by positivity
  rcases le_or_gt (u - 2 * e) 0 with h0 | h0
  · -- near the axis
    have h4 : ‖p.2‖ ≤ K' := by
      have h5 : ‖(M p).2‖ ≤ 2 * e * ρ := by
        rw [← div_le_iff₀ hρ, ← hu']
        linarith
      refine hMp.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_)
      have h6 : 2 * K * (2 * e * ρ) = 4 * K * (C₁ + 1) / s := by
        rw [he]
        field_simp
        ring
      rw [h6]
      linarith
    have h5 : Real.exp (-1) ≤ Real.exp (-(‖p.2‖ / K')) :=
      Real.exp_le_exp.2 (neg_le_neg ((div_le_one hK'0).2 h4))
    have h6 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
    have h7 : 0 ≤ K / (2 * κ * ρ ^ 2) := by positivity
    nlinarith [sq_nonneg ‖w q‖]
  · -- far from the axis
    have hball : closedBall q (u - 2 * e) ⊆ ball 0 2 := fun y hy => mem_ball_zero_iff.2 <| by
      have h4 := norm_le_norm_add_norm_sub' y q
      have h5 := mem_closedBall_iff_norm.1 hy
      have h6 := mem_ball_zero_iff.1 hφ
      have h7 := norm_nonneg ζ
      linarith
    have hwq := (h.hasSmallTorsion.le_exp q (u - 2 * e) h0.le hball ?_).1
    · refine hwq.trans ?_
      rw [mul_add, mul_one_div, hr]
      refine add_le_add_left ?_ _
      have h4 : -(s * ρ * (u - 2 * e) / K) ≤ 2 * (C₁ + 1) / K + -(‖p.2‖ / K') := by
        have h5 : -(s * ρ * (u - 2 * e) / K) = 2 * (C₁ + 1) / K + -(s * ‖(M p).2‖ / K) := by
          rw [hu', he]
          field_simp
          ring
        have h6 : ‖p.2‖ / K' ≤ s * ‖(M p).2‖ / K := by
          calc ‖p.2‖ / K' ≤ 2 * K * ‖(M p).2‖ / (2 * K ^ 2 / s) := by
                gcongr
                linarith
            _ = s * ‖(M p).2‖ / K := by field_simp
        rw [h5]
        linarith
      calc K * Real.exp (-(s * ρ * (u - 2 * e) / K))
          ≤ K * Real.exp (2 * (C₁ + 1) / K + -(‖p.2‖ / K')) := by gcongr
        _ = K * Real.exp (2 * (C₁ + 1) / K) * Real.exp (-(‖p.2‖ / K')) := by
            rw [Real.exp_add, mul_assoc]
        _ ≤ K' * Real.exp (-(‖p.2‖ / K')) := by
            gcongr
            linarith
    · intro y hy
      by_contra! hwy
      have h4 := mem_closedBall_iff_norm.1 hy
      have h5 := (norm_fst_le (y - q)).trans h4
      have h6 := (norm_snd_le (y - q)).trans h4
      have h7 : ‖q.1 - ζ‖ ≤ a := by
        rw [hq, Prod.fst_add, add_sub_cancel_left]
        exact (norm_fst_le _).trans hp
      have h8 : ‖q.2 - zeroMoment w A ζ‖ = u := by rw [hq, Prod.snd_add, add_sub_cancel_left]
      have h9 : ‖y.1 - ζ‖ ≤ 2 * a := by
        have := norm_add_le (y.1 - q.1) (q.1 - ζ)
        rw [sub_add_sub_cancel] at this
        rw [Prod.fst_sub] at h5
        linarith
      have h10 : y.1 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by
        have := norm_le_norm_add_norm_sub' y.1 ζ
        linarith)
      have h11 : y.2 ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 ((h.norm_le y (hball hy) hwy).trans_lt hδ)
      have h12 := hzero y.1 h10 y.2 h11 hwy
      have h13 := hflat y.1 h9
      have h14 := norm_sub_le_norm_sub_add_norm_sub q.2 y.2 (zeroMoment w A ζ)
      have h15 := norm_sub_le_norm_sub_add_norm_sub y.2 (zeroMoment w A y.1) (zeroMoment w A ζ)
      rw [Prod.snd_sub, norm_sub_rev] at h6
      have h16 : C₁ / (s * ρ) + 1 / (s * ρ) = e := by rw [he, add_div]
      linarith

end Single

variable {K κ : ℝ} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {ρ δ : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hκ : 0 < κ)
  (hρ : Tendsto ρ atTop atTop) (hJ : ∀ n, IsAlongAxis (J n) K)
  (hL : ∀ n ζ x, ‖ζ‖ < 2 → L n (ζ, 0) (I • x) = I • L n (ζ, 0) x)
  (h : ∀ n, IsNearAxis (J n) K (2 * κ * ρ n ^ 2) (δ n) (w n) (A n))
  (ht : ∀ n, HasVortexTrace (L n) K (2 * κ * ρ n ^ 2) (ball 0 2) (w n) (A n))
  (hδ : Tendsto δ atTop (𝓝 0)) (hδρ : ∀ n, 1 ≤ K * δ n * ρ n)

include hκ hρ hJ hL h ht hδ hδρ

/-- **Solutions near a simple sheet** are nearly pullbacks of vortices, in lengths `ρ⁻¹`. -/
theorem exists_isNearPullback {s : ℝ} (hs : s < 1) {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ s) :
    ∃ (K' : ℝ) (δ' R : ℕ → ℝ) (M : ℕ → ℂ × ℂ →L[ℂ] ℂ × ℂ), Tendsto δ' atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ (∀ n, (M n (1, 0)).2 = 0 ∧ ∀ x, ∃ y, L n (ζ n, 0) y = M n x ∧
        ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ∧ ∀ᶠ n in atTop,
          let N := (ρ n)⁻¹ • (M n).restrictScalars ℝ
          let φ := fun p => (ζ n, zeroMoment (w n) (A n) (ζ n)) + N p
          MapsTo φ (ball 0 (R n)) (ball 0 1) ∧ IsNearPullback κ K' (δ' n) (R n)
            (fun p => w n (φ p)) fun p => (A n (φ p)).comp N := by
  choose M hM1 hM2 hM3 using fun n => exists_adapted_frame (L := L n (ζ n, 0))
    fun x => hL n (ζ n) x (by linarith [hζ n])
  have hK : 1 ≤ K := by
    have h1 := ((ht 0 0 (mem_ball_self two_pos)).1 (1, 0))
    have h2 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    rw [h2, mul_one] at h1
    have h3 := norm_nonneg (L 0 0 (1, 0))
    nlinarith
  have hMn (n : ℕ) (x : ℂ × ℂ) := norm_le_of_adapted (ht n (ζ n, 0) (by
    simpa [Prod.norm_def] using (hζ n).trans_lt (by linarith))).1 (hM1 n) (hM2 n) x
  obtain ⟨C₁, hC₁, hmom⟩ := exists_norm_zeroMoment_le K
  set q := √(2 * κ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  set K' := 3 + 4 * K * (C₁ + 1) / q + 2 * K ^ 2 / q + K * Real.exp (2 * (C₁ + 1) / K) +
    2 * K ^ 2 * q with hK'
  obtain ⟨R, hR, hR'⟩ := exists_tendsto_diagonal (P := fun R n =>
    let N := (ρ n)⁻¹ • (M n).restrictScalars ℝ
    let φ := fun p => (ζ n, zeroMoment (w n) (A n) (ζ n)) + N p
    MapsTo φ (ball 0 R) (ball 0 1) ∧ IsNearPullback κ K' (1 / ((R : ℝ) + 1)) R
      (fun p => w n (φ p)) fun p => (A n (φ p)).comp N) fun R => by
    obtain ⟨C₂, hC₂, hflat⟩ := exists_norm_zeroMoment_sub_le K (4 * K * R * q) hs one_pos
    have hD : Tendsto (fun n => (1 + 1 / q) * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul _
    have ha : Tendsto (fun n => 2 * K * R / ρ n) atTop (𝓝 0) := hρ.const_div_atTop _
    have hd : Tendsto (fun n => C₁ * ((1 + 1 / q) * δ n) + 2 * K * R / ρ n) atTop (𝓝 0) := by
      simpa using (hD.const_mul C₁).add ha
    have hr : Tendsto (fun n => 2 * κ * ρ n ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hρ).const_mul_atTop (by positivity)
    have hε : (0 : ℝ) < 1 / (R + 1) := Nat.one_div_pos_of_nat
    have h6 : Tendsto (fun n => 24 * K ^ 4 * (1 + q + 2 * κ) * (1 / ρ n +
        (C₁ * ((1 + 1 / q) * δ n) + 2 * K * R / ρ n))) atTop (𝓝 0) := by
      simpa using ((hρ.const_div_atTop 1).add hd).const_mul (24 * K ^ 4 * (1 + q + 2 * κ))
    have h3 : Tendsto (fun n => (C₁ + C₂ + 1) * ((1 + 1 / q) * δ n)) atTop (𝓝 0) := by
      simpa using hD.const_mul (C₁ + C₂ + 1)
    filter_upwards [hρ.eventually_gt_atTop 0, hr.eventually_ge_atTop (C₁ + C₂),
      h3.eventually_lt_const one_pos, hd.eventually_lt_const one_pos,
      (ha.const_mul 2).eventually_lt_const (u := 1 - s) (by simpa using hs),
      h6.eventually_le_const hε, (hr.const_div_atTop K).eventually_le_const hε]
      with n f1 f2 f3 f4 f5 f6 f7
    have hr0 : 0 < 2 * κ * ρ n ^ 2 := by positivity
    have hrq : √(2 * κ * ρ n ^ 2) = q * ρ n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq f1.le]
    have hδ0 : 0 < δ n := by
      by_contra! h0
      have := hδρ n
      have h1 : K * δ n * ρ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0) f1.le
      linarith
    set D := (1 + 1 / q) * δ n with hDdef
    set a := 2 * K * R / ρ n with ha'
    have hD0 : 0 < D := by positivity
    have ha0 : 0 ≤ a := by positivity
    have hδD : δ n ≤ D := le_mul_of_one_le_left hδ0.le (by linarith [one_div_pos.2 hq0])
    have hn : IsNearAxis (J n) K (2 * κ * ρ n ^ 2) D (w n) (A n) :=
      { h n with norm_le := fun p hp hw => ((h n).norm_le p hp hw).trans hδD }
    have hKD : 1 ≤ K * D * √(2 * κ * ρ n ^ 2) := by
      have e : K * D * (q * ρ n) = (q + 1) * (K * δ n * ρ n) := by
        rw [hDdef]
        field_simp
      rw [hrq, e]
      nlinarith [hδρ n]
    have hle {c : ℝ} (hc : c ≤ C₁ + C₂ + 1) : c * D ≤ 1 :=
      (mul_le_mul_of_nonneg_right hc hD0.le).trans f3.le
    obtain ⟨-, hz⟩ := hmom (J n) _ D _ _ (by linarith) (hle (by linarith)) hKD (hJ n) hn
    have hfl := hflat (J n) _ D _ _ (by linarith) (hle (by linarith)) hKD (hJ n) hn (ζ n)
    have hζ1 : ζ n ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ((hζ n).trans_lt hs)
    set q₀ : ℂ × ℂ := (ζ n, zeroMoment (w n) (A n) (ζ n)) with hq₀
    have hNp (p : ℂ × ℂ) (hp : p ∈ ball 0 (R : ℝ)) : ‖(ρ n)⁻¹ • M n p‖ ≤ a := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg f1.le, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ((hMn n p).1.trans ?_) f1.le
      have := (mem_ball_zero_iff.1 hp).le
      gcongr
    have hz₀ := (hz (ζ n) hζ1).1
    have hp1 (p : ℂ × ℂ) (hp : p ∈ ball 0 (R : ℝ)) : q₀ + (ρ n)⁻¹ • M n p ∈ ball 0 1 := by
      have h1 := (norm_fst_le _).trans (hNp p hp)
      have h2 := (norm_snd_le _).trans (hNp p hp)
      exact mem_ball_zero_iff.2 (max_lt ((norm_add_le _ _).trans_lt (by linarith [hζ n]))
        ((norm_add_le _ _).trans_lt (by linarith)))
    have hK1 : 0 ≤ 4 * K * (C₁ + 1) / q + 2 * K ^ 2 / q + K * Real.exp (2 * (C₁ + 1) / K) := by
      positivity
    have hK2 : 0 ≤ 2 * K ^ 2 * q := by positivity
    refine ⟨hp1, isNearPullback_of_le (ζ := ζ n) (d := C₁ * D + a) hκ hK f1 (by positivity)
      (fun p hp x => ?_) (h n).isVortexSection (fun p hp => ?_) (fun p hp => ?_)
        (fun x => (hMn n x).1) f6 (by linarith) fun p hp => ⟨hp1 p hp, ?_, ?_⟩⟩
    · have h1 : p ∈ ball (0 : ℂ × ℂ) 2 := ball_subset_ball one_le_two hp
      have h2 : ‖p.1‖ < 2 := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 h1)
      have h3 := (hJ n).isNearlyStandard.norm_sub_le p (p.1, 0) h1
        (mem_ball_zero_iff.2 (max_lt h2 (by simp)))
      have h4 := (hJ n).isNearlyStandard.norm_sub_smul_le p h1 x
      have h5 : ‖p - (p.1, 0)‖ = ‖p.2‖ := by simp [Prod.norm_def]
      rw [h5] at h3
      constructor
      · rw [← (hJ n).apply_eq p.1 h2 x, ← sub_apply]
        exact (J n p - J n (p.1, 0)).le_of_opNorm_le h3 x
      · have h6 := norm_le_norm_add_norm_sub' (J n p x) (I • x)
        rw [norm_smul, norm_I, one_mul] at h6
        linarith [norm_nonneg x]
    · linarith [(h n).hasSmallTorsion.le_one_sub p (ball_subset_ball one_le_two hp)]
    · have h1 := (ht n (ζ n, 0) (mem_ball_zero_iff.2 (max_lt
        ((mem_ball_zero_iff.1 hζ1).trans one_lt_two) (by simp)))).2 p
          (ball_subset_ball one_le_two hp)
      rwa [← hM3 n, show 2 * κ * ρ n ^ 2 / 2 = κ * ρ n ^ 2 by ring] at h1
    · have e : q₀ + (ρ n)⁻¹ • M n p - (ζ n, 0) =
          (0, zeroMoment (w n) (A n) (ζ n)) + (ρ n)⁻¹ • M n p := by
        rw [hq₀]
        ext <;> simp
      refine (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add ?_ (hNp p hp)))
      simpa [Prod.norm_def] using hz₀
    · refine (one_sub_le_exp hκ hK f1 hC₁.le hn ?_ (fun x hx z hz' hw => (hz x hx).2.2 z hz' hw)
        (fun x hx => hfl x (hζ n) (hx.trans_eq ?_)) (by linarith [hζ n]) (hMn n p).2 (hNp p hp)
          (hp1 p hp) (by linarith)).trans (add_le_add_right f7 _)
      · nlinarith
      · rw [hrq, ha']
        field_simp
        ring
  exact ⟨K', fun n => 1 / ((R n : ℝ) + 1), fun n => R n, M,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hR, tendsto_natCast_atTop_atTop.comp hR,
    fun n => ⟨hM1 n, hM2 n⟩, hR'⟩

end SeibergWitten.VortexPosition
