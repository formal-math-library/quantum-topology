/-
The Euler-Lagrange system of the perturbed energy of maps of the sphere, read in a chart.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BoundedForm
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalPoint
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.SecondDerivative

/-!
# The Euler-Lagrange system of the perturbed energy

The variation of the perturbed energy at `(x, P)` along `(ξ, R)` is a principal part in `R` plus a
lower part in `ξ`.  On a disc and for values in a compact set they form a quasilinear system of
growth `2 + 2 ε`.

## Main definitions

* `Riemannian.Width.principalPart`, `Riemannian.Width.lowerPart`.

## Main results

* `Riemannian.Width.principalPart_add_lowerPart`: they add up to the variation.
* `Riemannian.Width.exists_isQuasilinear`: the structure conditions.
-/

open Complex MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of the variation that is linear in the derivative of the test map. -/
def principalPart (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E) :
    (ℂ →L[ℝ] E) →L[ℝ] ℝ :=
  weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) •
    ((G x (P 1)).comp (ContinuousLinearMap.apply ℝ E (1 : ℂ)) +
      (G x (P I)).comp (ContinuousLinearMap.apply ℝ E I))

/-- The part of the variation that is linear in the test map. -/
def lowerPart (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E) :
    E →L[ℝ] ℝ :=
  (weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) / 2) •
    ((ContinuousLinearMap.apply ℝ ℝ (P 1)).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (P 1)).comp (fderiv ℝ G x)) +
      (ContinuousLinearMap.apply ℝ ℝ (P I)).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (P I)).comp (fderiv ℝ G x)))

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {ε : ℝ}

/-- The principal part on a linear map. -/
theorem principalPart_apply (z : ℂ) (x : E) (P R : ℂ →L[ℝ] E) :
    principalPart G ε z x P R = weight (roundDensity z) ε
      (pairForm (G x) (derivPair P) (derivPair P)) *
        pairForm (G x) (derivPair P) (derivPair R) := by
  simp [principalPart, pairForm, derivPair]
  ring

/-- The lower part on a vector. -/
theorem lowerPart_apply (z : ℂ) (x ξ : E) (P : ℂ →L[ℝ] E) :
    lowerPart G ε z x P ξ = weight (roundDensity z) ε
      (pairForm (G x) (derivPair P) (derivPair P)) / 2 *
        pairForm (fderiv ℝ G x ξ) (derivPair P) (derivPair P) := by
  simp [lowerPart, pairForm, derivPair]
  ring

/-- The two parts add up to the variation. -/
theorem principalPart_add_lowerPart (z : ℂ) (x ξ : E) (P R : ℂ →L[ℝ] E) :
    principalPart G ε z x P R + lowerPart G ε z x P ξ =
      variation G (fderiv ℝ G) (roundDensity z) ε x (derivPair P) ξ (derivPair R) := by
  rw [principalPart_apply, lowerPart_apply, variation]
  ring

/-- The squared length is at most twice the squared sum of the columns. -/
theorem sq_norm_le_two_mul_pairSq (P : ℂ →L[ℝ] E) : ‖P‖ ^ 2 ≤ 2 * pairSq (derivPair P) := by
  have h := norm_le_add_norm_apply P
  simp only [pairSq, derivPair]
  nlinarith [sq_nonneg (‖P 1‖ - ‖P I‖), norm_nonneg P]

/-- A form on two pairs of columns. -/
theorem abs_pairForm_derivPair_le {b : E →L[ℝ] E →L[ℝ] ℝ} {B : ℝ} (hB : ‖b‖ ≤ B)
    (P R : ℂ →L[ℝ] E) : |pairForm b (derivPair P) (derivPair R)| ≤ 2 * B * (‖P‖ * ‖R‖) := by
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hB
  have hcol : ∀ v : ℂ, ‖v‖ = 1 → |b (P v) (R v)| ≤ B * (‖P‖ * ‖R‖) := fun v hv => by
    have h1 := P.le_opNorm v
    have h2 := R.le_opNorm v
    rw [hv, mul_one] at h1 h2
    exact (abs_apply_le_norm_mul b hB _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) hB0)
  exact (abs_add_le _ _).trans
    ((add_le_add (hcol 1 norm_one) (hcol I Complex.norm_I)).trans_eq (by ring))

/-- The increments of a form on pairs of columns. -/
theorem abs_pairForm_derivPair_sub_le {b b' : E →L[ℝ] E →L[ℝ] ℝ} {A B : ℝ} (hA : ‖b - b'‖ ≤ A)
    (hB : ‖b'‖ ≤ B) (P Q R S : ℂ →L[ℝ] E) :
    |pairForm b (derivPair P) (derivPair R) - pairForm b' (derivPair Q) (derivPair S)| ≤
      2 * (A * (‖P‖ * ‖R‖) + B * (‖P - Q‖ * ‖R‖ + ‖Q‖ * ‖R - S‖)) := by
  have e : pairForm b (derivPair P) (derivPair R) - pairForm b' (derivPair Q) (derivPair S) =
      pairForm (b - b') (derivPair P) (derivPair R) +
        (pairForm b' (derivPair (P - Q)) (derivPair R) +
          pairForm b' (derivPair Q) (derivPair (R - S))) := by
    simp only [pairForm, derivPair, sub_apply, map_sub]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_pairForm_derivPair_le hA P R)
    ((abs_add_le _ _).trans (add_le_add (abs_pairForm_derivPair_le hB _ _)
      (abs_pairForm_derivPair_le hB _ _)))).trans_eq ?_)
  ring

/-- A positive form on the columns dominates the squared length. -/
theorem le_pairForm_derivPair {b : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ v, c * ‖v‖ ^ 2 ≤ b v v) (P : ℂ →L[ℝ] E) :
    c / 2 * ‖P‖ ^ 2 ≤ pairForm b (derivPair P) (derivPair P) := by
  have h := add_le_add (hb (P 1)) (hb (P I))
  have h2 := mul_le_mul_of_nonneg_left (sq_norm_le_two_mul_pairSq P) hc
  simp only [pairSq, derivPair, pairForm] at h2 ⊢
  linarith

/-- Bounds of a field on a compact set used for the coefficients. -/
theorem exists_field_bounds [FiniteDimensional ℝ E] (hG : ContDiff ℝ ∞ G) {K : Set E}
    (hK : IsCompact K) (hpos : ∀ x v, v ≠ 0 → 0 < G x v v) :
    ∃ c > 0, ∃ B, 1 ≤ B ∧ ∀ x ∈ K, (∀ v, c * ‖v‖ ^ 2 ≤ G x v v) ∧ ‖G x‖ ≤ B ∧
      ‖fderiv ℝ G x‖ ≤ B ∧ ∀ y ∈ K, ‖G x - G y‖ ≤ B * ‖x - y‖ ∧
        ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_forall_mul_sq_le hK hG.continuous.continuousOn
    fun x _ => hpos x
  obtain ⟨A, hA, hA'⟩ := exists_forall_norm_le hK hG.continuous.continuousOn
  obtain ⟨B, hB, hB'⟩ := exists_lipschitz_taylor isOpen_univ hK (subset_univ K)
    (hG.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
  obtain ⟨C, hC, hC'⟩ := exists_lipschitz_taylor isOpen_univ hK (subset_univ K)
    ((hG.fderiv_right (m := ∞) (by simp)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
  refine ⟨c, hc, 1 + A + B + C, by linarith, fun x hx => ⟨hlow x hx,
    (hA' x hx).trans (by linarith), (hB' x hx).1.trans (by linarith), fun y hy => ⟨?_, ?_⟩⟩⟩
  · exact ((hB' y hy).2 x hx).1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact ((hC' y hy).2 x hx).1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- On a disc the round density is bounded below and Lipschitz. -/
theorem exists_roundDensity_bounds (r : ℝ) :
    ∃ s > 0, ∃ L, 0 ≤ L ∧ ∀ z ∈ ball (0 : ℂ) r, s ≤ roundDensity z ∧
      ∀ w ∈ ball (0 : ℂ) r, |roundDensity z - roundDensity w| ≤ L * ‖z - w‖ := by
  have hd : ContDiff ℝ 2 roundDensity := by
    have e : roundDensity = fun z : ℂ => 4 / (1 + (z.re * z.re + z.im * z.im)) ^ 2 := rfl
    have hn : ContDiff ℝ 2 fun z : ℂ => 1 + (z.re * z.re + z.im * z.im) :=
      contDiff_const.add ((reCLM.contDiff.mul reCLM.contDiff).add
        (imCLM.contDiff.mul imCLM.contDiff))
    rw [e]
    exact contDiff_const.div (hn.pow 2) fun z => by
      have : (0 : ℝ) < 1 + (z.re * z.re + z.im * z.im) := by
        nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
      positivity
  obtain ⟨L, hL, hL'⟩ := exists_lipschitz_taylor isOpen_univ (isCompact_closedBall (0 : ℂ) r)
    (subset_univ _) hd.contDiffOn
  refine ⟨4 / (1 + r ^ 2) ^ 2, by positivity, L, hL, fun z hz => ⟨?_, fun w hw => ?_⟩⟩
  · refine div_le_div_of_nonneg_left (by norm_num) (by nlinarith [normSq_nonneg z]) ?_
    refine pow_le_pow_left₀ (by linarith [normSq_nonneg z]) ?_ 2
    rw [normSq_eq_norm_sq]
    linarith [pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2]
  · rw [← Real.norm_eq_abs]
    exact ((hL' w (ball_subset_closedBall hw)).2 z (ball_subset_closedBall hz)).1

/-- Comparison, upper bound and increments of the weight. -/
theorem exists_weight_bounds {K : Set E} {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hlow : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G x v v) (hup : ∀ x ∈ K, ‖G x‖ ≤ B)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ B * ‖x - y‖) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℝ) :
    ∃ κ > 0, ∃ A, 0 ≤ A ∧ ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ y ∈ K,
      ∀ P Q : ℂ →L[ℝ] E,
      κ * (1 + ‖P‖ + ‖Q‖) ^ (2 * ε) ≤
          weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) +
          weight (roundDensity w) ε (pairForm (G y) (derivPair Q) (derivPair Q)) ∧
        weight (roundDensity w) ε (pairForm (G y) (derivPair Q) (derivPair Q)) ≤
          A * (1 + ‖P‖ + ‖Q‖) ^ (2 * ε) ∧
        (1 + ‖P‖ + ‖Q‖) * |weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) -
            weight (roundDensity w) ε (pairForm (G y) (derivPair Q) (derivPair Q))| ≤
          A * (1 + ‖P‖ + ‖Q‖) ^ (2 * ε) *
            (‖P - Q‖ + (1 + ‖P‖ + ‖Q‖) * (‖z - w‖ + ‖x - y‖)) := by
  obtain ⟨s, hs0, Lr, hLr, hr⟩ := exists_roundDensity_bounds r
  set κ : ℝ := min 1 (c / 8) / 3 / 2
  have hm0 : 0 < min 1 (c / 8) := lt_min one_pos (by linarith)
  have hm1 : min 1 (c / 8) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (c / 8) ≤ c / 8 := min_le_right _ _
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by simp only [κ]; linarith
  set A₀ : ℝ := 1 + 2 * B / s
  have hA₀ : 1 ≤ A₀ := le_add_of_nonneg_right (by positivity)
  set D : ℝ := 2 * B / s + 2 * B * Lr / s ^ 2
  have hD : 0 ≤ D := by positivity
  refine ⟨κ, hκ, A₀ + D / κ, by positivity, fun z hz w hw x hx y hy P Q => ?_⟩
  have hz0 := roundDensity_pos z
  have hw0 := roundDensity_pos w
  set q := 1 + ‖P‖ + ‖Q‖ with hq
  have hq1 : 1 ≤ q := by linarith [norm_nonneg P, norm_nonneg Q]
  set δ := ‖P - Q‖ + q * (‖z - w‖ + ‖x - y‖)
  have hδ : 0 ≤ δ := by positivity
  set SP := pairForm (G x) (derivPair P) (derivPair P)
  set SQ := pairForm (G y) (derivPair Q) (derivPair Q)
  have hSP := le_pairForm_derivPair hc.le (hlow x hx) P
  have hSQ := le_pairForm_derivPair hc.le (hlow y hy) Q
  have hSQ' : SQ ≤ 2 * B * q ^ 2 := by
    refine (le_abs_self _).trans ((abs_pairForm_derivPair_le (hup y hy) Q Q).trans ?_)
    rw [sq]
    have : ‖Q‖ ≤ q := by linarith [norm_nonneg P]
    gcongr
  have hSQ0 : 0 ≤ SQ := le_trans (by positivity) hSQ
  set a := 1 + SP / roundDensity z
  set b := 1 + SQ / roundDensity w
  have hrho4 : ∀ v, roundDensity v ≤ 4 := fun v =>
    div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (normSq_nonneg v)))
  have ha : 1 + c / 8 * ‖P‖ ^ 2 ≤ a := by
    refine add_le_add le_rfl (le_trans (le_of_eq ?_)
      (div_le_div₀ (le_trans (by positivity) hSP) hSP hz0 (hrho4 z)))
    ring
  have hb : 1 + c / 8 * ‖Q‖ ^ 2 ≤ b := by
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) (div_le_div₀ hSQ0 hSQ hw0 (hrho4 w)))
    ring
  have hcP : 0 ≤ c / 8 * ‖P‖ ^ 2 := by positivity
  have hcQ : 0 ≤ c / 8 * ‖Q‖ ^ 2 := by positivity
  have hmax : κ * q ^ 2 ≤ max a b := by
    have h3 : q ^ 2 ≤ 3 * (1 + ‖P‖ ^ 2 + ‖Q‖ ^ 2) := by
      nlinarith [sq_nonneg (‖P‖ - 1), sq_nonneg (‖Q‖ - 1), sq_nonneg (‖P‖ - ‖Q‖)]
    have h4 := mul_le_mul_of_nonneg_left h3 hm0.le
    have h5 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖P‖)
    have h6 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖Q‖)
    simp only [κ]
    linarith [le_max_left a b, le_max_right a b]
  have hqε : (q ^ 2) ^ ε = q ^ (2 * ε) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Real.rpow_le_rpow (by positivity) hmax hε
    rw [Real.mul_rpow hκ.le (sq_nonneg _), hqε] at h1
    refine le_trans (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hκ.le hκ1 hε1)
      (Real.rpow_nonneg (by linarith) _)) (h1.trans ?_)
    rcases max_cases a b with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
  · have h2 : b ≤ A₀ * q ^ 2 := by
      have : SQ / roundDensity w ≤ 2 * B * q ^ 2 / s :=
        div_le_div₀ (by positivity) hSQ' hs0 (hr w hw).1
      have h4 : 1 ≤ q ^ 2 := one_le_pow₀ hq1
      simp only [b, A₀, add_mul, one_mul, div_mul_eq_mul_div]
      linarith
    refine (Real.rpow_le_rpow (by linarith) h2 hε).trans ?_
    rw [Real.mul_rpow (by linarith) (sq_nonneg _), hqε]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_self_of_one_le hA₀ hε1).trans
      (le_add_of_nonneg_right (by positivity))) (Real.rpow_nonneg (by linarith) _)
  · have hSS : |SP - SQ| ≤ 2 * B * (q * δ) := by
      refine (abs_pairForm_derivPair_sub_le (hlip x hx y hy) (hup y hy) P Q P Q).trans ?_
      have e1 : ‖x - y‖ * (‖P‖ * ‖P‖) ≤ q * (q * (‖z - w‖ + ‖x - y‖)) := by
        have : ‖P‖ ≤ q := by linarith [norm_nonneg Q]
        calc ‖x - y‖ * (‖P‖ * ‖P‖) ≤ (‖z - w‖ + ‖x - y‖) * (q * q) := by
              gcongr; linarith [norm_nonneg (z - w)]
          _ = _ := by ring
      have e2 : ‖P - Q‖ * ‖P‖ + ‖Q‖ * ‖P - Q‖ ≤ q * ‖P - Q‖ := by
        rw [hq]; linarith [norm_nonneg (P - Q)]
      have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hB
      simp only [δ]
      linarith
    have hab : |a - b| ≤ D * (q * δ) := by
      have e : a - b = (SP - SQ) / roundDensity z +
          SQ * (roundDensity w - roundDensity z) / (roundDensity z * roundDensity w) := by
        simp only [a, b]; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_mul, abs_of_pos hz0, abs_of_pos (mul_pos hz0 hw0),
        abs_of_nonneg hSQ0, abs_sub_comm (roundDensity w)]
      have t1 : |SP - SQ| / roundDensity z ≤ 2 * B / s * (q * δ) := by
        refine (div_le_div₀ (by positivity) hSS hs0 (hr z hz).1).trans_eq ?_
        ring
      have t2 : SQ * |roundDensity z - roundDensity w| / (roundDensity z * roundDensity w) ≤
          2 * B * Lr / s ^ 2 * (q * δ) := by
        have hn : SQ * |roundDensity z - roundDensity w| ≤ 2 * B * q ^ 2 * (Lr * ‖z - w‖) :=
          mul_le_mul hSQ' ((hr z hz).2 w hw) (abs_nonneg _) (by positivity)
        have hd : s ^ 2 ≤ roundDensity z * roundDensity w := by
          rw [sq]; exact mul_le_mul (hr z hz).1 (hr w hw).1 hs0.le hz0.le
        refine (div_le_div₀ (by positivity) hn (by positivity) hd).trans ?_
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have e : q ^ 2 * ‖z - w‖ ≤ q * δ := by
          rw [sq, mul_assoc]
          gcongr
          simp only [δ]
          linarith [norm_nonneg (P - Q), mul_nonneg (by linarith : (0 : ℝ) ≤ q)
            (norm_nonneg (x - y))]
        have := mul_le_mul_of_nonneg_left e (mul_nonneg hB hLr)
        linarith
      simp only [D, add_mul]
      linarith
    have hpos : 0 < κ * q ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left ((abs_rpow_sub_rpow_le (by linarith) (by linarith) hε
      hε1).trans (mul_le_mul hab (Real.rpow_le_rpow_of_nonpos hpos hmax (by linarith))
        (Real.rpow_nonneg (le_max_of_le_left (by linarith)) _) (by positivity))) (by linarith)).trans ?_
    rw [Real.mul_rpow hκ.le (sq_nonneg _), Real.rpow_sub_one hκ.ne',
      Real.rpow_sub_one (by positivity : q ^ 2 ≠ 0), hqε]
    calc q * (D * (q * δ) * (κ ^ ε / κ * (q ^ (2 * ε) / q ^ 2)))
        = κ ^ ε * (D / κ * q ^ (2 * ε) * δ) := by field_simp
      _ ≤ 1 * (D / κ * q ^ (2 * ε) * δ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one hκ.le hκ1 hε) (by positivity)
      _ ≤ _ := by
          rw [one_mul]
          gcongr
          linarith

/-- **The structure conditions** of the Euler-Lagrange system on a disc. -/
theorem exists_isQuasilinear [FiniteDimensional ℝ E] (hG : ContDiff ℝ ∞ G)
    (hs : ∀ x v w, G x v w = G x w v) (hpos : ∀ x v, v ≠ 0 → 0 < G x v v) {K : Set E}
    (hK : IsCompact K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (r : ℝ) :
    ∃ c C, IsQuasilinear (ball (0 : ℂ) r) K (2 * ε) c C (principalPart G ε) (lowerPart G ε) := by
  obtain ⟨c, hc, B, hB1, hb⟩ := exists_field_bounds hG hK hpos
  have hB : 0 ≤ B := by linarith
  have hp : ∀ x v, 0 ≤ G x v v := fun x v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos x v hv).le
  obtain ⟨κ, hκ, A, hA, hwt⟩ := exists_weight_bounds (ε := ε) hc hB (fun x hx => (hb x hx).1)
    (fun x hx => (hb x hx).2.1) (fun x hx y hy => ((hb x hx).2.2.2 y hy).1) hε (by linarith) r
  set W : ℂ → E → (ℂ →L[ℝ] E) → ℝ := fun z x P =>
    weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) with hW
  have ha0 : ∀ z x P, 0 ≤ 1 + pairForm (G x) (derivPair P) (derivPair P) / roundDensity z :=
    fun z x P => add_nonneg zero_le_one
      (div_nonneg (add_nonneg (hp x _) (hp x _)) (roundDensity_pos z).le)
  have hW0 : ∀ z x P, 0 ≤ W z x P := fun z x P => Real.rpow_nonneg (ha0 z x P) _
  have hcont : Continuous fun p : ℂ × E × (ℂ →L[ℝ] E) => W p.1 p.2.1 p.2.2 := by
    refine Continuous.rpow_const (continuous_const.add (Continuous.div₀ ?_
      (continuous_roundDensity.comp continuous_fst) fun p => (roundDensity_pos _).ne'))
      fun p => Or.inr hε
    simp only [pairForm, derivPair]
    have := hG.continuous
    fun_prop
  refine ⟨c / 4 * κ, 4 * A * B,
    { growth_nonneg := by linarith
      growth_le_one := by linarith
      pos := by positivity
      nonneg := by positivity
      continuous_principal := ?_
      continuous_lower := ?_
      monotone := ?_
      principal_le := ?_
      lower_le := ?_
      principal_zero := fun z _ x _ => by ext R; simp [principalPart_apply, pairForm, derivPair]
      lower_zero := fun z _ x _ => by ext ξ; simp [lowerPart_apply, pairForm, derivPair] }⟩
  · simp only [principalPart]
    have := hG.continuous
    exact hcont.smul (by fun_prop)
  · simp only [lowerPart]
    have := hG.continuous_fderiv (by simp)
    exact (hcont.div_const 2).smul (by fun_prop)
  · intro z hz x hx P Q
    set q := 1 + ‖P‖ + ‖Q‖
    have hq : 0 ≤ q := by positivity
    set S : (ℂ →L[ℝ] E) → ℝ := fun P => pairForm (G x) (derivPair P) (derivPair P)
    have hid : (principalPart G ε z x P - principalPart G ε z x Q) (P - Q) =
        (W z x P + W z x Q) / 2 * S (P - Q) + (W z x P - W z x Q) / 2 * (S P - S Q) := by
      simp only [sub_apply, principalPart_apply, W, S, pairForm, derivPair, map_sub,
        hs x (Q 1) (P 1), hs x (Q I) (P I)]
      ring
    have hsame : 0 ≤ (W z x P - W z x Q) * (S P - S Q) := by
      rcases le_total (S Q) (S P) with hle | hle
      · exact mul_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (ha0 z x Q)
          (add_le_add le_rfl (div_le_div_of_nonneg_right hle (roundDensity_pos z).le)) hε))
          (sub_nonneg.2 hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow (ha0 z x P)
          (add_le_add le_rfl (div_le_div_of_nonneg_right hle (roundDensity_pos z).le)) hε))
          (sub_nonpos.2 hle)
    have h3 : κ * q ^ (2 * ε) * (c / 2 * ‖P - Q‖ ^ 2) ≤ (W z x P + W z x Q) * S (P - Q) :=
      mul_le_mul (hwt z hz z hz x hx x hx P Q).1 (le_pairForm_derivPair hc.le (hb x hx).1 _)
        (by positivity) (add_nonneg (hW0 z x P) (hW0 z x Q))
    rw [hid]
    linarith
  · intro z hz w hw x hx y hy P Q
    obtain ⟨-, hWle, hWsub⟩ := hwt z hz w hw x hx y hy P Q
    set q := 1 + ‖P‖ + ‖Q‖
    have hq : 0 ≤ q := by positivity
    set δ := ‖P - Q‖ + q * (‖z - w‖ + ‖x - y‖)
    refine opNorm_le_bound _ (by positivity) fun R => ?_
    set LP := pairForm (G x) (derivPair P) (derivPair R)
    set LQ := pairForm (G y) (derivPair Q) (derivPair R)
    have hPq : ‖P‖ ≤ q := by linarith [norm_nonneg Q]
    have h1 : |LP| ≤ 2 * B * (q * ‖R‖) :=
      (abs_pairForm_derivPair_le (hb x hx).2.1 P R).trans (by gcongr)
    have h2 : |LP - LQ| ≤ 2 * B * (δ * ‖R‖) := by
      refine (abs_pairForm_derivPair_sub_le ((hb x hx).2.2.2 y hy).1 (hb y hy).2.1 P Q R R).trans ?_
      rw [sub_self, norm_zero, mul_zero, add_zero]
      have e : ‖x - y‖ * (‖P‖ * ‖R‖) ≤ q * (‖z - w‖ + ‖x - y‖) * ‖R‖ := by
        calc ‖x - y‖ * (‖P‖ * ‖R‖) ≤ (‖z - w‖ + ‖x - y‖) * (q * ‖R‖) := by
              gcongr; linarith [norm_nonneg (z - w)]
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left e hB
      simp only [δ]
      linarith
    have e : (principalPart G ε z x P - principalPart G ε w y Q) R =
        (W z x P - W w y Q) * LP + W w y Q * (LP - LQ) := by
      simp only [sub_apply, principalPart_apply, W, LP, LQ]
      ring
    rw [e, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 w y Q)]
    calc |W z x P - W w y Q| * |LP| + W w y Q * |LP - LQ|
        ≤ |W z x P - W w y Q| * (2 * B * (q * ‖R‖)) + A * q ^ (2 * ε) * (2 * B * (δ * ‖R‖)) := by
          gcongr
      _ = q * |W z x P - W w y Q| * (2 * B * ‖R‖) + A * q ^ (2 * ε) * (2 * B * (δ * ‖R‖)) := by
          ring
      _ ≤ A * q ^ (2 * ε) * δ * (2 * B * ‖R‖) + A * q ^ (2 * ε) * (2 * B * (δ * ‖R‖)) :=
          add_le_add (mul_le_mul_of_nonneg_right hWsub (by positivity)) le_rfl
      _ = _ := by simp only [δ]; ring
  · intro z hz w hw x hx y hy P Q
    obtain ⟨-, hWle, hWsub⟩ := hwt z hz w hw x hx y hy P Q
    set q := 1 + ‖P‖ + ‖Q‖
    have hq : 0 ≤ q := by positivity
    set δ := ‖P - Q‖ + q * (‖z - w‖ + ‖x - y‖)
    refine opNorm_le_bound _ (by positivity) fun ξ => ?_
    set MP := pairForm (fderiv ℝ G x ξ) (derivPair P) (derivPair P)
    set MQ := pairForm (fderiv ℝ G y ξ) (derivPair Q) (derivPair Q)
    have hPq : ‖P‖ ≤ q := by linarith [norm_nonneg Q]
    have hD : ∀ v ∈ K, ‖fderiv ℝ G v ξ‖ ≤ B * ‖ξ‖ := fun v hv =>
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb v hv).2.2.1 (norm_nonneg _))
    have hDxy : ‖fderiv ℝ G x ξ - fderiv ℝ G y ξ‖ ≤ B * ‖x - y‖ * ‖ξ‖ :=
      ((fderiv ℝ G x - fderiv ℝ G y).le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_right ((hb x hx).2.2.2 y hy).2 (norm_nonneg _))
    have h1 : |MP| ≤ 2 * (B * ‖ξ‖) * (q * q) :=
      (abs_pairForm_derivPair_le (hD x hx) P P).trans (by gcongr)
    have h2 : |MP - MQ| ≤ 2 * (B * ‖ξ‖) * (q * δ) := by
      refine (abs_pairForm_derivPair_sub_le hDxy (hD y hy) P Q P Q).trans ?_
      have e1 : ‖x - y‖ * (‖P‖ * ‖P‖) ≤ q * (q * (‖z - w‖ + ‖x - y‖)) := by
        calc ‖x - y‖ * (‖P‖ * ‖P‖) ≤ (‖z - w‖ + ‖x - y‖) * (q * q) := by
              gcongr; linarith [norm_nonneg (z - w)]
          _ = _ := by ring
      have e2 : ‖P - Q‖ * ‖P‖ + ‖Q‖ * ‖P - Q‖ ≤ q * ‖P - Q‖ := by
        simp only [q]; linarith [norm_nonneg (P - Q)]
      have := mul_le_mul_of_nonneg_left (add_le_add e1 e2)
        (mul_nonneg hB (norm_nonneg ξ))
      simp only [δ]
      linarith
    have e : (lowerPart G ε z x P - lowerPart G ε w y Q) ξ =
        ((W z x P - W w y Q) * MP + W w y Q * (MP - MQ)) / 2 := by
      simp only [sub_apply, lowerPart_apply, W, MP, MQ]
      ring
    rw [e, Real.norm_eq_abs, abs_div, abs_two]
    refine (div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 w y Q)]
    calc (|W z x P - W w y Q| * |MP| + W w y Q * |MP - MQ|) / 2
        ≤ (|W z x P - W w y Q| * (2 * (B * ‖ξ‖) * (q * q)) +
            A * q ^ (2 * ε) * (2 * (B * ‖ξ‖) * (q * δ))) / 2 := by
          gcongr
      _ = q * |W z x P - W w y Q| * (B * ‖ξ‖ * q) + A * q ^ (2 * ε) * (B * ‖ξ‖ * (q * δ)) := by
          ring
      _ ≤ A * q ^ (2 * ε) * δ * (B * ‖ξ‖ * q) + A * q ^ (2 * ε) * (B * ‖ξ‖ * (q * δ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hWsub (by positivity)) le_rfl
      _ ≤ _ := by
          have : 0 ≤ A * q ^ (2 * ε) * δ * (B * ‖ξ‖ * q) := by positivity
          linarith

end Riemannian.Width
