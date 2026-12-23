/-
One-forms relative to a moving curve are positive far from it, if they grow fast.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeEstimate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNeckForm

/-!
# The growth that makes a one-form positive far from a moving curve

Far from a moving curve a one-form that vanishes on its surface is cut off. Its derivative is still
positive on complex lines, if the one-form grows fast enough and the field is near the direction of
the lines.

## Main result

* `SeibergWitten.HeegaardPlug.Guide.exists_isPositiveForm_far`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The lengths given by `ν` are those in strips of the height `g`, up to a factor. -/
private theorem sqrt_turnSq_bounds {R g : ℝ} {ν : ℂ} (hg : 0 < g) (hR : 1 ≤ R)
    (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) (a : ℂ) :
    √(turnSq ν (a, 0)) ≤ 4 * R ^ 2 * stripNorm g (a, 0) ∧
      stripNorm g (a, 0) ≤ 4 * R ^ 2 * √(turnSq ν (a, 0)) := by
  obtain ⟨h1, h2, h3⟩ := turnSq_bounds hg hR hν a
  have h0 := Real.sq_sqrt hg.le
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hT : 0 ≤ turnSq ν (a, 0) := by
    rw [turnSq_eq hν0.ne']
    positivity
  have hR4 : 5 * R ^ 3 ≤ (3 * R ^ 2) ^ 2 := by
    have h4 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h5 : 0 ≤ R ^ 4 := by positivity
    calc 5 * R ^ 3 ≤ 9 * R ^ 4 := by linarith
      _ = _ := by ring
  have hs : g * a.re ^ 2 + a.im ^ 2 / g ≤ stripNorm g (a, 0) ^ 2 := by
    have h4 : g * a.re ^ 2 + a.im ^ 2 / g = (√g * |a.re|) ^ 2 + (|a.im| / √g) ^ 2 := by
      rw [mul_pow, div_pow, h0, sq_abs, sq_abs]
    rw [h4, stripNorm]
    have h5 : 0 ≤ √g * |a.re| * (|a.im| / √g) := by positivity
    simp only [abs_zero, add_zero]
    linarith
  constructor
  · refine (Real.sqrt_le_left ?_).2 ?_
    · unfold stripNorm
      positivity
    · calc turnSq ν (a, 0) ≤ (3 * R ^ 2) ^ 2 * stripNorm g (a, 0) ^ 2 :=
            h1.trans (mul_le_mul hR4 hs (by positivity) (by positivity))
        _ ≤ (4 * R ^ 2) ^ 2 * stripNorm g (a, 0) ^ 2 := by
          gcongr
          norm_num
        _ = _ := by ring
  · have h4 : √g * |a.re| ≤ 3 * R ^ 2 * √(turnSq ν (a, 0)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow (3 * R ^ 2), h0, sq_abs, Real.sq_sqrt hT]
      exact h2.trans (mul_le_mul_of_nonneg_right hR4 hT)
    have h5 : |a.im| / √g ≤ R * √(turnSq ν (a, 0)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, mul_pow, h0, sq_abs, Real.sq_sqrt hT, div_le_iff₀ hg]
      refine h3.trans ((mul_le_mul_of_nonneg_right hν.2.1 hT).trans ?_)
      have h6 : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
      have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hg.le hT)
      linarith
    have h6 : R * √(turnSq ν (a, 0)) ≤ R ^ 2 * √(turnSq ν (a, 0)) := by
      gcongr
      exact le_self_pow₀ hR two_ne_zero
    simp only [stripNorm, abs_zero, add_zero]
    linarith

private theorem abs_sq_add_sq_sub_one_le {a b : ℝ} (ha : a ^ 2 ≤ 1 / 128) (hb : |b - 1| ≤ 1 / 128) :
    |a ^ 2 + b ^ 2 - 1| ≤ 1 / 16 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg a]

/-- A one-form is positive if its magnetic part is near the field and its electric part is large
along the field. -/
private theorem isPositiveForm_of_slow {σ g Q P p T T' : ℝ} {ν : ℂ} {V : ℂ × ℝ}
    {f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ} {x : ℝ × ℂ × ℝ} (hσ : σ ^ 2 = 1) (hg : 0 < g) (hν : 0 < ν.im)
    (hQ : 1 ≤ Q) (hn : ∀ a : ℂ, √(turnSq ν (a, 0)) ≤ Q * stripNorm g (a, 0) ∧
      stripNorm g (a, 0) ≤ Q * √(turnSq ν (a, 0))) (hgν : g ≤ Q ^ 2 * ν.im)
    (hp : 8 * ν.im * p ^ 2 ≤ P) (hT'0 : 0 ≤ T') :
    let f' := fderiv ℝ f x
    let y := x.2.1.im - (f x).1.1
    let N := stripNorm g (V - (0, 1))
    (f' (0, 1, 0)).1 = 0 → √g * |(f' (0, I, 0)).1.2| ≤ T → |(f' (0, 0, 1)).1.1| ≤ T * √g →
      |(f' (0, I, 0)).1.1| ≤ T → |(f' (0, I, 0)).1.1| ≤ 1 / 128 → N ≤ T → 128 * Q ^ 2 * N ≤ 1 →
      128 * Q ^ 2 * N * T ≤ 1 →
      (∀ v : ℂ × ℝ, |(f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2 + σ *
        (P * v.2 * y ^ 2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1))| + |timeForm f x (0, v)| ≤
          T * stripNorm g (v.1, 0) + T' * |v.2|) →
      T' * N ≤ T → 128 * T' ≤ P * y ^ 2 → (128 * Q * T) ^ 2 ≤ P * y ^ 2 →
      (256 * Q * N) ^ 2 * (P * y ^ 2) ≤ 1 →
      IsPositiveForm σ (49 / 64 * (P * y ^ 2) / 16) ν V f x := by
  intro f' y N hx hW1 hW2 hW3 hW4 hNT hN hNT' hR hTN hT' hT hNP
  have hσ' : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hN0 : 0 ≤ N := by
    simp only [N, stripNorm]
    positivity
  have hT0 : 0 ≤ T := hN0.trans hNT
  have hsq (a : ℂ) (t : ℝ) : turnSq ν (a, t) = √(turnSq ν (a, 0)) ^ 2 + t ^ 2 := by
    rw [Real.sq_sqrt]
    · simp [turnSq]
    · rw [turnSq_eq hν.ne']
      positivity
  have hsn (v : ℂ × ℝ) : √(turnSq ν (v.1, 0)) ≤ √(turnSq ν v) ∧ |v.2| ≤ √(turnSq ν v) := by
    have h1 := hsq v.1 v.2
    refine ⟨Real.sqrt_le_sqrt ?_, Real.abs_le_sqrt ?_⟩
    · rw [show v = (v.1, v.2) from rfl, h1, Real.sq_sqrt]
      · linarith [sq_nonneg v.2]
      · rw [turnSq_eq hν.ne']
        positivity
    · rw [show v = (v.1, v.2) from rfl, h1]
      linarith [sq_nonneg √(turnSq ν (v.1, 0))]
  -- the field
  have hV1 : stripNorm g (V.1, 0) + |V.2 - 1| = N := by
    simp [N, stripNorm]
  have hV1' : 0 ≤ stripNorm g (V.1, 0) := by
    unfold stripNorm
    positivity
  have hV2 : |V.2 - 1| ≤ N := by linarith
  have hV3 : stripNorm g (V.1, 0) ≤ N := by linarith [abs_nonneg (V.2 - 1)]
  have hN1 : N ≤ 1 / 128 := by
    have h1 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    nlinarith
  have hV4 : |V.2| ≤ 129 / 128 := by
    have h1 := abs_le.1 (hV2.trans hN1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hV5 : √(turnSq ν (V.1, 0)) ≤ Q * N :=
    (hn V.1).1.trans (mul_le_mul_of_nonneg_left hV3 (by linarith))
  have hV6 : |turnSq ν V - 1| ≤ 1 / 16 := by
    rw [show V = (V.1, V.2) from rfl, hsq V.1 V.2]
    refine abs_sq_add_sq_sub_one_le ?_ (hV2.trans hN1)
    calc √(turnSq ν (V.1, 0)) ^ 2 ≤ (Q * N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV5 2
      _ = Q ^ 2 * N * N := by ring
      _ ≤ 1 / 128 * 1 := by
        gcongr
        · linarith
        · linarith
      _ = _ := mul_one _
  -- the magnetic part
  set W : ℂ × ℝ := (⟨(f' (0, I, 0)).1.2, (f' (0, 0, 1)).1.1 - (f' (0, 1, 0)).1.2⟩,
    1 - (f' (0, I, 0)).1.1) with hW
  have hWim : W.1.im = (f' (0, 0, 1)).1.1 := by simp [W, hx]
  have hW5 : stripNorm g ((W - V).1, 0) ≤ 3 * T := by
    have h1 : √g * |W.1.re - V.1.re| ≤ T + √g * |V.1.re| := by
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hsg.le).trans ?_
      rw [mul_add]
      exact add_le_add_left hW1 _
    have h2 : |W.1.im - V.1.im| / √g ≤ T + |V.1.im| / √g := by
      have h3 : |W.1.im| / √g ≤ T := by
        rwa [hWim, div_le_iff₀ hsg]
      refine (div_le_div_of_nonneg_right (abs_sub _ _) hsg.le).trans ?_
      rw [add_div]
      exact add_le_add_left h3 _
    have h3 : √g * |V.1.re| + |V.1.im| / √g ≤ T := by
      have h3 := hV3.trans hNT
      simpa [stripNorm] using h3
    simp only [stripNorm, Prod.fst_sub, sub_re, sub_im, abs_zero, add_zero]
    linarith
  have hW6 : |(W - V).2| ≤ 2 * T ∧ |(W - V).2| ≤ 1 / 64 := by
    have h1 : (W - V).2 = -((f' (0, I, 0)).1.1 + (V.2 - 1)) := by
      simp [W]
      ring
    rw [h1, abs_neg]
    have h2 := abs_add_le (f' (0, I, 0)).1.1 (V.2 - 1)
    constructor <;> linarith
  have hW7 : √(turnSq ν ((W - V).1, 0)) ≤ Q * (3 * T) :=
    (hn _).1.trans (mul_le_mul_of_nonneg_left hW5 (by linarith))
  -- the growth
  have hP : 0 ≤ P := le_trans (by positivity) hp
  obtain ⟨G, hG0, hG2⟩ : ∃ G : ℝ, 0 ≤ G ∧ G ^ 2 = P * y ^ 2 :=
    ⟨√(P * y ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  rw [← hG2] at hT' hT hNP ⊢
  have hQ0 : 0 ≤ Q := by linarith
  have hTG : 128 * (Q * T) ≤ G := by
    refine le_of_sq_le_sq ?_ hG0
    rwa [← mul_assoc]
  have hNG : 256 * (Q * N * G) ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).1 (le_trans (le_of_eq ?_) hNP)
    ring
  have hTG' : 128 * T ≤ G := by linarith [mul_le_mul_of_nonneg_right hQ hT0]
  have hpy : |2 * p * y * √ν.im| ≤ 5 / 7 * G := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hp (sq_nonneg y)
    rw [← hG2] at h1
    rw [mul_pow, Real.sq_sqrt hν.le]
    linarith [sq_nonneg G]
  have hpy' {a b : ℝ} (h : |a| ≤ √ν.im * b) : |2 * p * y * a| ≤ 5 / 7 * G * b := by
    have h0 := Real.sqrt_pos.2 hν
    have h1 : |a / √ν.im| ≤ b := by
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      linarith
    refine (le_of_eq (congrArg _ ?_)).trans (mul_bound hpy h1)
    field_simp
  have hgQ : √g ≤ √ν.im * Q := by
    rw [← Real.sqrt_sq hQ0, ← Real.sqrt_mul hν.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hf (v : ℂ × ℝ) : v.1.im - (f' (0, v)).1.1 = v.1.im * W.2 - v.2 * W.1.im := by
    have h1 : ((0 : ℝ), v) = v.1.re • (0, (1 : ℂ), (0 : ℝ)) + (v.1.im • (0, I, (0 : ℝ)) +
        v.2 • (0, (0 : ℂ), (1 : ℝ))) := by
      refine Prod.ext (by simp) (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp
    rw [h1, map_add, map_add, map_smul, map_smul, map_smul]
    simp [W, hx]
    ring
  have hR' (c : ℝ) (hc : c ∈ Icc (-1) 1) (v : ℂ × ℝ) :
      |σ * ((f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2 -
        c * timeForm f x (0, v)) + (G ^ 2 * v.2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1))| ≤
          T * stripNorm g (v.1, 0) + T' * |v.2| := by
    refine le_trans ?_ (hR v)
    have h1 := sub_bound (le_refl |(f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 -
      (f' (0, v)).2 + σ * (P * v.2 * y ^ 2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1))|)
      (mul_bound (abs_le.2 hc) (le_refl |timeForm f x (0, v)|))
    have h2 := mul_bound hσ'.le h1
    rw [one_mul, one_mul] at h2
    refine le_trans (le_of_eq (congrArg _ ?_)) h2
    rw [hG2]
    linear_combination -(P * v.2 * y ^ 2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1)) * hσ
  refine isPositiveForm_of_far (δ := 4 * (Q * T)) (L := 13 / 16 * G) hσ hν hV6
    (by positivity) ?_ ?_ (fun c hc => ⟨?_, fun v hv => ?_⟩) ?_
  · change turnSq ν (W - V) ≤ _
    rw [show W - V = ((W - V).1, (W - V).2) from rfl, hsq, ← sq_abs (W - V).2]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hW7 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hW6.1.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hT0 hQ) two_pos.le)) 2
    linarith [sq_nonneg (Q * T)]
  · change |(conj V.1 * quarterTurn ν (W - V).1).im + V.2 * (W - V).2| ≤ 1 / 8
    have h1 := ((abs_im_conj_mul_le hν V.1 (W - V).1).2.trans
      (mul_le_mul hV5 hW7 (Real.sqrt_nonneg _) (by positivity)))
    exact (add_bound h1 (mul_bound hV4 hW6.2)).trans (by linarith)
  · have h1 : V.1.im - (f' (0, V)).1.1 = V.1.im * W.2 - V.2 * W.1.im := hf V
    have h2 := (abs_le.1 (hR' c hc V)).2
    have h3 : |V.1.im| ≤ √g * T := by
      have h3 : |V.1.im| / √g ≤ T := by
        refine le_trans ?_ (hV3.trans hNT)
        simp only [stripNorm, abs_zero, add_zero]
        exact le_add_of_nonneg_left (by positivity)
      rw [div_le_iff₀ hsg] at h3
      linarith
    have h4 : |W.2| ≤ 129 / 128 := by
      have h4 := abs_le.1 hW4
      exact abs_le.2 ⟨by simp only [W]; linarith, by simp only [W]; linarith⟩
    have h5 : |V.1.im * W.2 - V.2 * W.1.im| ≤ √ν.im * (3 * (Q * T)) := by
      rw [hWim]
      refine (sub_bound (mul_bound h3 h4) (mul_bound hV4 hW2)).trans ?_
      have h5 := mul_le_mul_of_nonneg_right hgQ hT0
      linarith [mul_nonneg hsg.le hT0]
    have h6 := (abs_le.1 (hpy' h5)).1
    rw [← h1] at h6
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 (hV2.trans hN1)).1 (sq_nonneg G)
    have h8 := mul_le_mul_of_nonneg_left hTG hG0
    have h9 : T * stripNorm g (V.1, 0) ≤ G * (G / 128) := by
      refine (mul_le_mul_of_nonneg_left (hV3.trans hNT) hT0).trans ?_
      exact mul_le_mul (by linarith) (by linarith) hT0 hG0
    have h10 : T' * |V.2| ≤ G ^ 2 / 128 * (129 / 128) :=
      mul_le_mul (by linarith) hV4 (abs_nonneg _) (by positivity)
    change 49 / 64 * G ^ 2 ≤ -σ * ((f' (1, 0)).1.1 * V.1.re + (f' (1, 0)).1.2 * V.2 -
      (f' (0, V)).2 - c * timeForm f x (0, V))
    linarith [sq_nonneg G]
  · have hvn := hsn v
    set n := √(turnSq ν v) with hn'
    have hn0 : 0 ≤ n := Real.sqrt_nonneg _
    have h1 : |v.2| ≤ 2 * (Q * N) * n := by
      have h1 := (abs_im_conj_mul_le hν V.1 v.1).2.trans
        (mul_le_mul hV5 hvn.1 (Real.sqrt_nonneg _) (by positivity))
      rw [show (conj V.1 * quarterTurn ν v.1).im = -(V.2 * v.2) by linarith, abs_neg, abs_mul] at h1
      have h2 : 1 / 2 ≤ |V.2| := by
        refine le_trans ?_ (le_abs_self _)
        linarith [(abs_le.1 (hV2.trans hN1)).1]
      linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg v.2)]
    have h2 : |v.1.im| ≤ √ν.im * n := by
      rw [hn', ← Real.sqrt_mul hν.le]
      refine Real.abs_le_sqrt ?_
      have h2 : v.1.im ^ 2 / ν.im ≤ turnSq ν v := by
        rw [turnSq_eq hν.ne']
        have : 0 ≤ ν.im * (v.1.re - ν.re / ν.im * v.1.im) ^ 2 := by positivity
        linarith [sq_nonneg v.2]
      rw [div_le_iff₀ hν] at h2
      linarith
    have h3 : |W.2| ≤ 129 / 128 := by
      have h4 := abs_le.1 hW4
      exact abs_le.2 ⟨by simp only [W]; linarith, by simp only [W]; linarith⟩
    have h4 : |v.1.im - (f' (0, v)).1.1| ≤ √ν.im * (129 / 128 * n + n / 64) := by
      rw [hf, hWim]
      refine (sub_bound (mul_bound h2 h3) (mul_bound h1 hW2)).trans ?_
      have h5 : 2 * (Q * N) * n * (T * √g) ≤ √ν.im * (n / 64) := by
        calc 2 * (Q * N) * n * (T * √g) ≤ 2 * (Q * N) * n * (T * (√ν.im * Q)) := by gcongr
          _ = √ν.im * (n / 64) * (128 * Q ^ 2 * N * T) := by ring
          _ ≤ √ν.im * (n / 64) := mul_le_of_le_one_right (by positivity) hNT'
      linarith
    have h5 : |G ^ 2 * v.2| ≤ G / 128 * n := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg G)]
      calc G ^ 2 * |v.2| ≤ G ^ 2 * (2 * (Q * N) * n) := by gcongr
        _ = G / 128 * n * (256 * (Q * N * G)) := by ring
        _ ≤ G / 128 * n := mul_le_of_le_one_right (by positivity) hNG
    have h6 : T * stripNorm g (v.1, 0) ≤ G / 128 * n := by
      calc T * stripNorm g (v.1, 0) ≤ T * (Q * n) := by
            gcongr
            exact (hn v.1).2.trans (mul_le_mul_of_nonneg_left hvn.1 hQ0)
        _ = Q * T * n := by ring
        _ ≤ G / 128 * n := by
            gcongr
            linarith
    have h7 : T' * |v.2| ≤ G / 64 * n := by
      calc T' * |v.2| ≤ T' * (2 * (Q * N) * n) := by gcongr
        _ = 2 * Q * (T' * N) * n := by ring
        _ ≤ 2 * Q * T * n := by gcongr
        _ ≤ G / 64 * n := by
            gcongr
            linarith
    have h8 := sub_bound (hR' c hc v) (add_bound h5 (hpy' h4))
    rw [add_sub_cancel_right, abs_mul, hσ', one_mul] at h8
    refine h8.trans ?_
    linarith [mul_nonneg hG0 hn0]
  · have h1 : 13 / 16 * G + 4 * (Q * T) ≤ 7 / 8 * G := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith

/-- The magnetic part of the derivative of a relative one-form. -/
private theorem magnetic_bound {M χ k k' l l' y Y g e b b' : ℝ} (hM : 1 ≤ M) (hg : 0 < g)
    (hχ : |χ| ≤ 1) (hl : |l| ≤ 2) (hle : |1 - l| ≤ e) (hl' : |l'| ≤ M) (hy : |y| ≤ g) (he : e ≤ 1)
    (hY : |Y| ≤ e * g) (hk : |k| ≤ M / g) (hk' : |k'| * e ≤ M) (hb : |b| ≤ M)
    (hb' : |b'| ≤ M * g) :
    |(k * (l * (y - Y)) + χ * l) * b| ≤ 6 * M ^ 2 ∧
      |k' * (y - l * (y - Y)) - χ * (l' * (y - Y) - l * b')| ≤ 7 * M * g ∧
        |k * (y - l * (y - Y)) + χ * (1 - l)| ≤ 4 * M * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans hle
  have hYg : |Y| ≤ g := hY.trans (mul_le_of_le_one_left hg.le he)
  have h1 : |y - l * (y - Y)| ≤ 3 * e * g := by
    have h1 := add_bound (mul_bound hle hy) (mul_bound hl hY)
    rw [show y - l * (y - Y) = (1 - l) * y + l * Y by ring]
    linarith
  have h2 : |y - Y| ≤ 2 * g := (sub_bound hy hYg).trans (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_bound (add_bound (mul_bound hk (mul_bound hl h2)) (mul_bound hχ hl)) hb).trans ?_
    rw [show (M / g * (2 * (2 * g)) + 1 * 2) * M = 4 * M ^ 2 + 2 * M by
      field_simp
      ring]
    nlinarith
  · have h3 : |k' * (y - l * (y - Y))| ≤ 3 * M * g := by
      refine (mul_bound (le_refl |k'|) h1).trans ?_
      calc |k'| * (3 * e * g) = 3 * (|k'| * e) * g := by ring
        _ ≤ 3 * M * g := by gcongr
    refine (sub_bound h3 (mul_bound hχ (sub_bound (mul_bound hl' h2) (mul_bound hl hb')))).trans ?_
    linarith
  · refine (add_bound (mul_bound hk h1) (mul_bound hχ hle)).trans ?_
    rw [show M / g * (3 * e * g) = 3 * (M * e) by field_simp]
    nlinarith

/-- The electric part of the derivative of a relative one-form, up to its growth. -/
private theorem electric_bound {σ M χ k k' l ls lt y Y g a a' b b' w S C q q' v₁ v₂ v₃ : ℝ}
    (hσ : |σ| ≤ 1) (hM : 1 ≤ M) (hg : 0 < g) (hχ : |χ| ≤ 1) (hl : |l| ≤ 2) (hls : |ls| ≤ M)
    (hlt : |lt| ≤ M) (hy : |y| ≤ g) (hY : |Y| ≤ g) (hk : |k| ≤ M / g) (ha : |a| ≤ M)
    (ha' : |a'| ≤ M * g) (hb : |b| ≤ M) (hb' : |b'| ≤ M * g) (hw : |w| ≤ M) (hS : |S| ≤ 1)
    (hC : |C| ≤ 1) (hq : |q| ≤ M * g) (hq' : |q'| ≤ M * g) :
    |χ * (ls * (y - Y) - l * a') * (b * v₃ - v₁) - ((k * v₂ + k' * v₃) * (l * (y - Y)) +
        χ * (lt * v₃ * (y - Y) + l * (v₂ - v₃ * b'))) * a + σ * ((q' * v₃ * χ +
          q * (k * v₂ + k' * v₃)) * (1 - C) + q * χ * (w * S * (v₁ - v₃ * b)))| +
      |(χ * (y - l * (y - Y)) - y) * v₁ + χ * (l * (y - Y)) * b * v₃| ≤
        15 * M ^ 3 * (g * |v₁| + |v₂| + (1 + |k'|) * g * |v₃|) := by
  have h₁ := le_refl |v₁|
  have h₂ := le_refl |v₂|
  have h₃ := le_refl |v₃|
  have hk' := le_refl |k'|
  have hu : |y - Y| ≤ 2 * g := (sub_bound hy hY).trans (by linarith)
  have e0 := add_bound (mul_bound hk h₂) (mul_bound hk' h₃)
  have e1 := mul_bound (mul_bound hχ (sub_bound (mul_bound hls hu) (mul_bound hl ha')))
    (sub_bound (mul_bound hb h₃) h₁)
  have e2 := add_bound (mul_bound (mul_bound hlt h₃) hu) (mul_bound hl (sub_bound h₂
    (mul_bound h₃ hb')))
  have e3 := mul_bound (add_bound (mul_bound e0 (mul_bound hl hu)) (mul_bound hχ e2)) ha
  have e4 := mul_bound (add_bound (mul_bound (mul_bound hq' h₃) hχ) (mul_bound hq e0))
    (sub_bound abs_one.le hC)
  have e5 := mul_bound (mul_bound hq hχ) (mul_bound (mul_bound hw hS)
    (sub_bound h₁ (mul_bound h₃ hb)))
  have h1 := add_bound (sub_bound e1 e3) (mul_bound hσ (add_bound e4 e5))
  have h2 := add_bound (mul_bound (sub_bound (mul_bound hχ (sub_bound hy (mul_bound hl hu))) hy) h₁)
    (mul_bound (mul_bound (mul_bound hχ (mul_bound hl hu)) hb) h₃)
  refine (add_le_add h1 h2).trans ?_
  have m1 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have m2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have m4 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  calc _ = (4 * M + M ^ 2 + 6) * (g * |v₁|) + (6 * M ^ 2 + 2 * M) * |v₂| +
        (M ^ 3 + 8 * M ^ 2 + 6 * M) * (g * |v₃|) + 6 * M * (|k'| * g * |v₃|) := by
        field_simp
        ring
    _ ≤ 15 * M ^ 3 * (g * |v₁|) + 15 * M ^ 3 * |v₂| + 15 * M ^ 3 * (g * |v₃|) +
        15 * M ^ 3 * (|k'| * g * |v₃|) := by gcongr <;> linarith
    _ = _ := by ring

/-- The constants in the estimate far from the curve. -/
private theorem constants_bounds {M g e k N G : ℝ} (hM : 1 ≤ M) (hg : 0 < g) (hgM : g ≤ M)
    (hN : 0 ≤ N) (hNe : N ≤ e) (hk : 0 ≤ k) (hke : k * e ≤ M) (h1 : 2 ^ 17 * M ^ 10 * e ≤ 1)
    (h2 : (2 ^ 17 * M ^ 10) ^ 2 * (g + e ^ 2) ≤ G) (h3 : 2 ^ 17 * M ^ 10 * ((1 + k) * g) ≤ G)
    (h4 : (2 ^ 17 * M ^ 10 * N) ^ 2 * G ≤ 1) :
    let Q := 4 * M ^ 2
    let T := 30 * M ^ 5 * (√g + e)
    let T' := 15 * M ^ 3 * ((1 + k) * g)
    128 * Q ^ 2 * N ≤ 1 ∧ 128 * Q ^ 2 * N * T ≤ 1 ∧ T' * N ≤ T ∧ 128 * T' ≤ G ∧
      (128 * Q * T) ^ 2 ≤ G ∧ (256 * Q * N) ^ 2 * G ≤ 1 := by
  intro Q T T'
  have he : 0 ≤ e := hN.trans hNe
  have hM0 : 0 ≤ M := by linarith
  have hG : 0 ≤ G := le_trans (by positivity) h3
  have hpow {m n : ℕ} (h : m ≤ n) : M ^ m ≤ M ^ n := pow_le_pow_right₀ hM h
  have hsg : √g ≤ M := (Real.sqrt_le_left hM0).2 (hgM.trans (le_self_pow₀ hM two_ne_zero))
  have he1 : e ≤ M := by
    refine le_trans ?_ hM
    refine le_trans (le_mul_of_one_le_left he ?_) h1
    linarith [one_le_pow₀ hM (n := 10)]
  have hNe' : M ^ 10 * N ≤ M ^ 10 * e := by gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 128 * Q ^ 2 * N = 2048 * (M ^ 4 * N) := by
          simp only [Q]
          ring
      _ ≤ 2048 * (M ^ 10 * N) := by
          gcongr ?_ * (?_ * _)
          exact hpow (by norm_num)
      _ ≤ 1 := by
          have : 0 ≤ M ^ 10 * e := by positivity
          linarith
  · calc 128 * Q ^ 2 * N * T = 61440 * M ^ 9 * N * (√g + e) := by
          simp only [Q, T]
          ring
      _ ≤ 61440 * M ^ 9 * N * (M + M) := by gcongr
      _ = 122880 * (M ^ 10 * N) := by ring
      _ ≤ 1 := by
          have : 0 ≤ M ^ 10 * e := by positivity
          linarith
  · have h5 : (1 + k) * N ≤ 2 * M := by
      have h5 : k * N ≤ M := le_trans (by gcongr) hke
      linarith
    calc T' * N = 15 * M ^ 3 * ((1 + k) * N) * (√g * √g) := by
          simp only [T']
          rw [Real.mul_self_sqrt hg.le]
          ring
      _ ≤ 15 * M ^ 3 * (2 * M) * (M * √g) := by gcongr
      _ = 30 * M ^ 5 * √g := by ring
      _ ≤ T := by
          simp only [T]
          gcongr
          linarith
  · calc 128 * T' = 1920 * M ^ 3 * ((1 + k) * g) := by
          simp only [T']
          ring
      _ ≤ 2 ^ 17 * M ^ 10 * ((1 + k) * g) := by
          gcongr ?_ * ?_ * _
          · norm_num
          · exact hpow (by norm_num)
      _ ≤ G := h3
  · calc (128 * Q * T) ^ 2 = (15360 * M ^ 7) ^ 2 * (√g + e) ^ 2 := by
          simp only [Q, T]
          ring
      _ ≤ (15360 * M ^ 7) ^ 2 * (2 * (g + e ^ 2)) := by
          gcongr
          have h5 := Real.sq_sqrt hg.le
          linarith [sq_nonneg (√g - e)]
      _ = (15360 ^ 2 * 2) * (M ^ 7) ^ 2 * (g + e ^ 2) := by ring
      _ ≤ (2 ^ 17) ^ 2 * (M ^ 10) ^ 2 * (g + e ^ 2) := by
          gcongr ?_ * ?_ ^ 2 * _
          · norm_num
          · exact hpow (by norm_num)
      _ = (2 ^ 17 * M ^ 10) ^ 2 * (g + e ^ 2) := by ring
      _ ≤ G := h2
  · refine le_trans ?_ h4
    gcongr ?_ ^ 2 * _
    simp only [Q]
    calc 256 * (4 * M ^ 2) * N = 1024 * M ^ 2 * N := by ring
      _ ≤ 2 ^ 17 * M ^ 10 * N := by
          gcongr ?_ * ?_ * _
          · norm_num
          · exact hpow (by norm_num)

/-- **A relative one-form is positive** far from the curve, if it grows fast. -/
theorem Guide.exists_isPositiveForm_far {M : ℝ} (hM : 1 ≤ M) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (E : Guide) {η s t e k k' : ℝ} {h p q : ℝ → ℝ} {z : ℂ} {V : ℂ × ℝ},
      ContDiffAt ℝ 2 E.curve (s, t) → DifferentiableAt ℝ E.vector (s, t) →
      DifferentiableAt ℝ p t → DifferentiableAt ℝ q t →
      DifferentiableAt ℝ (neckFactor η h) (s, z, t) →
      (∀ v : ℝ × ℂ × ℝ, fderiv ℝ (neckFactor η h) (s, z, t) v = k * v.2.1.im + k' * v.2.2) →
      let ν := E.turn (z, t)
      let A := E.relativeForm (fun t => η * h t / 2) p q
      let G := deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2
      let N := stripNorm (h t) (V - (0, 1))
      E.sign ^ 2 = 1 → 0 < h t → h t ≤ M → (|ν.re| ≤ M ∧ ν.im ≤ M * h t ∧ h t ≤ M * ν.im) →
      |z.im| ≤ h t → |(E.curve (s, t)).im| ≤ e * h t → |1 - (E.vector (s, t)).2| ≤ e → N ≤ e →
      (∀ a ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), |(fderiv ℝ E.curve (s, t) a).re| ≤ M ∧
        |(fderiv ℝ E.curve (s, t) a).im| ≤ M * h t ∧ |(fderiv ℝ E.vector (s, t) a).2| ≤ M) →
      |2 * π / E.period| ≤ M → |q t| ≤ M * h t → |deriv q t| ≤ M * h t → |k| ≤ M / h t →
      |k'| * e ≤ M → 8 * ν.im * p t ^ 2 ≤ deriv p t → K * e ≤ 1 → K ^ 2 * (h t + e ^ 2) ≤ G →
      K * ((1 + |k'|) * h t) ≤ G → (K * N) ^ 2 * G ≤ 1 →
        IsPositiveForm E.sign (49 / 64 * G / 16) ν V A (s, z, t) := by
  refine ⟨2 ^ 17 * M ^ 10, ?_, ?_⟩
  · have := one_le_pow₀ hM (n := 10)
    linarith
  intro E η s t e k k' h p q z V hξ hv hp hq hχ hχ' ν A G N hσ hg hgM hν hy hY hle hNe hd hw hq0 hq'
    hk hk' hp' hKe hKG hKG' hKN
  set K : ℝ := 2 ^ 17 * M ^ 10
  have hL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F) (r : ℝ) :
      L (0, r) = r • L (0, 1) := by
    rw [← map_smul]
    simp
  have hS := (hξ.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  obtain ⟨c, hc⟩ : ∃ c, c = (fderiv ℝ (fderiv ℝ E.curve) (s, t) (1, 0) (0, 1)).re := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c, c = (fderiv ℝ (fderiv ℝ E.curve) (s, t) (0, 1) (0, 1)).re := ⟨_, rfl⟩
  have hf (v : ℝ × ℂ × ℝ) := E.fderiv_relativeForm (h := h) (x := (s, z, t)) hξ hv hp hq hχ v
  simp only [hχ'] at hf
  obtain ⟨ha, ha', hls⟩ := hd (1, 0) (by simp)
  obtain ⟨hb, hb', hlt⟩ := hd (0, 1) (by simp)
  set χ := neckFactor η h (s, z, t) with hχ0
  set ξ := E.curve (s, t) with hξ0
  set a := fderiv ℝ E.curve (s, t) (1, 0) with ha0
  set b := fderiv ℝ E.curve (s, t) (0, 1) with hb0
  set l := (E.vector (s, t)).2 with hl0
  set ls := (fderiv ℝ E.vector (s, t) (1, 0)).2 with hls0
  set lt := (fderiv ℝ E.vector (s, t) (0, 1)).2 with hlt0
  set φ := 2 * π * (z - ξ).re / E.period with hφ
  set y := z.im - (A (s, z, t)).1.1 with hy0
  have h1 : (fderiv ℝ A (s, z, t) (1, 0)).1 = (-(χ * (ls * (z.im - ξ.im) - l * a.im)),
      χ * (ls * (z.im - ξ.im) - l * a.im) * b.re + χ * (l * (z.im - ξ.im)) * c) := by
    rw [show fderiv ℝ A (s, z, t) (1, 0) = _ from hf (1, 0), hc]
    simp [hls0, hl0, hξ0, hχ0, ha0, hb0, sub_eq_add_neg]
  have h2 (v : ℂ × ℝ) : fderiv ℝ A (s, z, t) (0, v) =
      let m := (k * v.1.im + k' * v.2) * (l * (z.im - ξ.im)) + χ * (lt * v.2 * (z.im - ξ.im) +
        l * (v.1.im - v.2 * b.im))
      (((k * v.1.im + k' * v.2) * z.im + χ * v.1.im - m, m * b.re +
        χ * (l * (z.im - ξ.im)) * (v.2 * c')), m * a.re + χ * (l * (z.im - ξ.im)) * (v.2 * c) +
          E.sign * (deriv p t * v.2 * y ^ 2 +
            2 * p t * y * (v.1.im - ((k * v.1.im + k' * v.2) * z.im + χ * v.1.im - m)) -
              (deriv q t * v.2 * χ + q t * (k * v.1.im + k' * v.2)) * (1 - Real.cos φ) -
                q t * χ * (2 * π / E.period * Real.sin φ * (v.1.re - v.2 * b.re)))) := by
    rw [show fderiv ℝ A (s, z, t) (0, v) = _ from hf (0, v), hc, hc', hS]
    have hA : (A (s, z, t)).1.1 = χ * (z.im - l * (z - ξ).im) := by
      simp only [A, Guide.relativeForm, hχ0, neckFactor, hl0, hξ0]
      ring
    simp only [hL _ v.2, hy0, hA]
    simp only [hlt0, hl0, hξ0, hχ0, ha0, hb0, hφ, Prod.smul_snd, smul_eq_mul, _root_.smul_apply,
      smul_re, smul_im, sub_im]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    · simp only
      ring
  have h3 (v : ℂ × ℝ) : timeForm A (s, z, t) (0, v) = (χ * (z.im - l * (z.im - ξ.im)) - z.im) *
      v.1.re + χ * (l * (z.im - ξ.im)) * b.re * v.2 := by
    simp only [timeForm, A, Guide.relativeForm, hχ0, neckFactor, hl0, hξ0, hb0, sub_im]
    ring
  have hχ1 : |χ| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  have hN0 : 0 ≤ N := by
    simp only [N, stripNorm]
    positivity
  have he : 0 ≤ e := hN0.trans hNe
  have hM10 := one_le_pow₀ hM (n := 10)
  have he1 : e ≤ 1 := (le_mul_of_one_le_left he (by linarith)).trans hKe
  have hYg : |ξ.im| ≤ h t := hY.trans (mul_le_of_le_one_left hg.le he1)
  have hl2 : |l| ≤ 2 := by
    have h4 := abs_le.1 (hle.trans he1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hsg : 0 < √(h t) := Real.sqrt_pos.2 hg
  obtain ⟨m1, m2, m3⟩ := magnetic_bound hM hg hχ1 hl2 hle hlt hy he1 hY hk hk' hb hb'
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := constants_bounds hM hg hgM hN0 hNe (abs_nonneg k') hk' hKe hKG
    hKG' hKN
  have hM5 : M ≤ M ^ 5 ∧ M ^ 2 ≤ M ^ 5 ∧ M ^ 3 ≤ M ^ 5 ∧ 1 ≤ M ^ 5 :=
    ⟨le_self_pow₀ hM (by norm_num), pow_le_pow_right₀ hM (by norm_num),
      pow_le_pow_right₀ hM (by norm_num), one_le_pow₀ hM⟩
  have hQ : 1 ≤ 4 * M ^ 2 := by linarith [one_le_pow₀ hM (n := 2)]
  have hy' : (fderiv ℝ A (s, z, t) (0, I, 0)).1.1 =
      k * (z.im - l * (z.im - ξ.im)) + χ * (1 - l) := by
    rw [h2]
    simp
    ring
  have hsM (r : ℝ) (hr : 0 ≤ r) : M * r ≤ M ^ 5 * r ∧ M ^ 2 * r ≤ M ^ 5 * r ∧ r ≤ M ^ 5 * r :=
    ⟨mul_le_mul_of_nonneg_right hM5.1 hr, mul_le_mul_of_nonneg_right hM5.2.1 hr,
      le_mul_of_one_le_left hr hM5.2.2.2⟩
  refine isPositiveForm_of_slow (f := A) (x := (s, z, t)) (T' := 15 * M ^ 3 * ((1 + |k'|) * h t)) hσ
    hg hν0 hQ (sqrt_turnSq_bounds hg hM hν) ?_ hp' (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ c1 c2
      (fun v => ?_) c3 c4 c5 c6
  · calc h t ≤ M * ν.im := hν.2.2
      _ ≤ 16 * M ^ 4 * ν.im := by
          gcongr
          linarith [le_self_pow₀ hM four_ne_zero]
      _ = _ := by ring
  · rw [h2]
    simp
  · have h4 : (fderiv ℝ A (s, z, t) (0, I, 0)).1.2 = (k * (l * (z.im - ξ.im)) + χ * l) * b.re := by
      rw [h2]
      simp
    rw [h4]
    refine (mul_le_mul_of_nonneg_left m1 hsg.le).trans ?_
    have h5 := hsM _ hsg.le
    have h6 := hsM _ he
    linarith
  · have h4 : (fderiv ℝ A (s, z, t) (0, 0, 1)).1.1 =
        k' * (z.im - l * (z.im - ξ.im)) - χ * (lt * (z.im - ξ.im) - l * b.im) := by
      rw [h2]
      simp
      ring
    rw [h4]
    refine m2.trans ?_
    have h5 := (hsM _ hg.le).1
    have h6 : 0 ≤ M ^ 5 * e * √(h t) := by positivity
    have h7 : M ^ 5 * √(h t) * √(h t) = M ^ 5 * h t := by rw [mul_assoc, Real.mul_self_sqrt hg.le]
    linarith
  · rw [hy']
    refine m3.trans ?_
    have h5 := hsM _ hsg.le
    have h6 := hsM _ he
    linarith
  · rw [hy']
    refine m3.trans ?_
    have h4 : M * e ≤ M ^ 10 * e :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by norm_num)) he
    have h5 : 2 ^ 17 * (M ^ 10 * e) ≤ 1 := by
      rwa [← mul_assoc]
    linarith
  · have h5 := hsM _ hsg.le
    have h6 := hsM _ he
    linarith
  · have h4 : (fderiv ℝ A (s, z, t) (1, 0)).1.1 * v.1.re + (fderiv ℝ A (s, z, t) (1, 0)).1.2 * v.2 -
        (fderiv ℝ A (s, z, t) (0, v)).2 + E.sign * (deriv p t * v.2 * y ^ 2 + 2 * p t * y *
          (v.1.im - (fderiv ℝ A (s, z, t) (0, v)).1.1)) =
        χ * (ls * (z.im - ξ.im) - l * a.im) * (b.re * v.2 - v.1.re) - ((k * v.1.im + k' * v.2) *
          (l * (z.im - ξ.im)) + χ * (lt * v.2 * (z.im - ξ.im) + l * (v.1.im - v.2 * b.im))) * a.re +
            E.sign * ((deriv q t * v.2 * χ + q t * (k * v.1.im + k' * v.2)) * (1 - Real.cos φ) +
              q t * χ * (2 * π / E.period * Real.sin φ * (v.1.re - v.2 * b.re))) := by
      rw [h1, h2]
      ring
    have hσ1 : |E.sign| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, hσ]
    rw [show (fderiv ℝ A (s, z, t) (1, 0)).1.1 * v.1.re + _ - _ + _ = _ from h4, h3]
    refine (electric_bound hσ1 hM hg hχ1 hl2 hls hlt hy hYg hk ha ha' hb hb' hw
      (Real.abs_sin_le_one φ) (Real.abs_cos_le_one φ) hq0 hq').trans ?_
    have h5 : h t * |v.1.re| + |v.1.im| = √(h t) * stripNorm (h t) (v.1, 0) := by
      simp only [stripNorm, abs_zero, add_zero]
      rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hg.le, mul_div_cancel₀ _ hsg.ne']
    have h6 : 0 ≤ stripNorm (h t) (v.1, 0) := by
      unfold stripNorm
      positivity
    calc _ = 15 * M ^ 3 * (√(h t) * stripNorm (h t) (v.1, 0)) +
          15 * M ^ 3 * ((1 + |k'|) * h t) * |v.2| := by
          rw [← h5]
          ring
      _ ≤ 30 * M ^ 5 * ((√(h t) + e) * stripNorm (h t) (v.1, 0)) +
          15 * M ^ 3 * ((1 + |k'|) * h t) * |v.2| := by
          gcongr ?_ * ?_ * (?_ * _) + _
          · norm_num
          · exact hM5.2.2.1
          · linarith
      _ = _ := by ring

end SeibergWitten.HeegaardPlug
