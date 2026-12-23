/-
One-forms relative to a moving curve, in strips of constant height.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeFar

/-!
# One-forms in flat strips, far from the curve

Near the neck of a handle the strips behind the pages have a constant height. We show that a
one-form that vanishes on the surface of a moving curve is positive there, far from the curve, if
the curve, the lines and the one-form change slowly enough.

## Main result

* `SeibergWitten.HeegaardPlug.isPositiveForm_relativeForm`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A bound for the absolute value of a product. -/
theorem mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B :=
  (abs_mul a b).trans_le (mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha))

/-- A bound for the absolute value of a sum. -/
theorem add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

/-- A bound for the absolute value of a difference. -/
theorem sub_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

/-- The parts of a vector are bounded by its length. -/
theorem le_sqrt_turnSq {μ : ℝ} (hμ : 0 < μ) (v : ℂ × ℝ) :
    let n := √(turnSq ((μ ^ 2 : ℝ) * I) v)
    μ * |v.1.re| ≤ n ∧ |v.1.im| ≤ μ * n ∧ |v.2| ≤ n := by
  intro n
  have h1 : turnSq ((μ ^ 2 : ℝ) * I) v = (μ * |v.1.re|) ^ 2 + (|v.1.im| / μ) ^ 2 + |v.2| ^ 2 := by
    rw [turnSq_mul_I (pow_ne_zero 2 hμ.ne'), mul_pow, div_pow, sq_abs, sq_abs, sq_abs]
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_, Real.le_sqrt_of_sq_le ?_⟩
  · rw [h1]
    linarith [sq_nonneg (|v.1.im| / μ), sq_nonneg |v.2|]
  · rw [mul_comm, ← div_le_iff₀ hμ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [h1]
    linarith [sq_nonneg (μ * |v.1.re|), sq_nonneg |v.2|]
  · rw [h1]
    linarith [sq_nonneg (μ * |v.1.re|), sq_nonneg (|v.1.im| / μ)]

/-- The scalar product, if the quarter turn takes `1` to `r * I`. -/
private theorem im_conj_mul_quarterTurn {r : ℝ} (hr : r ≠ 0) (a b : ℂ) :
    (conj a * quarterTurn (r * I) b).im = r * a.re * b.re + a.im * b.im / r := by
  simp [quarterTurn]
  field_simp

/-- A one-form is positive in the neck if its derivative is near the field. -/
private theorem isPositiveForm_of_neck {σ μ K P p : ℝ} {V : ℂ × ℝ}
    {f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ} {x : ℝ × ℂ × ℝ} (hσ : σ ^ 2 = 1) (hμ : 0 < μ)
    (hV1 : μ * |V.1.re| ≤ 1 / 64) (hV2 : |V.1.im| ≤ μ / 64) (hV3 : |V.2 - 1| ≤ 1 / 64)
    (hK : 256 * (K * μ) ≤ 1) (hp : 8 * μ ^ 2 * p ^ 2 ≤ P) :
    let f' := fderiv ℝ f x
    let y := x.2.1.im - (f x).1.1
    (f' (0, 1, 0)).1 = 0 → |(f' (0, I, 0)).1.2 - V.1.re| ≤ K →
      |(f' (0, 0, 1)).1.1 - V.1.im| ≤ K * μ ^ 2 → |1 - (f' (0, I, 0)).1.1 - V.2| ≤ K * μ →
      (∀ v : ℂ × ℝ, |(f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2 + σ *
        (P * v.2 * y ^ 2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1))| + |timeForm f x (0, v)| ≤
          K * μ * √(turnSq ((μ ^ 2 : ℝ) * I) v)) →
      16 * (K * μ) ≤ P * y ^ 2 → P * y ^ 2 ≤ 1 →
      IsPositiveForm σ (49 / 64 * (P * y ^ 2) / 16) ((μ ^ 2 : ℝ) * I) V f x := by
  intro f' y hx hW1 hW2 hW3 hR hg hg1
  set ν : ℂ := (μ ^ 2 : ℝ) * I with hν
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'
  have hν0 : 0 < ν.im := by
    rw [hν, im_ofReal_mul, I_im, mul_one]
    positivity
  have hpair (a b : ℂ × ℝ) : (conj a.1 * quarterTurn ν b.1).im + a.2 * b.2 =
      (μ * a.1.re) * (μ * b.1.re) + a.1.im / μ * (b.1.im / μ) + a.2 * b.2 := by
    rw [hν, im_conj_mul_quarterTurn hμ2]
    field_simp
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hW1
  have hKμ : 0 ≤ K * μ := mul_nonneg hK0 hμ.le
  -- the length of the field
  have hn (v : ℂ × ℝ) := le_sqrt_turnSq hμ v
  rw [← hν] at hn
  have hV1' : |μ * V.1.re| ≤ 1 / 64 := by rwa [abs_mul, abs_of_pos hμ]
  have hV2' : |V.1.im / μ| ≤ 1 / 64 := by
    rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
    linarith
  have hV3' : |V.2| ≤ 65 / 64 := by
    rw [abs_le] at hV3 ⊢
    constructor <;> linarith
  have hV4 (v : ℂ × ℝ) : turnSq ν v = (μ * v.1.re) ^ 2 + (v.1.im / μ) ^ 2 + v.2 ^ 2 := by
    rw [hν, turnSq_mul_I hμ2, mul_pow, div_pow]
  have hV5 : |turnSq ν V - 1| ≤ 1 / 16 := by
    rw [hV4]
    rw [abs_le] at hV1' hV2' hV3 ⊢
    constructor <;> nlinarith
  -- the magnetic part
  let W : ℂ × ℝ := (⟨(f' (0, I, 0)).1.2, (f' (0, 0, 1)).1.1 - (f' (0, 1, 0)).1.2⟩,
    1 - (f' (0, I, 0)).1.1)
  have hW4 : |μ * (W - V).1.re| ≤ K * μ := by
    rw [abs_mul, abs_of_pos hμ, mul_comm K]
    exact mul_le_mul_of_nonneg_left hW1 hμ.le
  have hW5 : |(W - V).1.im| ≤ K * μ ^ 2 := by
    have h1 : (W - V).1.im = (f' (0, 0, 1)).1.1 - V.1.im := by simp [W, hx]
    rwa [h1]
  have hW6 : |(W - V).1.im / μ| ≤ K * μ := by
    rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
    linarith
  have hW7 : |(W - V).2| ≤ K * μ := hW3
  -- the growth
  have hP : 0 ≤ P := le_trans (by positivity) hp
  obtain ⟨g, hg0, hg2⟩ : ∃ g : ℝ, 0 ≤ g ∧ g ^ 2 = P * y ^ 2 :=
    ⟨√(P * y ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  rw [← hg2] at hg hg1 ⊢
  have hg3 : g ≤ 1 := by nlinarith
  have hg4 : K * μ ≤ g / 64 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have hpy : |2 * p * y * μ| ≤ 5 / 7 * g := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hp (sq_nonneg y)
    rw [← hg2] at h1
    linarith [sq_nonneg g]
  have hpy' {a b : ℝ} (h : |a| ≤ μ * b) : |2 * p * y * a| ≤ 5 / 7 * g * b := by
    have h1 : |a / μ| ≤ b := by
      rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
      linarith
    refine (le_of_eq (congrArg _ ?_)).trans (mul_bound hpy h1)
    field_simp
  have hf (v : ℂ × ℝ) : v.1.im - (f' (0, v)).1.1 = v.1.im * W.2 - v.2 * W.1.im := by
    have h1 : ((0 : ℝ), v) = v.1.re • (0, (1 : ℂ), (0 : ℝ)) + (v.1.im • (0, I, (0 : ℝ)) +
        v.2 • (0, (0 : ℂ), (1 : ℝ))) := by
      refine Prod.ext (by simp) (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp
    rw [h1, map_add, map_add, map_smul, map_smul, map_smul]
    simp [W, hx]
    ring
  have hσ' : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
  have hR' (c : ℝ) (hc : c ∈ Icc (-1) 1) (v : ℂ × ℝ) :
      |σ * ((f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2 -
        c * timeForm f x (0, v)) + (g ^ 2 * v.2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1))| ≤
          K * μ * √(turnSq ν v) := by
    refine le_trans ?_ (hR v)
    have h1 := sub_bound (le_refl |(f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 -
      (f' (0, v)).2 + σ * (P * v.2 * y ^ 2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1))|)
      (mul_bound (abs_le.2 hc) (le_refl |timeForm f x (0, v)|))
    have h2 := mul_bound hσ'.le h1
    rw [one_mul, one_mul] at h2
    refine le_trans (le_of_eq (congrArg _ ?_)) h2
    rw [hg2]
    linear_combination -(P * v.2 * y ^ 2 + 2 * p * y * (v.1.im - (f' (0, v)).1.1)) * hσ
  refine isPositiveForm_of_far (δ := 2 * (K * μ)) (L := 13 / 16 * g) hσ hν0 hV5 (by positivity)
    ?_ ?_ (fun c hc => ⟨?_, fun v hv => ?_⟩) ?_
  · rw [hV4]
    have h1 := sq_le_sq' (abs_le.1 hW4).1 (abs_le.1 hW4).2
    have h2 := sq_le_sq' (abs_le.1 hW6).1 (abs_le.1 hW6).2
    have h3 := sq_le_sq' (abs_le.1 hW7).1 (abs_le.1 hW7).2
    linarith [sq_nonneg (K * μ)]
  · rw [hpair]
    exact (add_bound (add_bound (mul_bound hV1' hW4) (mul_bound hV2' hW6))
      (mul_bound hV3' hW7)).trans (by linarith)
  · have h1 : V.1.im - (f' (0, V)).1.1 = V.1.im * (W - V).2 - V.2 * (W - V).1.im := by
      rw [hf]
      simp
      ring
    have h3 : √(turnSq ν V) ≤ 33 / 32 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      linarith [(abs_le.1 hV5).2]
    have h4 := (abs_le.1 ((hR' c hc V).trans (mul_le_mul_of_nonneg_left h3 hKμ))).2
    have h5 : |2 * p * y * (V.1.im - (f' (0, V)).1.1)| ≤ 5 / 7 * g * (2 * (K * μ)) := by
      rw [h1]
      refine hpy' ((sub_bound (mul_bound hV2 hW7) (mul_bound hV3' hW5)).trans ?_)
      linarith [mul_nonneg hμ.le hKμ]
    have h6 := (abs_le.1 h5).1
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 hV3).1 (sq_nonneg g)
    have h8 := mul_le_mul_of_nonneg_left hg4 hg0
    change 49 / 64 * g ^ 2 ≤ -σ * ((f' (1, 0)).1.1 * V.1.re + (f' (1, 0)).1.2 * V.2 -
      (f' (0, V)).2 - c * timeForm f x (0, V))
    linarith [sq_nonneg g]
  · set n := √(turnSq ν v)
    obtain ⟨h1, h2, h3⟩ := hn v
    have hn0 : 0 ≤ n := Real.sqrt_nonneg _
    have h4 : |v.2| ≤ n / 30 := by
      rw [hpair] at hv
      have h5 : |v.1.im / μ| ≤ n := by
        rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
        linarith
      have h6 : |μ * v.1.re| ≤ n := by rwa [abs_mul, abs_of_pos hμ]
      have h7 := add_bound (mul_bound hV1' h6) (mul_bound hV2' h5)
      rw [show μ * V.1.re * (μ * v.1.re) + V.1.im / μ * (v.1.im / μ) = -(V.2 * v.2) by linarith,
        abs_neg, abs_mul] at h7
      have h8 : 63 / 64 ≤ |V.2| := le_trans (by linarith [(abs_le.1 hV3).1]) (le_abs_self _)
      linarith [mul_le_mul_of_nonneg_right h8 (abs_nonneg v.2)]
    have h5 : |2 * p * y * (v.1.im - (f' (0, v)).1.1)| ≤ 5 / 7 * g * (17 / 16 * n) := by
      have h6 : |W.2| ≤ 65 / 64 + K * μ := by
        simpa using add_bound hV3' hW7
      have h7 : |W.1.im| ≤ μ / 64 + K * μ ^ 2 := by
        simpa using add_bound hV2 hW5
      rw [hf]
      refine hpy' ((sub_bound (mul_bound h2 h6) (mul_bound h3 h7)).trans ?_)
      have h8 := mul_le_mul_of_nonneg_left hK (mul_nonneg hμ.le hn0)
      linarith [mul_nonneg hμ.le hn0]
    have h6 := sub_bound (hR' c hc v) (add_bound (mul_bound (abs_sq g).le h4) h5)
    rw [add_sub_cancel_right, abs_mul, hσ', one_mul] at h6
    refine h6.trans ?_
    have h7 := mul_le_mul_of_nonneg_right hg4 hn0
    have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg3 hg0) hn0
    linarith [mul_nonneg hg0 hn0]
  · have h1 : 13 / 16 * g + 2 * (K * μ) ≤ 7 / 8 * g := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith

/-- The magnetic part of the derivative is near the field. -/
private theorem magnetic_le {μ M χ k l y Y g T b b' e S C : ℝ} (hμ : μ ∈ Ioc 0 1) (hM : 1 ≤ M)
    (hχ : |χ| ≤ 1) (hl : |l| ≤ 1) (hy : |y| ≤ μ ^ 2) (hY : |Y| ≤ M * μ ^ 3) (hk : |k| ≤ M / μ ^ 2)
    (hg : |g| ≤ M * μ) (hT : |T| ≤ M / μ) (hb : |b| ≤ M / μ) (hb' : |b'| ≤ M * μ ^ 2)
    (he : |e| ≤ M) (hS : |S| ≤ 1) (hC : |C| ≤ 1) :
    |(χ + k * y) * g - k * l * Y * b + k * T * Y * (e * S)| ≤ 24 * M ^ 4 ∧
      |χ * (T * Y * (1 - C) + l * b')| ≤ 24 * M ^ 4 * μ ^ 2 ∧ |k * l * Y| ≤ 24 * M ^ 4 * μ := by
  have hμ0 := hμ.1
  have e1 := mul_bound (add_bound hχ (mul_bound hk hy)) hg
  have e2 := mul_bound (mul_bound (mul_bound hk hT) hY) (mul_bound he hS)
  have h1 := add_bound (sub_bound e1 (mul_bound (mul_bound (mul_bound hk hl) hY) hb)) e2
  have h2 := mul_bound hχ (add_bound (mul_bound (mul_bound hT hY) (sub_bound abs_one.le hC))
    (mul_bound hl hb'))
  have h3 := mul_bound (mul_bound hk hl) hY
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have m1 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have m2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have m3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have m4 : 0 ≤ M ^ 4 := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · calc _ = (M + M ^ 2) * μ + M ^ 3 + M ^ 4 := by field_simp
      _ ≤ (M + M ^ 2) * 1 + M ^ 3 + M ^ 4 := by
          gcongr
          exact hμ.2
      _ ≤ _ := by linarith
  · calc _ = (2 * M ^ 2 + M) * μ ^ 2 := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          linarith
  · calc _ = M ^ 2 * μ := by field_simp
      _ ≤ _ := by
          gcongr
          linarith

/-- The electric part of the derivative is small, up to the growth of the one-form. -/
private theorem electric_le {σ μ M χ k l l' y Y T a a' b b' e S C q q' n v₁ v₂ v₃ : ℝ}
    (hσ : |σ| ≤ 1) (hμ : μ ∈ Ioc 0 1) (hM : 1 ≤ M) (hχ : |χ| ≤ 1) (hl : |l| ≤ 1) (hl' : |l'| ≤ M)
    (hy : |y| ≤ μ ^ 2) (hY : |Y| ≤ M * μ ^ 3) (hk : |k| ≤ M / μ ^ 2) (hT : |T| ≤ M / μ)
    (ha : |a| ≤ M) (ha' : |a'| ≤ M * μ ^ 3) (hb : |b| ≤ M / μ) (hb' : |b'| ≤ M * μ ^ 2)
    (he : |e| ≤ M) (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hq : |q| ≤ M * μ ^ 3) (hq' : |q'| ≤ M * μ ^ 2)
    (hn : 0 ≤ n) (h₁ : |v₁| ≤ n / μ) (h₂ : |v₂| ≤ μ * n) (h₃ : |v₃| ≤ n) :
    |χ * (l' * (y - Y) - l * a') * (b * v₃ - v₁) -
      (k * v₂ * (l * (y - Y)) + χ * (T * v₃ * (y - Y) + l * (v₂ - v₃ * b'))) * a +
        σ * ((q' * v₃ * χ + q * (k * v₂)) * (1 - C) + q * χ * (e * S * (v₁ - v₃ * b)))| +
      |(χ * (y - l * (y - Y)) - y) * v₁ + χ * (l * (y - Y)) * b * v₃| ≤ 24 * M ^ 4 * μ * n := by
  have hμ0 := hμ.1
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hu : |y - Y| ≤ 2 * M * μ ^ 2 := by
    refine (sub_bound hy hY).trans ?_
    have h1 : M * μ ^ 3 ≤ M * μ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ0.le hμ.2 (by norm_num)) hM0
    nlinarith [sq_nonneg μ]
  have e1 := mul_bound (mul_bound hχ (sub_bound (mul_bound hl' hu) (mul_bound hl ha')))
    (sub_bound (mul_bound hb h₃) h₁)
  have e2 := add_bound (mul_bound (mul_bound hT h₃) hu) (mul_bound hl (sub_bound h₂
    (mul_bound h₃ hb')))
  have e3 := mul_bound (add_bound (mul_bound (mul_bound hk h₂) (mul_bound hl hu))
    (mul_bound hχ e2)) ha
  have e4 := mul_bound (add_bound (mul_bound (mul_bound hq' h₃) hχ)
    (mul_bound hq (mul_bound hk h₂))) (sub_bound abs_one.le hC)
  have e5 := mul_bound (mul_bound hq hχ) (mul_bound (mul_bound he hS)
    (sub_bound h₁ (mul_bound h₃ hb)))
  have h1 := add_bound (sub_bound e1 e3) (mul_bound hσ (add_bound e4 e5))
  have h2 := add_bound (mul_bound (sub_bound (mul_bound hχ (sub_bound hy (mul_bound hl hu))) hy) h₁)
    (mul_bound (mul_bound (mul_bound hχ (mul_bound hl hu)) hb) h₃)
  refine (add_le_add h1 h2).trans ?_
  have m1 : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)
  have m2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have m3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have m4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  field_simp
  calc _ ≤ n * (M * ((M * 2 + 1) * (M + 1) + (M ^ 2 * 2 + (M ^ 2 * 2 + (1 + M * 1))) +
        1 * (1 + M) * (1 + 1 + M)) + (1 + M * 2 + 1 + M ^ 2 * 2)) := by
        gcongr <;> exact hμ.2
    _ = (7 * M ^ 3 + 9 * M ^ 2 + 6 * M + 2) * n := by ring
    _ ≤ M ^ 4 * 24 * n := by
        gcongr
        linarith
    _ = _ := by ring

variable {μ η s t : ℝ} {h : ℝ → ℝ} {z : ℂ}

/-- A relative one-form is positive in the neck, far from the curve. -/
theorem isPositiveForm_relativeForm {E : Guide} {M k : ℝ} {p q : ℝ → ℝ} {V : ℂ × ℝ}
    (hσ : E.sign ^ 2 = 1) (hμ : μ ∈ Ioc 0 1) (hM : 1 ≤ M) (hK : 256 * (24 * M ^ 4 * μ) ≤ 1)
    (hξ : ContDiffAt ℝ 2 E.curve (s, t)) (hv : DifferentiableAt ℝ E.vector (s, t))
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hχ : DifferentiableAt ℝ (neckFactor η h) (s, z, t))
    (hχ' : ∀ v : ℝ × ℂ × ℝ, fderiv ℝ (neckFactor η h) (s, z, t) v = k * v.2.1.im)
    (hk : |k| ≤ M / μ ^ 2) (hz : |z.im| ≤ μ ^ 2) :
    let ξ := E.curve (s, t)
    let a := fderiv ℝ E.curve (s, t) (1, 0)
    let b := fderiv ℝ E.curve (s, t) (0, 1)
    let l := E.vector (s, t)
    let l' := fderiv ℝ E.vector (s, t)
    let A := E.relativeForm (fun t => η * h t / 2) p q
    let χ := neckFactor η h (s, z, t)
    let φ := 2 * π * (z - ξ).re / E.period
    let y := z.im - (A (s, z, t)).1.1
    |ξ.im| ≤ M * μ ^ 3 → |a.re| ≤ M → |a.im| ≤ M * μ ^ 3 → |b.re| ≤ M / μ → |b.im| ≤ M * μ ^ 2 →
      |l.2| ≤ 1 → |l.2 * b.re - l.1.re| ≤ M * μ → |(l' (1, 0)).2| ≤ M → |(l' (0, 1)).2| ≤ M / μ →
      |E.period / (2 * π)| ≤ M → |2 * π / E.period| ≤ M → |q t| ≤ M * μ ^ 3 →
      |deriv q t| ≤ M * μ ^ 2 →
      V = (⟨χ * l.1.re + k * (l.1.re * z.im - (l' (0, 1)).2 * ξ.im *
        (E.period / (2 * π) * Real.sin φ)), χ * ((l' (0, 1)).2 * (ξ.im * Real.cos φ - z.im))⟩,
          1 + χ * (l.2 - 1) - k * ((1 - l.2) * z.im)) →
      μ * |V.1.re| ≤ 1 / 64 → |V.1.im| ≤ μ / 64 → |V.2 - 1| ≤ 1 / 64 →
      8 * μ ^ 2 * p t ^ 2 ≤ deriv p t → 16 * (24 * M ^ 4 * μ) ≤ deriv p t * y ^ 2 →
      deriv p t * y ^ 2 ≤ 1 →
      IsPositiveForm E.sign (49 / 64 * (deriv p t * y ^ 2) / 16) ((μ ^ 2 : ℝ) * I) V A
        (s, z, t) := by
  intro ξ a b l l' A χ φ y hY ha ha' hb hb' hl hg hl' hT he he' hq0 hq' hV hV1 hV2 hV3 hp' hy1 hy2
  have hL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F) (r : ℝ) :
      L (0, r) = r • L (0, 1) := by
    rw [← map_smul]
    simp
  have hS := (hξ.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  obtain ⟨c, hc⟩ : ∃ c, c = (fderiv ℝ (fderiv ℝ E.curve) (s, t) (1, 0) (0, 1)).re := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c, c = (fderiv ℝ (fderiv ℝ E.curve) (s, t) (0, 1) (0, 1)).re := ⟨_, rfl⟩
  have hf (v : ℝ × ℂ × ℝ) := E.fderiv_relativeForm (h := h) (x := (s, z, t)) hξ hv hp hq hχ v
  simp only [hχ'] at hf
  have h1 : (fderiv ℝ A (s, z, t) (1, 0)).1 = (-(χ * ((l' (1, 0)).2 * (z.im - ξ.im) -
      l.2 * a.im)), χ * ((l' (1, 0)).2 * (z.im - ξ.im) - l.2 * a.im) * b.re +
        χ * (l.2 * (z.im - ξ.im)) * c) := by
    rw [show fderiv ℝ A (s, z, t) (1, 0) = _ from hf (1, 0), hc]
    simp [l', l, ξ, χ, a, b, sub_eq_add_neg]
  have h2 (v : ℂ × ℝ) : fderiv ℝ A (s, z, t) (0, v) =
      let m := k * v.1.im * (l.2 * (z.im - ξ.im)) + χ * ((l' (0, 1)).2 * v.2 * (z.im - ξ.im) +
        l.2 * (v.1.im - v.2 * b.im))
      ((k * v.1.im * z.im + χ * v.1.im - m, m * b.re + χ * (l.2 * (z.im - ξ.im)) * (v.2 * c')),
        m * a.re + χ * (l.2 * (z.im - ξ.im)) * (v.2 * c) + E.sign * (deriv p t * v.2 * y ^ 2 +
          2 * p t * y * (v.1.im - (k * v.1.im * z.im + χ * v.1.im - m)) -
            (deriv q t * v.2 * χ + q t * (k * v.1.im)) * (1 - Real.cos φ) -
              q t * χ * (2 * π / E.period * Real.sin φ * (v.1.re - v.2 * b.re)))) := by
    rw [show fderiv ℝ A (s, z, t) (0, v) = _ from hf (0, v), hc, hc', hS]
    have hA : (A (s, z, t)).1.1 = χ * (z.im - l.2 * (z - ξ).im) := by
      simp only [A, Guide.relativeForm, χ, neckFactor, l, ξ]
      ring
    simp only [hL _ v.2, y, hA]
    simp only [l', l, ξ, χ, a, b, φ, Prod.smul_snd, smul_eq_mul, _root_.smul_apply,
      smul_re, smul_im, sub_im]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    · simp only
      ring
  have h3 (v : ℂ × ℝ) : timeForm A (s, z, t) (0, v) = (χ * (z.im - l.2 * (z.im - ξ.im)) - z.im) *
      v.1.re + χ * (l.2 * (z.im - ξ.im)) * b.re * v.2 := by
    simp only [timeForm, A, Guide.relativeForm, χ, neckFactor, l, ξ, b, sub_im]
    ring
  have hχ1 : |χ| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  clear_value A χ l' b a
  obtain ⟨m1, m2, m3⟩ := magnetic_le hμ hM hχ1 hl hz hY hk hg hT hb hb' he
    (Real.abs_sin_le_one φ) (Real.abs_cos_le_one φ)
  refine isPositiveForm_of_neck (f := A) (x := (s, z, t)) (K := 24 * M ^ 4) hσ hμ.1 hV1 hV2 hV3 hK
    hp' ?_ ?_ ?_ ?_ (fun v => ?_) hy1 hy2
  · rw [h2]
    simp
  · rw [h2, hV]
    refine (le_of_eq (congrArg _ ?_)).trans m1
    simp
    ring
  · rw [h2, hV]
    refine (le_of_eq (congrArg _ ?_)).trans m2
    simp
    ring
  · rw [h2, hV, ← abs_neg]
    refine (le_of_eq (congrArg _ ?_)).trans m3
    simp
    ring
  · obtain ⟨n1, n2, n3⟩ := le_sqrt_turnSq hμ.1 v
    have h4 := electric_le ((sq_le_one_iff_abs_le_one _).1 hσ.le) hμ hM hχ1 hl hl' hz hY hk hT ha
      ha' hb hb' he' (Real.abs_sin_le_one φ) (Real.abs_cos_le_one φ) hq0 hq' (Real.sqrt_nonneg _)
      ((le_div_iff₀' hμ.1).2 n1) n2 n3
    rw [h1, h2, h3]
    refine le_trans (le_of_eq (congrArg₂ _ (congrArg _ ?_) rfl)) h4
    simp only
    ring

end SeibergWitten.HeegaardPlug
