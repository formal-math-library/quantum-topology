/-
The scale at which the field along a flat ray is nearly constant.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AllScales
import Canon.Lemmas.SeibergWitten.FlatRay.AlongRay

/-!
# Windows along a flat ray

The length of the field along a flat ray is `c t ^ 3`, with a small number `c`.  At each point of
the ray we choose coordinates in which this length is a small fixed number, up to the factor two.
Then it is nearly constant near the point, and a solution that is near the ray is near it in these
coordinates, too.

## Main results

* `SeibergWitten.FlatRay.isAlongRay_zoom`: solutions along a ray at another scale.
* `SeibergWitten.FlatRay.IsRaySolution.le_norm_firstPart_sq_of_zoom`: their part along the field.
* `SeibergWitten.FlatRay.exists_window`: **the windows**.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ l : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ} {b : ℂ}

/-- The derivatives of the length of the field along a flat ray. -/
theorem abs_iteratedDeriv_cube_le {c R t : ℝ} (hc : 0 ≤ c) (hR : 1 ≤ R) (ht : |t| ≤ R) {n : ℕ}
    (hn : 1 ≤ n) (hn4 : n ≤ 4) : |iteratedDeriv n (fun t => c * t ^ 3) t| ≤ 6 * c * R ^ 2 := by
  have h1 : (Nat.descFactorial 3 n : ℝ) ≤ 6 := by
    interval_cases n <;> norm_num [Nat.descFactorial]
  have h2 : |t| ^ (3 - n) ≤ R ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg t) ht _).trans (pow_le_pow_right₀ hR (by omega))
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, abs_mul, abs_mul, abs_pow, abs_of_nonneg hc,
    Nat.abs_cast]
  calc c * (Nat.descFactorial 3 n * |t| ^ (3 - n)) ≤ c * (6 * R ^ 2) := by gcongr
    _ = 6 * c * R ^ 2 := by ring

/-- A solution near the ray at many points, at another scale. -/
theorem isAlongRay_zoom {B : Set ℂ} (h : ∀ d ∈ B, IsRaySolution D L κ
      (zoomProfile (b + l * d).im l k) (zoomForm (b + l * d) l A) (zoomSection (b + l * d) l α)
        (zoomSection (b + l * d) l β)) :
    IsAlongRay D L κ B (zoomProfile b.im l k) (zoomForm b l A) (zoomSection b l α)
      (zoomSection b l β) := by
  intro d hd
  have h1 (p : ℂ × ℂ) : (b, 0) + l • ((d, 0) + p) = (b + l * d, (0 : ℂ)) + l • p := by
    ext <;> simp [add_assoc]
  have h2 (η : ℂ × ℂ → ℂ) : zoomSection d 1 (zoomSection b l η) = zoomSection (b + l * d) l η := by
    funext p
    simp only [zoomSection, Real.sqrt_one, inv_one, ofReal_one, one_mul, one_smul, h1]
  have h3 : zoomForm d 1 (zoomForm b l A) = zoomForm (b + l * d) l A := by
    funext p
    simp only [zoomForm, one_smul, h1]
  have h4 : zoomProfile d.im 1 (zoomProfile b.im l k) = zoomProfile (b + l * d).im l k := by
    funext x
    simp only [zoomProfile, add_im, im_ofReal_mul, one_mul, div_one, mul_add, add_assoc]
  rw [h2, h2, h3, h4]
  exact h d hd

/-- **The part along the vacuum** of a solution that is near the ray at another scale. -/
theorem IsRaySolution.le_norm_firstPart_sq_of_zoom (hl : 0 < l)
    (hk : IsFlatProfile (1 / 100) L (zoomProfile b.im l k)) (hL : 0 < L)
    (h : IsRaySolution D L κ (zoomProfile b.im l k) (zoomForm b l A) (zoomSection b l α)
      (zoomSection b l β)) {s t z : ℂ} (hz : l ≤ ‖z‖) (hz' : ‖z‖ < 2 * l)
    (hc : ‖s‖ ^ 2 - ‖t‖ ^ 2 = rayFst k (b, z)) (hw : conj s * t = raySnd k (b, z)) :
    3 / 4 ≤ ‖firstPart (fun _ => s) (fun _ => t) α β (b, z)‖ ^ 2 := by
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have h1 : (b, 0) + l • ((0, (l : ℂ)⁻¹ * z) : ℂ × ℂ) = (b, z) := by
    ext <;> simp [hl']
  have h2 : ‖((l : ℂ)⁻¹ * z)‖ = ‖z‖ / l := by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hl.le, inv_mul_eq_div]
  have h3 := h.le_norm_firstPart_sq hk (p := (0, (l : ℂ)⁻¹ * z)) (s := zoomSection b l fun _ => s)
    (t := zoomSection b l fun _ => t) ⟨by simpa using hL, by
      rw [mem_ball_zero_iff, h2, div_lt_iff₀ hl]
      exact hz'⟩ (by rwa [h2, one_le_div hl])
    (by
      rw [norm_zoomSection_sq _ _ hl, norm_zoomSection_sq _ _ hl, rayFst_zoomProfile, h1, ← hc]
      ring)
    (by rw [conj_zoomSection_mul _ _ hl, raySnd_zoomProfile _ _ hl.ne', h1, ← hw])
  rwa [firstPart, conj_zoomSection_mul _ _ hl, conj_zoomSection_mul _ _ hl,
    norm_zoomSection_sq _ _ hl, norm_zoomSection_sq _ _ hl, h1, ← smul_add, ← mul_add, real_smul,
    ofReal_mul, mul_div_mul_left _ _ (ofReal_ne_zero.2 (inv_ne_zero hl.ne'))] at h3

/-- A number is nearly `δ` times a power of two. -/
private theorem exists_scale {a δ : ℝ} (ha : 0 < a) (h : a ≤ δ) :
    ∃ n : ℕ, δ / 2 * (1 / 2 ^ n) ≤ a ∧ a ≤ δ * (1 / 2 ^ n) := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div ha).2 h) one_lt_two
  rw [le_div_iff₀ ha] at hn
  rw [div_lt_iff₀ ha, pow_succ] at hn'
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨n, ?_, ?_⟩
  · rw [mul_one_div, div_le_iff₀ h2]
    linarith
  · rw [mul_one_div, le_div_iff₀ h2]
    linarith

/-- **At each point of a flat ray** there is a scale at which the field is nearly constant along the
ray and the solutions along the ray are near it. -/
theorem exists_window : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ M θ : ℝ, 0 < δ → δ ≤ δ₀ → 0 < θ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ N, ∃ K : ℝ,
      0 < K ∧ ∀ {κ : ℝ} {b : ℂ}, |b.im| ≤ 3 / 4 → K ≤ κ * |c * b.im ^ 3| ^ 3 → ∃ l : ℝ, 0 < l ∧
        l ≤ θ * |b.im| ∧ N ≤ l ^ 3 * κ ∧ δ / 2 * l ≤ |c * b.im ^ 3| ∧ |c * b.im ^ 3| ≤ δ * l ∧
        zoomProfile b.im l (fun t => c * t ^ 3) = slowCube (c * b.im ^ 3 / l) (l / b.im) ∧
        ∀ {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ},
          IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β →
          IsAlongRay D L (l ^ 3 * κ) (ball 0 M) (zoomProfile b.im l fun t => c * t ^ 3)
            (zoomForm b l A) (zoomSection b l α) (zoomSection b l β) ∧
          ∀ s t z : ℂ, ‖s‖ ^ 2 - ‖t‖ ^ 2 = c * b.im ^ 3 →
            conj s * t = raySnd (fun t => c * t ^ 3) (b, z) → l ≤ ‖z‖ → ‖z‖ < 2 →
              3 / 4 ≤ ‖firstPart (fun _ => s) (fun _ => t) α β (b, z)‖ ^ 2 := by
  obtain ⟨D₀, h1⟩ := exists_isRaySolution_zoom
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, h1⟩ := h1 D hD
  refine ⟨max L₀ 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨δ₁, K₁, hδ₁, hK₁, h1⟩ := h1 L ((le_max_left _ _).trans hL)
  refine ⟨min (δ₁ / 2) (1 / 200), by positivity, fun δ M θ hδ hδ₀ hθ => ?_⟩
  have hδ2 := le_min_iff.1 hδ₀
  set R : ℝ := 1 + L
  set M' : ℝ := max M 1
  have hM' : 0 < M' := lt_max_of_lt_right one_pos
  set B : ℝ := 6 * R ^ 2 / δ₁ + 1200 * L * R ^ 2 + (1 + 8 * M' + 2 / θ) / δ
  have hB : 0 < B := by positivity
  refine ⟨1 / B, by positivity, fun c hc hcB N => ⟨δ ^ 3 * (|N| + K₁), by positivity,
    fun {κ b} hb hK => ?_⟩⟩
  -- the bounds of `c`
  have h2 {x : ℝ} (hx : x ≤ B) : c * x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx hc.le).trans ((le_div_iff₀ hB).1 hcB)
  have c1 : 6 * c * R ^ 2 ≤ δ₁ ∧ L * (6 * c * R ^ 2) ≤ 1 / 200 := by
    have p1 : 0 ≤ 6 * R ^ 2 / δ₁ := by positivity
    have p2 : 0 ≤ 1200 * L * R ^ 2 := by positivity
    have p3 : 0 ≤ (1 + 8 * M' + 2 / θ) / δ := by positivity
    have h3 := h2 (x := 6 * R ^ 2 / δ₁) (by linarith)
    rw [mul_div_assoc', div_le_one hδ₁] at h3
    have h4 := h2 (x := 1200 * L * R ^ 2) (by linarith)
    constructor <;> linarith
  have c2 : c * (1 + 8 * M' + 2 / θ) ≤ δ := by
    have p1 : 0 ≤ 6 * R ^ 2 / δ₁ + 1200 * L * R ^ 2 := by positivity
    have h3 := h2 (x := (1 + 8 * M' + 2 / θ) / δ) (by linarith)
    rwa [mul_div_assoc', div_le_one hδ] at h3
  have c3 : c ≤ δ ∧ 8 * (c * M') ≤ δ ∧ 2 * c / θ ≤ δ := by
    have p1 : 0 ≤ c * M' := by positivity
    have p2 : 0 ≤ 2 * c / θ := by positivity
    have h3 : c * (1 + 8 * M' + 2 / θ) = c + 8 * (c * M') + 2 * c / θ := by ring
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  set k : ℝ → ℝ := fun t => c * t ^ 3
  have hk : ContDiff ℝ ∞ k := contDiff_const.mul (contDiff_id.pow 3)
  have hkd {t₀ : ℝ} (ht₀ : |t₀| ≤ 1) (t : ℝ) (ht : |t - t₀| < L) (n : ℕ) (hn : 1 ≤ n)
      (hn4 : n ≤ 4) : |iteratedDeriv n k t| ≤ 6 * c * R ^ 2 :=
    abs_iteratedDeriv_cube_le hc.le (by linarith : 1 ≤ R)
      (by linarith [abs_sub_abs_le_abs_sub t t₀] : |t| ≤ R) hn hn4
  have hk3 (t : ℝ) : |k t| = c * |t| ^ 3 := by rw [abs_mul, abs_of_pos hc, abs_pow]
  -- the scale
  change _ ≤ κ * |k b.im| ^ 3 at hK
  have hp : 0 < δ ^ 3 * (|N| + K₁) := by positivity
  have ha0 : 0 < |k b.im| := by
    refine (abs_nonneg _).lt_of_ne' fun h3 => ?_
    rw [h3, zero_pow three_ne_zero, mul_zero] at hK
    exact hp.not_ge hK
  have hκ : 0 < κ := by
    by_contra h3
    exact (hp.trans_le hK).not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) (by positivity))
  have hb0 : 0 < |b.im| := by
    refine (abs_nonneg _).lt_of_ne' fun h3 => ha0.ne' ?_
    rw [hk3, h3, zero_pow three_ne_zero, mul_zero]
  have hac : |k b.im| ≤ c * |b.im| := by
    rw [hk3]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hb0.le (by linarith) three_ne_zero) hc.le
  obtain ⟨n, hla, hal⟩ := exists_scale ha0
    ((hac.trans (mul_le_of_le_one_right hc.le (by linarith))).trans c3.1)
  set l : ℝ := 1 / 2 ^ n
  have hl : 0 < l := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hkn : |k b.im| * 2 ^ n ≤ δ := by rwa [mul_one_div, le_div_iff₀ h2n] at hal
  have hl3 : l ^ 3 * κ = κ / 8 ^ n := by
    rw [one_div_pow, ← pow_mul, mul_comm n, pow_mul]
    norm_num
    ring
  have hNκ : |N| + K₁ ≤ l ^ 3 * κ := by
    have h3 : κ * |k b.im| ^ 3 ≤ κ * (δ * l) ^ 3 := by gcongr
    have h4 : δ ^ 3 * (|N| + K₁) ≤ δ ^ 3 * (l ^ 3 * κ) := by linarith [mul_pow δ l 3]
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hlb : l ≤ θ * |b.im| := by
    refine le_of_mul_le_mul_left ?_ hδ
    have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hθ).1 c3.2.2) hb0.le
    linarith
  have hlM : l * M' ≤ |b.im| / 4 := by
    refine le_of_mul_le_mul_left ?_ hδ
    have h3 := mul_le_mul_of_nonneg_right c3.2.1 hb0.le
    have h4 := mul_le_mul_of_nonneg_right (hla.trans hac) hM'.le
    linarith
  refine ⟨l, hl, hlb, by linarith [le_abs_self N], hla, hal, ?_, fun {A α β} h =>
    ⟨isAlongRay_zoom fun d hd => ?_, fun s t z hst hw hlz hz => ?_⟩⟩
  · have h3 : b.im ≠ 0 := abs_pos.1 hb0
    funext x
    simp only [zoomProfile, slowCube, k]
    field_simp
  · -- the points near `b`
    have h3 : |(b + l * d).im - b.im| ≤ |b.im| / 4 := by
      refine le_trans ?_ hlM
      rw [add_im, add_sub_cancel_left, im_ofReal_mul, abs_mul, abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left ((abs_im_le_norm d).trans
        ((mem_ball_zero_iff.1 hd).le.trans (le_max_left _ _))) hl.le
    have h4 : |(b + l * d).im| ≤ 5 / 4 * |b.im| := by
      linarith [abs_sub_abs_le_abs_sub (b + l * d).im b.im]
    have h5 : |k (b + l * d).im| ≤ 2 * |k b.im| := by
      rw [hk3, hk3]
      calc c * |(b + l * d).im| ^ 3 ≤ c * (5 / 4 * |b.im|) ^ 3 := by gcongr
        _ = 125 / 64 * (c * |b.im| ^ 3) := by ring
        _ ≤ 2 * (c * |b.im| ^ 3) := by gcongr; norm_num
    have h6 : |(b + l * d).im| ≤ 1 := by linarith
    rw [hl3]
    refine h1 hk (fun t ht n hn hn4 => (hkd h6 t ht n hn hn4).trans c1.1) (h _ h6) n ?_ ?_
    · rw [← le_div_iff₀ (by positivity), ← hl3]
      linarith [abs_nonneg N]
    · linarith [mul_le_mul_of_nonneg_right h5 h2n.le]
  · -- the scale of `z`
    have hz2 : ∃ j : ℕ, (1 : ℝ) / 2 ^ j ≤ ‖z‖ := ⟨n, hlz⟩
    classical
    obtain ⟨j, hj, hjn, hj'⟩ : ∃ j : ℕ, (1 : ℝ) / 2 ^ j ≤ ‖z‖ ∧ j ≤ n ∧ ‖z‖ < 2 * (1 / 2 ^ j) := by
      refine ⟨Nat.find hz2, Nat.find_spec hz2, Nat.find_min' hz2 hlz, ?_⟩
      rcases h3 : Nat.find hz2 with _ | j
      · simpa using hz
      · have h4 := not_le.1 (Nat.find_min hz2 (m := j) (by omega))
        rwa [pow_succ, ← div_div, mul_div_cancel₀ _ two_ne_zero]
    have h3 : |k b.im| * 2 ^ j ≤ δ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hjn) ha0.le).trans hkn
    have h4 := h1 hk (fun t ht n hn hn4 => (hkd (by linarith) t ht n hn hn4).trans c1.1)
      (h b (by linarith : |b.im| ≤ 1)) j (by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hjn) hK₁.le).trans ?_
        rw [← le_div_iff₀ (by positivity), ← hl3]
        linarith [abs_nonneg N]) (by linarith)
    have h5 : 6 * c * R ^ 2 ≤ L * (6 * c * R ^ 2) := le_mul_of_one_le_left (by positivity) hL1
    refine h4.le_norm_firstPart_sq_of_zoom (by positivity) (.zoom hk (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)) (hkd (by linarith)) (by linarith)
        ?_) (by linarith) hj hj' hst hw
    rw [div_div_eq_mul_div, div_one]
    linarith

end SeibergWitten.FlatRay
