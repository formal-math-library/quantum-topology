/-
The zeros of solutions of the Seiberg-Witten equations along a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisWindow
import Canon.Lemmas.SeibergWitten.FlatRay.CriticalPhase
import Canon.Lemmas.SeibergWitten.FlatRay.PositionStep

/-!
# The positions of zeros along a flat ray

The zeros of a solution near a flat ray are a curve near the ray. Its distance from the ray does not
grow towards the start of the ray, up to an error that is small in the unit of length that belongs
to the field.

## Main result

* `SeibergWitten.FlatRay.exists_norm_snd_le_along_ray`: **the ray does not magnify** distances.

## Implementation notes

In coordinates of the right scale the distance in the middle of a disc is at most `q` times the
greatest distance in the disc, with `q < 1`. We use this twice: first for the quotient of the
distance and the length of the field, then for the distance itself.
-/

open Complex Metric Set SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- A bound that improves itself. -/
private theorem norm_le_of_step {R : Set ℂ} {Z : ℂ → ℂ → Prop} {W E : ℂ → ℝ} {q ρ A B : ℝ}
    (hq : q < 1) (hρ : ρ = (1 - q) / 2) (hA : 0 ≤ A) (hW : ∀ b ∈ R, 0 < W b) (hE : ∀ b ∈ R, 0 ≤ E b)
    (hB : ∀ b ∈ R, ∀ z, Z b z → ‖z‖ ≤ B * W b)
    (h : ∀ b ∈ R, ∃ l : ℝ, (∀ b', ‖b' - b‖ < l → 0 ≤ W b' ∧ W b' ≤ (1 + ρ) * W b ∧
      E b' ≤ (1 + ρ) * E b ∧ (b' ∈ R ∨ ∀ z, Z b' z → ‖z‖ ≤ A * W b' + E b')) ∧
      ∀ d, (∀ b', ‖b' - b‖ < l → ∀ z, Z b' z → ‖z‖ ≤ d) →
        ∀ z, Z b z → ‖z‖ ≤ q * d + ρ * E b) :
    ∀ b ∈ R, ∀ z, Z b z → ‖z‖ ≤ A * W b + E b := by
  intro b hb z hz
  set T : Set ℝ := {x | ∃ b ∈ R, ∃ z, Z b z ∧ x = (‖z‖ - E b) / W b} with hT
  have hne : T.Nonempty := ⟨_, b, hb, z, hz, rfl⟩
  have hbd : BddAbove T := by
    refine ⟨B, ?_⟩
    rintro x ⟨b, hb, z, hz, rfl⟩
    rw [div_le_iff₀ (hW b hb)]
    linarith [hB b hb z hz, hE b hb]
  set m := max A (sSup T) with hm
  have hm0 : 0 ≤ m := hA.trans (le_max_left _ _)
  have h1 : ∀ b ∈ R, ∀ z, Z b z → ‖z‖ ≤ m * W b + E b := by
    intro b hb z hz
    have h2 : (‖z‖ - E b) / W b ≤ sSup T := le_csSup hbd ⟨b, hb, z, hz, rfl⟩
    rw [div_le_iff₀ (hW b hb)] at h2
    nlinarith [hW b hb, le_max_right A (sSup T)]
  have h2 : sSup T ≤ (1 + q) / 2 * m := by
    refine csSup_le hne ?_
    rintro x ⟨b, hb, z, hz, rfl⟩
    rw [div_le_iff₀ (hW b hb)]
    obtain ⟨l, h3, h4⟩ := h b hb
    have h5 := h4 ((1 + ρ) * (m * W b + E b)) (fun b' hb' z' hz' => ?_) z hz
    · have h6 : 0 ≤ m * W b := mul_nonneg hm0 (hW b hb).le
      have h7 := hE b hb
      have h8 : q * (1 + ρ) ≤ (1 + q) / 2 := by
        rw [hρ]
        nlinarith
      have h9 : q * (1 + ρ) + ρ ≤ 1 := by linarith
      nlinarith
    · obtain ⟨h5, h6, h7, h8⟩ := h3 b' hb'
      have h9 : ‖z'‖ ≤ m * W b' + E b' := by
        rcases h8 with h8 | h8
        · exact h1 b' h8 z' hz'
        · exact (h8 z' hz').trans (by gcongr; exact le_max_left _ _)
      nlinarith
  have h3 : sSup T ≤ A := by
    by_contra! h4
    rw [hm, max_eq_right h4.le] at h2
    nlinarith
  have h4 := h1 b hb z hz
  rwa [hm, max_eq_left h3] at h4

/-- One step towards the start of the ray. -/
private theorem exists_step : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ q : ℝ, 0 ≤ q ∧
    q < 1 ∧ ∀ θ : ℝ, 0 < θ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ ε : ℝ, 0 < ε →
      ∃ η N : ℝ, 0 < η ∧ 0 < N ∧ ∀ {κ : ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ} {b : ℂ},
        IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β → 0 < b.im → b.im ≤ 3 / 4 →
        N ≤ κ * (c * b.im ^ 3) ^ 3 → ∃ l : ℝ, 0 < l ∧ l ≤ θ * b.im ∧ ∀ d,
          1 ≤ ε ∨ d ≤ η * (c * b.im ^ 3) → (∀ p : ℂ × ℂ, ‖p.1 - b‖ < l → ‖p.2‖ < 2 →
            rayPart (fun t => c * t ^ 3) α β p = 0 → ‖p.2‖ ≤ d) → ∀ z : ℂ, ‖z‖ < 2 →
              rayPart (fun t => c * t ^ 3) α β (b, z) = 0 →
                ‖z‖ ≤ q * d + ε / √(κ * (c * b.im ^ 3)) := by
  obtain ⟨D₀, hD₀⟩ := exists_axisWindow
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hD₀ D hD
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨δ₀, hδ₀, hw⟩ := hL₀ L hL
  set δ := min δ₀ (1 / 100) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
  obtain ⟨θ₁, q, hθ₁, hq, hq1, hs⟩ := exists_norm_snd_le_of_zeros hδ0 hδ1
  obtain ⟨D₂, hw1⟩ := hw δ hδ0 (min_le_left _ _)
  obtain ⟨η₁, hη₁, hs1⟩ := hs D₂
  obtain ⟨η₂, K₂, hη₂, hs2⟩ := hs1 1 one_pos
  refine ⟨q, hq, hq1, fun θ hθ => ?_⟩
  obtain ⟨c₀, hc₀, hw2⟩ := hw1 (min θ (min θ₁ 1)) (min η₁ η₂) (by positivity) (by positivity)
  refine ⟨c₀, hc₀, fun c hc hcc ε hε => ?_⟩
  obtain ⟨η, K, hη, hs3⟩ := hs1 ε hε
  obtain ⟨N, hN, hw3⟩ := hw2 c hc hcc (max 1 (max K K₂))
  refine ⟨η, N, hη, hN, fun {κ A α β b} h hb hb1 hκ => ?_⟩
  obtain ⟨l, hl, hlb, hNl, h1, h2, h3, h0⟩ := hw3 hb hb1 hκ
  obtain ⟨h4, h5, h6⟩ := h0 h
  have hk : 0 < c * b.im ^ 3 := by positivity
  refine ⟨l, hl, hlb.trans (by gcongr; exact min_le_left _ _), fun d hd h7 z hz hz0 => ?_⟩
  have h8 (p : ℂ × ℂ) : rayPart (slowCube (c * b.im ^ 3 / l) (l / b.im)) (zoomSection b l α)
      (zoomSection b l β) p = rayPart (fun t => c * t ^ 3) α β ((b, 0) + l • p) := by
    rw [← h3]
    exact rayPart_zoom hl b α β p
  rw [h3] at h4
  have hκ' : 0 < l ^ 3 * κ := zero_lt_one.trans_le ((le_max_left _ _).trans hNl)
  have hκ0 : 0 < κ := pos_of_mul_pos_right hκ' (by positivity)
  have ha : δ / 3 ≤ c * b.im ^ 3 / l := by
    rw [le_div_iff₀ hl]
    exact h1
  have ha' : c * b.im ^ 3 / l ≤ 2 / 3 * δ := by
    rw [div_le_iff₀ hl]
    exact h2
  have hθ' : |l / b.im| ≤ θ₁ := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hb]
    exact hlb.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have hl1 : l ≤ 1 := by
    have : l ≤ 1 * b.im :=
      hlb.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hzl : ‖z‖ < l := by
    by_contra! h9
    have := h6 z h9 hz
    rw [hz0, norm_zero] at this
    norm_num at this
  have hz' : ((l⁻¹ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ hl]
    linarith
  have hz1 : rayPart (slowCube (c * b.im ^ 3 / l) (l / b.im)) (zoomSection b l α)
      (zoomSection b l β) (0, ((l⁻¹ : ℝ) : ℂ) * z) = 0 := by
    have : ((b, 0) : ℂ × ℂ) + l • ((0, ((l⁻¹ : ℝ) : ℂ) * z) : ℂ × ℂ) = (b, z) := by
      ext1
      · simp
      · simp [hl.ne']
    rw [h8, this, hz0]
  have h9 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2)
      (hp0 : rayPart (slowCube (c * b.im ^ 3 / l) (l / b.im)) (zoomSection b l α)
        (zoomSection b l β) p = 0) : ‖p.2‖ ≤ d / l ∧ ‖p.2‖ ≤ min η₁ η₂ := by
    rw [h8] at hp0
    have hp1 := mem_ball_zero_iff.1 hp.1
    have hp2 := mem_ball_zero_iff.1 hp.2
    have h10 : l * ‖p.2‖ < 2 := by nlinarith
    refine ⟨?_, h5 p ⟨ball_subset_ball (by norm_num) hp.1, hp.2⟩ (by rw [hp0]; norm_num)⟩
    have h11 := h7 ((b, 0) + l • p) (by simpa [abs_of_pos hl] using mul_lt_mul_of_pos_left hp1 hl)
      (by simpa [abs_of_pos hl] using h10) hp0
    rw [le_div_iff₀ hl, mul_comm]
    simpa [abs_of_pos hl] using h11
  have h10 : ‖((l⁻¹ : ℝ) : ℂ) * z‖ ≤ q * (d / l) + ε / √(l ^ 3 * κ) := by
    rcases hd with hd | hd
    · refine (hs2 (((le_max_right _ _).trans (le_max_right _ _)).trans hNl) ha ha' hθ' h4
        (fun p hp hp1 => (h5 p hp (by rwa [← h8])).trans (min_le_left _ _))
        (min_le_right (d / l) η₂)
        (fun p hp hp1 => le_min (h9 p hp hp1).1 ((h9 p hp hp1).2.trans (min_le_right _ _))) _ hz'
        hz1).trans ?_
      gcongr
      exact min_le_left _ _
    · refine hs3 (((le_max_left _ _).trans (le_max_right _ _)).trans hNl) ha ha' hθ' h4
        (fun p hp hp1 => (h5 p hp (by rwa [← h8])).trans (min_le_left _ _)) ?_
        (fun p hp hp1 => (h9 p hp hp1).1) _ hz' hz1
      rw [div_le_iff₀ hl]
      refine hd.trans ?_
      gcongr
      nlinarith
  have h11 : l * (ε / √(l ^ 3 * κ)) ≤ ε / √(κ * (c * b.im ^ 3)) := by
    have h12 : √(l ^ 3 * κ) = l * √(κ * l) := by
      rw [show l ^ 3 * κ = l ^ 2 * (κ * l) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hl.le]
    have h13 : l * (ε / √(l ^ 3 * κ)) = ε / √(κ * l) := by
      rw [h12]
      field_simp
    rw [h13]
    gcongr
    nlinarith
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hl] at h10
  calc ‖z‖ ≤ _ := h10
    _ = q * d + l * (ε / √(l ^ 3 * κ)) := by field_simp
    _ ≤ _ := by linarith

/-- The field is nearly constant in a window. -/
private theorem window_bounds {t t' ρ c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (ht : 0 < t) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 2) (h : |t' - t| ≤ ρ / 8 * t) : 0 < t' ∧ c * t' ^ 3 ≤ (1 + ρ) * (c * t ^ 3) ∧
      c * t ^ 3 ≤ (1 + ρ) ^ 2 * (c * t' ^ 3) ∧
      1 / √(κ * (c * t' ^ 3)) ≤ (1 + ρ) * (1 / √(κ * (c * t ^ 3))) := by
  have h1 := abs_le.1 h
  have h2 : (1 - ρ / 8) * t ≤ t' := by linarith
  have h3 : t' ≤ (1 + ρ / 8) * t := by linarith
  have h4 : 0 < (1 - ρ / 8) * t := mul_pos (by linarith) ht
  have h5 : 0 < t' := by linarith
  have h6 : t' ^ 3 ≤ ((1 + ρ / 8) * t) ^ 3 := pow_le_pow_left₀ h5.le h3 3
  have h7 : ((1 - ρ / 8) * t) ^ 3 ≤ t' ^ 3 := pow_le_pow_left₀ h4.le h2 3
  have h8 : (1 + ρ / 8) ^ 3 ≤ 1 + ρ := by nlinarith [mul_pos hρ hρ]
  have h9 : 1 ≤ (1 + ρ) ^ 2 * (1 - ρ / 8) ^ 3 := by
    have h10 : 1 - 3 / 8 * ρ ≤ (1 - ρ / 8) ^ 3 := by nlinarith [mul_pos hρ hρ]
    have h11 : (1 + 2 * ρ) * (1 - 3 / 8 * ρ) ≤ (1 + ρ) ^ 2 * (1 - ρ / 8) ^ 3 := by
      gcongr
      · linarith
      · nlinarith
    nlinarith
  have h10 : t ^ 3 ≤ (1 + ρ) ^ 2 * t' ^ 3 := by
    calc t ^ 3 ≤ (1 + ρ) ^ 2 * (1 - ρ / 8) ^ 3 * t ^ 3 := le_mul_of_one_le_left (by positivity) h9
      _ = (1 + ρ) ^ 2 * ((1 - ρ / 8) * t) ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h11 : c * t ^ 3 ≤ (1 + ρ) ^ 2 * (c * t' ^ 3) := by nlinarith
  refine ⟨h5, ?_, h11, ?_⟩
  · calc c * t' ^ 3 ≤ c * ((1 + ρ / 8) * t) ^ 3 := by gcongr
      _ = (1 + ρ / 8) ^ 3 * (c * t ^ 3) := by ring
      _ ≤ _ := by gcongr
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + ρ), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)

section Passes

variable {Z : ℂ → ℂ → Prop} {c κ q ρ x H ε M : ℝ}

/-- The end of the ray. -/
private theorem window_end (hρ1 : ρ ≤ 1 / 2) (hc : 0 < c)
    (hend : ∀ b z, 1 / 2 ≤ b.im → b.im ≤ 1 → Z b z → ‖z‖ ≤ H) {b b' : ℂ} {l : ℝ} (hb : 0 < b.im)
    (hb1 : b.im ≤ 1 / 2) (hl : l ≤ ρ / 8 * b.im) (h1 : ‖b' - b‖ < l) (h2 : 1 / 2 < b'.im) {z : ℂ}
    (hz : Z b' z) : ‖z‖ ≤ H ∧ c / 8 ≤ c * b'.im ^ 3 := by
  have h3 : b'.im - b.im ≤ ρ / 8 * b.im :=
    (le_abs_self _).trans (((sub_im b' b ▸ abs_im_le_norm _).trans h1.le).trans hl)
  refine ⟨hend b' z h2.le (by nlinarith) hz, ?_⟩
  have h4 : (1 / 2 : ℝ) ^ 3 ≤ b'.im ^ 3 := pow_le_pow_left₀ (by norm_num) h2.le 3
  nlinarith

/-- The first pass: the zeros are near the ray in comparison with the length of the field. -/
private theorem first_pass (hc : 0 < c) (hc1 : c ≤ 1) (hκ : 0 < κ)
    (hx : κ * x ^ 3 = 1) (hq : q < 1) (hρ : ρ = (1 - q) / 2) (hρ1 : ρ ≤ 1 / 2) (hH : 0 ≤ H)
    (hε : 0 < ε) (hM : 1 ≤ M) (hZ : ∀ b z, Z b z → ‖z‖ < 2)
    (hend : ∀ b z, 1 / 2 ≤ b.im → b.im ≤ 1 → Z b z → ‖z‖ ≤ H)
    (hcrit : ∀ b z, 0 < b.im → κ * (c * b.im ^ 3) ^ 3 ≤ M → Z b z → ‖z‖ ≤ ε * x)
    (hstep : ∀ b, 0 < b.im → b.im ≤ 1 / 2 → M ≤ κ * (c * b.im ^ 3) ^ 3 → ∃ l, l ≤ ρ / 8 * b.im ∧
      ∀ d, (∀ b', ‖b' - b‖ < l → ∀ z, Z b' z → ‖z‖ ≤ d) →
        ∀ z, Z b z → ‖z‖ ≤ q * d + 1 / √(κ * (c * b.im ^ 3))) :
    ∀ b ∈ {b : ℂ | 0 < b.im ∧ b.im ≤ 1 / 2 ∧ M ≤ κ * (c * b.im ^ 3) ^ 3}, ∀ z, Z b z →
      ‖z‖ ≤ (8 * H / c + 4 * ε) * (c * b.im ^ 3) + ρ⁻¹ * (1 / √(κ * (c * b.im ^ 3))) := by
  have hρ0 : 0 < ρ := by linarith
  have hk0 {b : ℂ} (hb : 0 < b.im) : 0 < c * b.im ^ 3 := by positivity
  refine norm_le_of_step (E := fun b => ρ⁻¹ * (1 / √(κ * (c * b.im ^ 3)))) hq hρ (by positivity)
    (B := 2 * κ) (fun b hb => hk0 hb.1) (fun b hb => by positivity) (fun b hb z hz => ?_)
    (fun b hb => ?_)
  · have h1 : c * b.im ^ 3 ≤ 1 := by
      have : b.im ^ 3 ≤ 1 := pow_le_one₀ hb.1.le (by linarith [hb.2.1])
      nlinarith
    have h2 : (c * b.im ^ 3) ^ 3 ≤ c * b.im ^ 3 :=
      pow_le_of_le_one (hk0 hb.1).le h1 (by norm_num)
    have h3 : κ * (c * b.im ^ 3) ^ 3 ≤ κ * (c * b.im ^ 3) := by gcongr
    linarith [hZ b z hz, hb.2.2]
  · obtain ⟨l, hlb, h1⟩ := hstep b hb.1 hb.2.1 hb.2.2
    refine ⟨l, fun b' hb' => ?_, fun d hd z hz => ?_⟩
    · obtain ⟨h2, h3, h4, h5⟩ := window_bounds (t' := b'.im) hc hκ hb.1 hρ0 hρ1
        (((sub_im b' b ▸ abs_im_le_norm _).trans hb'.le).trans hlb)
      have hk' := hk0 h2
      have hE : 0 ≤ ρ⁻¹ * (1 / √(κ * (c * b'.im ^ 3))) := by positivity
      refine ⟨hk'.le, h3, ?_, ?_⟩
      · calc _ ≤ ρ⁻¹ * ((1 + ρ) * (1 / √(κ * (c * b.im ^ 3)))) := by gcongr
          _ = _ := by ring
      by_cases h6 : b'.im ≤ 1 / 2
      · by_cases h7 : M ≤ κ * (c * b'.im ^ 3) ^ 3
        · exact Or.inl ⟨h2, h6, h7⟩
        · refine Or.inr fun z hz => ?_
          have h8 : x ≤ 4 * (c * b'.im ^ 3) := by
            by_contra! h9
            have h10 : c * b.im ^ 3 ≤ 4 * (c * b'.im ^ 3) := by nlinarith
            have h11 := pow_le_pow_left₀ (hk0 hb.1).le h10 3
            have h12 := pow_lt_pow_left₀ h9 (by positivity) (by norm_num : 3 ≠ 0)
            nlinarith [hb.2.2]
          have h9 : ε * x ≤ ε * (4 * (c * b'.im ^ 3)) := by gcongr
          have h10 : 0 ≤ 8 * H / c * (c * b'.im ^ 3) := by positivity
          linarith [hcrit b' z h2 (not_le.1 h7).le hz]
      · refine Or.inr fun z hz => ?_
        obtain ⟨h7, h8⟩ := window_end hρ1 hc hend hb.1 hb.2.1 hlb hb' (not_le.1 h6) hz
        have h9 : H = 8 * H / c * (c / 8) := by field_simp
        have h10 : 8 * H / c * (c / 8) ≤ 8 * H / c * (c * b'.im ^ 3) := by gcongr
        have h12 : 0 ≤ ε * (c * b'.im ^ 3) := by positivity
        linarith
    · rw [mul_inv_cancel_left₀ hρ0.ne']
      exact h1 d hd z hz

/-- The second pass: the distances themselves. -/
private theorem second_pass {a η M' : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hx : 0 < x)
    (hx1 : κ * x ^ 3 = 1) (hq0 : 0 ≤ q) (hq : q < 1) (hρ : ρ = (1 - q) / 2) (hρ1 : ρ ≤ 1 / 2)
    (hH : 0 ≤ H) (hε : 0 < ε) (hη : 0 < η) (hM : 1 ≤ M) (hZ : ∀ b z, Z b z → ‖z‖ < 2)
    (hend : ∀ b z, 1 / 2 ≤ b.im → b.im ≤ 1 → Z b z → ‖z‖ ≤ H) (ha : a ≤ η / 8)
    (hHη : 16 * H ≤ c * η) (hM' : 64 * M ≤ M') (hη' : 8 / (ρ * η) ≤ √M')
    (hfirst : ∀ b ∈ {b : ℂ | 0 < b.im ∧ b.im ≤ 1 / 2 ∧ M ≤ κ * (c * b.im ^ 3) ^ 3}, ∀ z, Z b z →
      ‖z‖ ≤ a * (c * b.im ^ 3) + ρ⁻¹ * (1 / √(κ * (c * b.im ^ 3))))
    (hcrit : ∀ b z, 0 < b.im → κ * (c * b.im ^ 3) ^ 3 ≤ M' → Z b z → ‖z‖ ≤ ε / √M' * x)
    (hstep : ∀ b, 0 < b.im → b.im ≤ 1 / 2 → M' ≤ κ * (c * b.im ^ 3) ^ 3 → ∃ l, l ≤ ρ / 8 * b.im ∧
      ∀ d ≤ η * (c * b.im ^ 3), (∀ b', ‖b' - b‖ < l → ∀ z, Z b' z → ‖z‖ ≤ d) →
        ∀ z, Z b z → ‖z‖ ≤ q * d + ρ * ε / √(κ * (c * b.im ^ 3))) {b z : ℂ} (hb : 0 < b.im)
    (hb1 : b.im ≤ 1 / 2) (hz : Z b z) : ‖z‖ ≤ H + ε / √(κ * (c * b.im ^ 3)) := by
  have hρ0 : 0 < ρ := by linarith
  have hk0 {b : ℂ} (hb : 0 < b.im) : 0 < c * b.im ^ 3 := by positivity
  have hcrit' (b z : ℂ) (hb : 0 < b.im) (hb1 : κ * (c * b.im ^ 3) ^ 3 ≤ M') (hz : Z b z) :
      ‖z‖ ≤ ε / √(κ * (c * b.im ^ 3)) := by
    refine (hcrit b z hb hb1 hz).trans ?_
    have hk := hk0 hb
    have h1 : κ * (c * b.im ^ 3) * x ^ 2 ≤ M' := by
      by_contra! h2
      have h3 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num : 3 ≠ 0)
      have h4 : (κ * (c * b.im ^ 3) * x ^ 2) ^ 3 =
          κ * (c * b.im ^ 3) ^ 3 * (κ * x ^ 3) ^ 2 := by ring
      have h5 : M' ≤ M' ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      rw [h4, hx1] at h3
      linarith
    have h2 : √(κ * (c * b.im ^ 3)) * x ≤ √M' := by
      rw [← Real.sqrt_sq hx.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h1
    have h3 : 0 < √M' := Real.sqrt_pos.2 (by linarith)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h3 (by positivity)]
    nlinarith
  by_cases hb2 : M' ≤ κ * (c * b.im ^ 3) ^ 3
  · have h := norm_le_of_step (R := {b : ℂ | 0 < b.im ∧ b.im ≤ 1 / 2 ∧ M' ≤ κ * (c * b.im ^ 3) ^ 3})
      (W := fun _ => 1) (E := fun b => ε * (1 / √(κ * (c * b.im ^ 3)))) (Z := Z) hq hρ hH (B := 2)
      (fun b hb => one_pos) (fun b hb => by positivity) (fun b hb z hz => by linarith [hZ b z hz])
      (fun b hb => ?_) b ⟨hb, hb1, hb2⟩ z hz
    · simpa [div_eq_mul_inv] using h
    · obtain ⟨l, hlb, h1⟩ := hstep b hb.1 hb.2.1 hb.2.2
      refine ⟨l, fun b' hb' => ?_, fun d hd z hz => ?_⟩
      · obtain ⟨h2, h3, h4, h5⟩ := window_bounds (t' := b'.im) hc hκ hb.1 hρ0 hρ1
          (((sub_im b' b ▸ abs_im_le_norm _).trans hb'.le).trans hlb)
        refine ⟨zero_le_one, by linarith, ?_, ?_⟩
        · calc _ ≤ ε * ((1 + ρ) * (1 / √(κ * (c * b.im ^ 3)))) := by gcongr
            _ = _ := by ring
        by_cases h6 : b'.im ≤ 1 / 2
        · by_cases h7 : M' ≤ κ * (c * b'.im ^ 3) ^ 3
          · exact Or.inl ⟨h2, h6, h7⟩
          · refine Or.inr fun z hz => ?_
            have := hcrit' b' z h2 (not_le.1 h7).le hz
            rw [mul_one_div]
            linarith
        · refine Or.inr fun z hz => ?_
          have h7 := (window_end hρ1 hc hend hb.1 hb.2.1 hlb hb' (not_le.1 h6) hz).1
          have h8 : 0 ≤ ε * (1 / √(κ * (c * b'.im ^ 3))) := by positivity
          linarith
      · have h2 := h1 (min d (η * (c * b.im ^ 3))) (min_le_right _ _)
          (fun b' hb' z' hz' => le_min (hd b' hb' z' hz') ?_) z hz
        · have h3 : q * min d (η * (c * b.im ^ 3)) ≤ q * d := by
            gcongr
            exact min_le_left _ _
          calc ‖z‖ ≤ _ := h2
            _ ≤ q * d + ρ * ε / √(κ * (c * b.im ^ 3)) := by gcongr
            _ = _ := by ring
        · obtain ⟨h2, h3, h4, h5⟩ := window_bounds (t' := b'.im) hc hκ hb.1 hρ0 hρ1
            (((sub_im b' b ▸ abs_im_le_norm _).trans hb'.le).trans hlb)
          have hk := hk0 hb.1
          have hk' := hk0 h2
          by_cases h6 : b'.im ≤ 1 / 2
          · have h7 : c * b.im ^ 3 ≤ 4 * (c * b'.im ^ 3) := by nlinarith
            have h8 := pow_le_pow_left₀ hk.le h7 3
            have h9 := hfirst b' ⟨h2, h6, by nlinarith [hb.2.2]⟩ z' hz'
            have h10 : 1 / √(κ * (c * b.im ^ 3)) ≤ c * b.im ^ 3 * (ρ * η / 8) := by
              have h11 : 8 / (ρ * η) ≤ √(κ * (c * b.im ^ 3)) * (c * b.im ^ 3) := by
                refine hη'.trans ?_
                rw [← Real.sqrt_sq hk.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
                exact Real.sqrt_le_sqrt (by linarith [hb.2.2])
              rw [div_le_iff₀ (by positivity)] at h11 ⊢
              linarith
            have h11 : 1 / √(κ * (c * b'.im ^ 3)) ≤ 2 * (c * b.im ^ 3 * (ρ * η / 8)) := by
              refine h5.trans ?_
              gcongr
              linarith
            have h12 : a * (c * b'.im ^ 3) ≤ η / 8 * (2 * (c * b.im ^ 3)) :=
              mul_le_mul ha (by nlinarith) hk'.le (by positivity)
            have h13 : ρ⁻¹ * (1 / √(κ * (c * b'.im ^ 3))) ≤ c * b.im ^ 3 * η / 4 := by
              rw [inv_mul_le_iff₀ hρ0]
              linarith
            have h14 : 0 ≤ η * (c * b.im ^ 3) := by positivity
            linarith
          · obtain ⟨h7, h8⟩ := window_end hρ1 hc hend hb.1 hb.2.1 hlb hb' (not_le.1 h6) hz'
            nlinarith
  · exact (hcrit' b z hb (not_le.1 hb2).le hz).trans (by linarith)

end Passes

/-- **The ray does not magnify**: zeros that are near the ray at its end are near it everywhere. -/
theorem exists_norm_snd_le_along_ray : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ c₀ : ℝ,
    0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ ε, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ {κ H : ℝ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, K ≤ κ → 0 ≤ H → K * H ≤ 1 →
      IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β →
      (∀ p : ℂ × ℂ, 1 / 2 ≤ p.1.im → p.1.im ≤ 1 → ‖p.2‖ < 2 →
        rayPart (fun t => c * t ^ 3) α β p = 0 → ‖p.2‖ ≤ H) →
      ∀ p : ℂ × ℂ, 0 < p.1.im → p.1.im ≤ 1 / 2 → ‖p.2‖ < 2 →
        rayPart (fun t => c * t ^ 3) α β p = 0 → ‖p.2‖ ≤ H + ε / √(κ * (c * p.1.im ^ 3)) := by
  obtain ⟨D₁, hD₁⟩ := exists_step
  obtain ⟨D₂, hD₂⟩ := exists_norm_le_critical
  refine ⟨max D₁ D₂, fun D hD => ?_⟩
  obtain ⟨L₁, hL₁⟩ := hD₁ D ((le_max_left _ _).trans hD)
  obtain ⟨L₂, hL₂⟩ := hD₂ D ((le_max_right _ _).trans hD)
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  obtain ⟨q, hq, hq1, hs⟩ := hL₁ L ((le_max_left _ _).trans hL)
  obtain ⟨c₂, hc₂, hcrit⟩ := hL₂ L ((le_max_right _ _).trans hL)
  set ρ := (1 - q) / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ ≤ 1 / 2 := by linarith
  obtain ⟨c₁, hc₁, hs1⟩ := hs (ρ / 8) (by positivity)
  refine ⟨min c₁ (min c₂ 1), by positivity, fun c hc hcc ε hε => ?_⟩
  have hcc1 : c ≤ 1 := hcc.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, N₁, -, hN₁, hstep1⟩ := hs1 c hc (hcc.trans (min_le_left _ _)) 1 one_pos
  obtain ⟨η, N₂, hη, hN₂, hstep2⟩ := hs1 c hc (hcc.trans (min_le_left _ _)) (ρ * ε) (by positivity)
  set M₁ := max N₁ 1 with hM₁
  set M₂ := max N₂ (max (64 * M₁) ((8 / (ρ * η)) ^ 2)) with hM₂
  have hM₁1 : 1 ≤ M₁ := le_max_right _ _
  have hM₂1 : 64 * M₁ ≤ M₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂0 : 1 ≤ M₂ := by linarith
  set ε₂ := min (ε / √M₂) (η / 64) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  obtain ⟨K, hK⟩ := hcrit c hc (hcc.trans ((min_le_right _ _).trans (min_le_left _ _))) M₂ ε₂ hε₂0
  refine ⟨max K (max 1 (128 / (c * η))), by positivity, fun {κ H A α β} hκ hH hKH h hend => ?_⟩
  have hκ1 : 1 ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hx0 : 0 < κ ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hκ0 _
  have hx1 : κ * (κ ^ (-(1 / 3) : ℝ)) ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
    norm_num
    rw [Real.rpow_neg hκ0.le, Real.rpow_one, mul_inv_cancel₀ hκ0.ne']
  have hHη : 128 * H ≤ c * η := by
    have h1 : 128 / (c * η) * H ≤ 1 := le_trans (by
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)) hKH
    rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at h1
  let Z : ℂ → ℂ → Prop := fun b z => ‖z‖ < 2 ∧ rayPart (fun t => c * t ^ 3) α β (b, z) = 0
  have hcrit (b z : ℂ) (hb : 0 < b.im) (hb1 : κ * (c * b.im ^ 3) ^ 3 ≤ M₂) (hz : Z b z) :
      ‖z‖ ≤ ε₂ * κ ^ (-(1 / 3) : ℝ) := by
    refine hK ((le_max_left _ _).trans hκ) h hb (le_of_not_gt fun h1 => ?_) hz.1 hz.2
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 3 ≠ 0)
    have h3 : M₂ ≤ M₂ ^ 3 := le_self_pow₀ hM₂0 (by norm_num)
    nlinarith
  have hend' (b z : ℂ) (hb : 1 / 2 ≤ b.im) (hb1 : b.im ≤ 1) (hz : Z b z) : ‖z‖ ≤ H :=
    hend (b, z) hb hb1 hz.1 hz.2
  have hfirst := first_pass hc hcc1 hκ0 hx1 hq1 hρ hρ1 hH hε₂0 hM₁1 (fun b z hz => hz.1) hend'
    (fun b z hb hb1 => hcrit b z hb (by linarith)) fun b hb hb1 hb2 => ?_
  · intro p hp hp1 hp3 hp4
    refine second_pass (Z := Z) hc hκ0 hx0 hx1 hq hq1 hρ hρ1 hH hε hη hM₁1 (fun b z hz => hz.1)
      hend' ?_ (by linarith) hM₂1 ?_ hfirst (fun b z hb hb1 hz => (hcrit b z hb hb1 hz).trans ?_)
      (fun b hb hb1 hb2 => ?_) hp hp1 ⟨hp3, hp4⟩
    · have h1 : 8 * H / c ≤ η / 16 := by
        rw [div_le_iff₀ hc]
        linarith
      linarith [min_le_right (ε / √M₂) (η / 64)]
    · exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (le_max_right _ _))
    · gcongr
      exact min_le_left _ _
    · obtain ⟨l, -, hl, h1⟩ := hstep2 h hb (by linarith) ((le_max_left _ _).trans hb2)
      exact ⟨l, hl, fun d hd h2 z hz => h1 d (Or.inr hd)
        (fun p hp hp2 hp0 => h2 p.1 hp p.2 ⟨hp2, hp0⟩) z hz.1 hz.2⟩
  · obtain ⟨l, -, hl, h1⟩ := hstep1 h hb (by linarith) ((le_max_left _ _).trans hb2)
    exact ⟨l, hl, fun d h2 z hz => h1 d (Or.inl le_rfl)
      (fun p hp hp2 hp0 => h2 p.1 hp p.2 ⟨hp2, hp0⟩) z hz.1 hz.2⟩

end SeibergWitten.FlatRay
