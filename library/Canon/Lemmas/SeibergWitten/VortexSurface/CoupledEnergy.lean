/-
Lower bounds for coupled equations from the energy of the coupling.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The energy of coupled equations

## Main result

* `SeibergWitten.VortexSurface.exists_le_of_inner`: **coupled equations bound their variables.**
-/

open scoped RealInnerProductSpace

namespace SeibergWitten.VortexSurface

/-- A quadratic inequality. -/
theorem mul_le_of_mul_sq_le {s A r E : ℝ} (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hE : 0 ≤ E) (h : s * E ^ 2 ≤ A * (r * (r + E))) : s * E ≤ (1 + 2 * A) * r := by
  have h1 : 0 ≤ A * r := by positivity
  have h2 := mul_le_of_le_one_left hE hs1
  rcases le_total E r with h3 | h3
  · linarith
  rcases hE.eq_or_lt with rfl | hE
  · linarith
  refine le_of_mul_le_mul_right ?_ hE
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hr) hA
  have h5 := mul_nonneg hr hE.le
  linarith

/-- The energy of coupled equations in terms of one number. -/
private theorem exists_le_of_energy_le {K : ℝ} (hK : 0 ≤ K) : ∃ ε > 0, ∀ K' ≥ 0, ∃ C, 0 ≤ C ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ {r E w z : ℝ}, 0 ≤ r → 0 ≤ E → 0 ≤ w → 0 ≤ z →
      s * E ^ 2 ≤ K' * (r * (r + E + w + z)) + ε * ((w + s * E) * (w + s * E + z)) →
      w ≤ K' * r + K * (s * E) → z ≤ K' * r + K * E → s * (E + w + z) ≤ C * r := by
  refine ⟨1 / (2 * ((K + 1) * (2 * K + 1)) + 1), by positivity, fun K' hK' => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 * ((K + 1) * (2 * K + 1)) + 1) := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 < ε := hε ▸ by positivity
  have hε1 : ε * (2 * ((K + 1) * (2 * K + 1)) + 1) = 1 := by
    rw [hε, one_div_mul_cancel (by positivity)]
  have hε2 : ε * ((K + 1) * (2 * K + 1)) ≤ 1 / 2 := by linarith
  have hε3 : ε ≤ 1 := by
    have : 0 ≤ ε * ((K + 1) * (2 * K + 1)) := by positivity
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = K' * (1 + 2 * K' + 2 * K) + (K' * (2 * K') + K' * (2 * K + 1) +
    (K + 1) * (2 * K')) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ by positivity
  refine ⟨2 * K' + (1 + 2 * K) * (1 + 4 * B), by positivity, fun s hs hs1 {r E w z} hr hE hw hz h h3
    h4 => ?_⟩
  have hsE : s * E ≤ E := mul_le_of_le_one_left hE hs1
  have hKs := mul_le_mul_of_nonneg_left hsE hK
  have h5 : K' * (r * (r + E + w + z)) ≤ K' * (1 + 2 * K' + 2 * K) * (r * (r + E)) := by
    have k1 : r + E + w + z ≤ (1 + 2 * K' + 2 * K) * (r + E) := by
      have := mul_nonneg hK hr
      have := mul_nonneg hK' hE
      linarith
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hr) hK'
    linarith
  have h6 : (w + s * E) * (w + s * E + z) ≤ (K' * (2 * K') + K' * (2 * K + 1) +
      (K + 1) * (2 * K')) * (r * (r + E)) + (K + 1) * (2 * K + 1) * (s * E ^ 2) := by
    have k1 : (w + s * E) * (w + s * E + z) ≤
        (K' * r + (K + 1) * (s * E)) * (2 * K' * r + (2 * K + 1) * E) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have k2 : r * (s * E) ≤ r * E := mul_le_mul_of_nonneg_left hsE hr
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ (K + 1) * (2 * K'))
    have k4 : 0 ≤ (K' * (2 * K')) * (r * E) := by positivity
    have k5 : 0 ≤ (K' * (2 * K + 1) + (K + 1) * (2 * K')) * (r * r) := by positivity
    linarith
  have h7 : s * E ^ 2 ≤ 2 * B * (r * (r + E)) := by
    have k1 := mul_le_mul_of_nonneg_left h6 hε0.le
    have k2 := mul_le_mul_of_nonneg_right hε2 (by positivity : 0 ≤ s * E ^ 2)
    have k3 := mul_le_mul_of_nonneg_right hε3 (by positivity : 0 ≤ (K' * (2 * K') +
      K' * (2 * K + 1) + (K + 1) * (2 * K')) * (r * (r + E)))
    rw [hB]
    linarith
  have h8 := mul_le_of_mul_sq_le hs1 (by positivity) hr hE h7
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 1 + 2 * K)
  have h10 : s * (E + w + z) ≤ (1 + 2 * K) * (s * E) + 2 * K' * r := by
    have k1 := mul_le_mul_of_nonneg_left h3 hs.le
    have k2 := mul_le_mul_of_nonneg_left h4 hs.le
    have k3 := mul_le_of_le_one_left (by positivity : 0 ≤ K' * r) hs1
    have k4 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity : 0 ≤ s * E) hs1) hK
    linarith
  linarith


/-- Coupled equations are bounded below by their energy, in terms of numbers. -/
private theorem exists_le_of_coupled {K : ℝ} (hK : 0 ≤ K) : ∃ ε > 0, ∀ K' ≥ 0, ∃ γ > 0, ∃ C, 0 ≤ C ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ {r n y a w d l l' : ℝ}, 0 ≤ r → 0 ≤ n → 0 ≤ y → 0 ≤ a → 0 ≤ w →
      0 ≤ d → 0 ≤ l' → d ≤ r + s * y → l' ≤ r + s * n → l ≤ r + s * n + K' * w →
      y ≤ K * (w + s * y) →
      s * (n ^ 2 + y ^ 2) ≤ r * (n + y) + (y * d / 4 + s / 8 * (y * n) + l' * d / 8 +
        ε * ((w + y + l') * (a + d)) + γ * ((w + l) * (a + d))) →
      w ≤ K' * r + K * (s * n) + γ * (w + l + s * a) → a ≤ K * n + ε * (a + d) →
        s * (n + y + w + a) ≤ C * r := by
  obtain ⟨ε₀, hε₀, h0⟩ := exists_le_of_energy_le (K := 2 * (K + 1)) (by positivity)
  obtain ⟨ε₁, hε₁, hε1, hε2⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ 8 * ε ≤ ε₀ :=
    ⟨min (1 / 4) (ε₀ / 8), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (ε₀ / 8)]⟩
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ε * (1 + K) = ε₁ :=
    ⟨ε₁ / (1 + K), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hε3 : ε ≤ ε₁ := by
    have := mul_nonneg hε.le hK
    linarith
  refine ⟨ε, hε, fun K' hK' => ?_⟩
  obtain ⟨γ, hγ, hγ1, hγ2⟩ : ∃ γ > 0, γ * (1 + K') ≤ ε₁ ∧ γ * (2 * K + 2) ≤ 1 / 4 := by
    refine ⟨min (ε₁ / (1 + K')) (1 / 4 / (2 * K + 2)), by positivity, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨C, hC, h0⟩ := h0 (2 * K' + 10) (by positivity)
  refine ⟨γ, hγ, C, hC, fun s hs hs1 {r n y a w d l l'} hr hn hy ha hw hd hl' h1 h2 h3 hyw h4 h5
    h6 => ?_⟩
  have hγε : γ ≤ ε₁ := by
    have := mul_nonneg hγ.le hK'
    linarith
  -- the variables
  have hsn : s * n ≤ n := mul_le_of_le_one_left hn hs1
  have hsy : s * y ≤ y := mul_le_of_le_one_left hy hs1
  have h7 : a ≤ 2 * r + 2 * (K + 1) * (n + y) := by
    have k1 := mul_le_mul_of_nonneg_right (hε3.trans hε1) (add_nonneg ha hd)
    have k2 := mul_nonneg hK hy
    have k3 := mul_nonneg hK hn
    linarith
  have hsa : s * a ≤ 2 * r + 2 * (K + 1) * (s * (n + y)) := by
    have k1 := mul_le_mul_of_nonneg_left h7 hs.le
    have k2 := mul_le_of_le_one_left hr hs1
    linarith
  have hKr := mul_nonneg hK' hr
  have hsE : 0 ≤ s * (n + y) := by positivity
  have hnE : s * n ≤ s * (n + y) := mul_le_mul_of_nonneg_left (by linarith) hs.le
  have hyE : s * y ≤ s * (n + y) := mul_le_mul_of_nonneg_left (by linarith) hs.le
  have h8 : w ≤ (2 * K' + 10) * r + 2 * (K + 1) * (s * (n + y)) := by
    have k1 := mul_le_mul_of_nonneg_right hγ1 hw
    have k2 := mul_le_mul_of_nonneg_left hsa hγ.le
    have k3 := mul_le_mul_of_nonneg_left h3 hγ.le
    have k4 := mul_le_mul_of_nonneg_right hε1 hw
    have k5 := mul_le_mul_of_nonneg_right hγ2 hsE
    have k6 := mul_le_mul_of_nonneg_right (hγε.trans hε1) hr
    have k7 := mul_le_mul_of_nonneg_right (hγε.trans hε1) (by positivity : 0 ≤ s * n)
    have k9 := mul_le_mul_of_nonneg_left hnE hK
    have k10 := mul_nonneg hK hsE
    linarith
  have h9 : s * (n + y) ^ 2 ≤ (2 * K' + 10) * (r * (r + (n + y) + w + a)) +
      ε₀ * ((w + s * (n + y)) * (w + s * (n + y) + a)) := by
    have k1 : y * d / 4 ≤ y * r / 4 + s * y ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left h1 hy
      linarith
    have k2 : s * (y * n) ≤ s * (n ^ 2 + y ^ 2) / 2 := by
      have := mul_nonneg hs.le (sq_nonneg (n - y))
      linarith
    have k3 : l' * d ≤ r * (r + n + y) + s * (n ^ 2 + y ^ 2) / 2 := by
      have j1 := mul_le_mul h2 h1 hd (by positivity)
      have j2 := mul_le_of_le_one_left (by positivity : 0 ≤ s * (y * n)) hs1
      have j3 := mul_le_mul_of_nonneg_left hsn hr
      have j4 := mul_le_mul_of_nonneg_left hsy hr
      linarith
    have k4 : a + d ≤ r + (w + s * (n + y) + a) := by linarith
    have k5 : ε * (w + y + l') ≤ ε₁ * (r + (w + s * (n + y))) := by
      have j1 : w + y + l' ≤ (1 + K) * (r + (w + s * (n + y))) := by
        have i1 := mul_nonneg hK hr
        have i2 := mul_le_mul_of_nonneg_left hyE hK
        linarith
      rw [← hεK, mul_assoc]
      exact mul_le_mul_of_nonneg_left j1 hε.le
    have k6 := mul_le_mul k5 k4 (add_nonneg ha hd) (by positivity)
    have k7 : γ * (w + l) ≤ ε₁ * (r + (w + s * (n + y))) := by
      have j1 := mul_le_mul_of_nonneg_left h3 hγ.le
      have j2 := mul_le_mul_of_nonneg_right hγ1 hw
      have j3 := mul_le_mul_of_nonneg_right hγε hr
      have j4 := mul_le_mul_of_nonneg_right hγε (by positivity : 0 ≤ s * n)
      have j5 := mul_nonneg hε₁.le (by positivity : 0 ≤ s * y)
      linarith
    have k8 := mul_le_mul k7 k4 (add_nonneg ha hd) (by positivity)
    have k10 : s * (n + y) ^ 2 ≤ 2 * (s * (n ^ 2 + y ^ 2)) := by
      have := mul_nonneg hs.le (sq_nonneg (n - y))
      linarith
    have k11 : 0 ≤ w + s * (n + y) := add_nonneg hw hsE
    have k12 : w + s * (n + y) ≤ w + (n + y) := by linarith
    generalize w + s * (n + y) = p at *
    have j1 := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hr k11)
    have j2 := mul_le_mul_of_nonneg_left k12 hr
    have j3 := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hr ha)
    have j4 := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hr hr)
    have j5 := mul_le_mul_of_nonneg_right hε2 (mul_nonneg k11 (add_nonneg k11 ha))
    have j6 : 0 ≤ r * r := mul_nonneg hr hr
    have j7 : 0 ≤ r * n := mul_nonneg hr hn
    have j8 : 0 ≤ r * y := mul_nonneg hr hy
    have j9 : 0 ≤ r * w := mul_nonneg hr hw
    have j10 : 0 ≤ r * a := mul_nonneg hr ha
    have j11 := mul_nonneg hK' (by linarith : 0 ≤ r * (r + (n + y) + w + a))
    have j12 := mul_nonneg hε₁.le (mul_nonneg k11 (add_nonneg k11 ha))
    have j13 : 0 ≤ s * n ^ 2 := by positivity
    linarith
  refine (le_of_eq ?_).trans (h0 s hs hs1 hr (add_nonneg hn hy) hw ha h9 h8 (h7.trans ?_))
  · ring
  · have := mul_nonneg hK' hr
    linarith

/-- Coupled equations are bounded below by their energy: the values `D` and `L` of two equations are
coupled by the terms `u` and `m`, with the strength `s`. On the right there may be a further term
`Q`. The sizes of the variables are `a` and `w`. -/
private theorem exists_le_of_energy {K : ℝ} (hK : 0 ≤ K) : ∃ ε > 0, ∀ K' ≥ 0, ∃ γ > 0, ∃ C, 0 ≤ C ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] {D u : E} {L m Q : F} {a w l : ℝ}, 0 ≤ a →
      0 ≤ w → 0 ≤ l → l ≤ ‖L + s • m + Q‖ + s * ‖m‖ → ‖Q‖ ≤ K' * w → ‖u‖ ≤ K * (w + s * ‖u‖) →
      |⟪L, m⟫ - ⟪D, u⟫| ≤ ‖u‖ * ‖D‖ / 4 + s / 8 * (‖u‖ * ‖m‖) + l * ‖D‖ / 8 +
        ε * ((w + ‖u‖ + l) * (a + ‖D‖)) + γ * ((w + ‖L‖) * (a + ‖D‖)) → -(γ * (w * a)) ≤ ⟪Q, m⟫ →
      w ≤ K' * ‖L + s • m + Q‖ + K * (s * ‖m‖) + γ * (w + ‖L‖ + s * a) →
      a ≤ K * ‖m‖ + ε * (a + ‖D‖) →
        s * (w + a) ≤ C * (‖D - s • u‖ + ‖L + s • m + Q‖) := by
  obtain ⟨ε, hε, h0⟩ := exists_le_of_coupled hK
  refine ⟨ε, hε, fun K' hK' => ?_⟩
  obtain ⟨γ, hγ, C, hC, h0⟩ := h0 K' hK'
  refine ⟨γ / 2, by positivity, C, hC, fun s hs hs1 {E F _ _ _ _ D u L m Q a w l} ha hw hl h1 h2 h3
    h4 h5 h6 h7 => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖D - s • u‖ + ‖L + s • m + Q‖ := ⟨_, rfl⟩
  have hr1 : ‖D - s • u‖ ≤ r := hr ▸ le_add_of_nonneg_right (norm_nonneg _)
  have hr2 : ‖L + s • m + Q‖ ≤ r := hr ▸ le_add_of_nonneg_left (norm_nonneg _)
  have k1 : ‖D‖ ≤ r + s * ‖u‖ := by
    have := norm_add_le (D - s • u) (s • u)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hs.le] at this
    linarith
  have k2 : ‖L‖ ≤ r + s * ‖m‖ + K' * w := by
    have := norm_sub_le (L + s • m + Q) (s • m + Q)
    rw [add_assoc, add_sub_cancel_right, ← add_assoc] at this
    have := norm_add_le (s • m) Q
    rw [norm_smul, Real.norm_of_nonneg hs.le] at this
    linarith
  have k3 : s * (‖m‖ ^ 2 + ‖u‖ ^ 2) ≤ r * (‖m‖ + ‖u‖) + |⟪L, m⟫ - ⟪D, u⟫| + γ / 2 * (w * a) := by
    have i1 := (abs_le.1 (abs_real_inner_le_norm (L + s • m + Q) m)).2
    have i2 := (abs_le.1 (abs_real_inner_le_norm (D - s • u) u)).1
    have i3 := mul_le_mul_of_nonneg_right hr1 (norm_nonneg u)
    have i4 := mul_le_mul_of_nonneg_right hr2 (norm_nonneg m)
    have i5 := neg_abs_le (⟪L, m⟫ - ⟪D, u⟫)
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at i1
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at i2
    linarith
  have k4 : γ / 2 * (w * a) ≤ γ / 2 * ((w + ‖L‖) * (a + ‖D‖)) := by
    have := norm_nonneg L
    have := norm_nonneg D
    gcongr <;> linarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr1
  have k5 := h0 s hs hs1 hr0 (norm_nonneg m) (norm_nonneg u) ha hw (norm_nonneg D) hl k1
    (h1.trans (by linarith)) k2 h3 (k3.trans (by linarith)) ?_ h7
  · rw [← hr]
    have := mul_nonneg hs.le (norm_nonneg m)
    have := mul_nonneg hs.le (norm_nonneg u)
    linarith
  · have i1 := mul_le_mul_of_nonneg_left hr2 hK'
    have i2 : 0 ≤ γ / 2 * (w + ‖L‖ + s * a) := by positivity
    linarith

/-- **Coupled equations are bounded below by their energy**: the values `δ` and `L` of two equations
are coupled by the terms `y` and `n`, with the strength `s`, which is one unless `t` is zero. There
may be a further term `x • q`. If the products of the values with the coupling terms are nearly
equal, then the coupled equations bound the variables, whose sizes are `a` and `v`. -/
theorem exists_le_of_inner {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ K' ≥ 0, ∃ γ > 0, ∃ C, 0 ≤ C ∧
    ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] {δ y : E} {L n q : F} {s t a v v₀ l x : ℝ}, 0 < s → s ≤ 1 → t ≤ 1 →
      t = 0 ∨ s = 1 → 0 ≤ a → 0 ≤ v → v₀ ≤ v → ‖q‖ ≤ K' → a ≤ K * ‖n‖ + ε * (a + ‖δ‖) →
      (t = 0 → ‖y‖ ≤ K * v) →
      |⟪L, n⟫ - ⟪δ, y⟫| ≤ ‖y‖ * ‖δ‖ / 4 + t / 8 * (‖y‖ * ‖n‖) + l * ‖δ‖ / 8 +
        ε * ((v₀ + ‖y‖ + l) * (a + ‖δ‖)) + γ * ((v + ‖L‖) * (a + ‖δ‖)) →
      l ≤ ‖L + x • q‖ + γ * |x| → -(γ * (|x| * a)) ≤ x * ⟪q, n⟫ →
      v + |x| ≤ K' * ‖L + s • n + x • q‖ + K * (s * ‖n‖) + γ * (v + ‖L‖ + s * a) →
        s * (a + v + |x|) ≤ C * (‖δ - s • y‖ + ‖L + s • n + x • q‖) := by
  obtain ⟨ε₀, hε₀, h0⟩ := exists_le_of_energy (zero_le_one.trans hK)
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ 1 :=
    ⟨min ε₀ 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε, hε, fun K' hK' => ?_⟩
  obtain ⟨γ₀, hγ₀, C, hC, h0⟩ := h0 K' hK'
  obtain ⟨γ, hγ, hγγ⟩ : ∃ γ > 0, 3 * γ = γ₀ := ⟨γ₀ / 3, by positivity, by ring⟩
  refine ⟨γ, hγ, C, hC, fun {E F _ _ _ _ δ y L n q s t a v v₀ l x} hs hs1 ht1 hts ha hv hv₀ hq h1
    h2 h3 h4 h5 h6 => ?_⟩
  have hx := abs_nonneg x
  have hn := norm_nonneg n
  have hy := norm_nonneg y
  have hδ := norm_nonneg δ
  have hL := norm_nonneg L
  have hR := norm_nonneg (L + s • n + x • q)
  have hsn : 0 ≤ s * ‖n‖ := by positivity
  have hsa : 0 ≤ s * a := by positivity
  have e1 : ‖L + x • q‖ ≤ ‖L + s • n + x • q‖ + s * ‖n‖ := by
    have := norm_sub_le (L + s • n + x • q) (s • n)
    rwa [norm_smul, Real.norm_of_nonneg hs.le,
      show L + s • n + x • q - s • n = L + x • q by abel] at this
  have e2 : ‖y‖ ≤ K * (v + |x| + s * ‖y‖) := by
    rcases hts with h7 | h7
    · refine (h2 h7).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have : 0 ≤ s * ‖y‖ := by positivity
      linarith
    · rw [h7, one_mul]
      refine le_trans (by linarith) (le_mul_of_one_le_left (by positivity) hK)
  have e3 : t / 8 * (‖y‖ * ‖n‖) ≤ s / 8 * (‖y‖ * ‖n‖) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases hts with h7 | h7 <;> linarith
  obtain ⟨l', hl'⟩ : ∃ l', l' = ‖L + s • n + x • q‖ + s * ‖n‖ := ⟨_, rfl⟩
  have hl'0 : 0 ≤ l' := hl' ▸ by positivity
  have e4 : l ≤ l' + γ * |x| := by linarith
  have e5 := mul_le_mul_of_nonneg_right e4 hδ
  have e6 := mul_le_mul_of_nonneg_right e4 (add_nonneg ha hδ)
  have e7 := h0 s hs hs1 (D := δ) (u := y) (L := L) (m := n) (Q := x • q) (a := a) (w := v + |x|)
    (l := l') ha (by positivity) hl'0 hl'.le ?_ e2 ?_ ?_ ?_ ?_
  · linarith
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hq (by linarith) hx hK'
  · refine h3.trans ?_
    have i1 := mul_le_mul_of_nonneg_right hε1
      (by positivity : 0 ≤ (v + |x| + ‖y‖ + l') * (a + ‖δ‖))
    have i2 : ε * ((v₀ + ‖y‖ + l) * (a + ‖δ‖)) ≤
        ε * ((v + |x| + ‖y‖ + l') * (a + ‖δ‖)) + 1 * (γ * |x| * (a + ‖δ‖)) := by
      refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (v + |x| + ‖y‖ + l') * (a + ‖δ‖) +
        γ * |x| * (a + ‖δ‖)) hε.le).trans ?_
      · have := mul_le_mul_of_nonneg_right hv₀ (add_nonneg ha hδ)
        have : 0 ≤ |x| * (a + ‖δ‖) := by positivity
        linarith
      · rw [mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hε2 (by positivity)) _
    have i3 : 0 ≤ γ * (|x| * a) := by positivity
    have i4 : 0 ≤ γ * (|x| * ‖δ‖) := by positivity
    have i5 : 0 ≤ γ * ((v + ‖L‖) * (a + ‖δ‖)) := by positivity
    rw [← hγγ]
    linarith
  · rw [real_inner_smul_left]
    refine le_trans (neg_le_neg ?_) h5
    rw [← hγγ]
    have i1 : 0 ≤ γ * (v * a) := by positivity
    have i2 : 0 ≤ γ * (|x| * a) := by positivity
    linarith
  · refine h6.trans (add_le_add_right ?_ _)
    rw [← hγγ]
    have i1 : 0 ≤ γ * (v + ‖L‖ + s * a) := by positivity
    have i2 : 0 ≤ γ * |x| := by positivity
    linarith
  · refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right hε1 (by positivity)) _)

end SeibergWitten.VortexSurface
