/-
Lower bounds for two equations that are coupled.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Coupled equations

Let `ℓ` and `δ` be the values of two linear equations at `V` and `a`. We add multiples `κ` of terms
`n` and `-y` that depend on `a` and on `V`. Test vectors `n₂` and `y₂` see the sizes of these terms,
and the products `⟪ℓ, n₂⟫` and `⟪y₂, δ⟫` are nearly equal. The coupled equations are then bounded
below, if the size of `V` and of `a` is seen by their own equations and by these terms.

## Main results

* `SeibergWitten.VortexSurface.exists_coupled_le`
* `SeibergWitten.VortexSurface.exists_coupled_add_le`: with further terms in both equations.
-/

open scoped RealInnerProductSpace

namespace SeibergWitten.VortexSurface

/-- A quadratic inequality. -/
private theorem mul_le_of_sq_le {κ A r S : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hS : 0 ≤ S)
    (h : κ * S ^ 2 ≤ A * (r * (r + S))) : κ * S ≤ (κ + 2 * A) * r := by
  have h1 : 0 ≤ A * r := by positivity
  have h2 : 0 ≤ κ * r := by positivity
  rcases le_total S r with h3 | h3
  · linarith [mul_le_mul_of_nonneg_left h3 hκ.le]
  · rcases hS.eq_or_lt with rfl | hS
    · linarith
    have h4 := mul_le_mul_of_nonneg_left h3 h1
    have h5 : κ * S ≤ 2 * (A * r) := by
      refine le_of_mul_le_mul_right ?_ hS
      linarith
    linarith

/-- The products of two sizes. -/
private theorem mul_le_of_sizes {a b c d r S p z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hS : 0 ≤ S) (hz0 : 0 ≤ z) (hp : p ≤ a * r + b * S)
    (hz : z ≤ c * r + d * S) :
    p * z ≤ b * d * S ^ 2 + (a * c + a * d + b * c) * (r * (r + S)) := by
  have h1 : p * z ≤ (a * r + b * S) * (c * r + d * S) := mul_le_mul hp hz hz0 (by positivity)
  have h2 : 0 ≤ (a * d + b * c) * r ^ 2 := by positivity
  have h3 : 0 ≤ a * c * (r * S) := by positivity
  linarith

/-- The inequality for the norms. -/
private theorem exists_le_of_norms {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > 0, ∀ M K, 0 < M → 0 ≤ K → ∃ ε > 0, ∀ K' κ, 0 ≤ K' → 0 < κ → κ ≤ M → ∃ C, 0 ≤ C ∧
      ∀ {X Y v l α d x x' c q r : ℝ}, 0 ≤ X → 0 ≤ Y → 0 ≤ v → 0 ≤ l → 0 ≤ α → 0 ≤ d → 0 ≤ r →
      16 * c ≤ κ → κ * (X ^ 2 + Y ^ 2) ≤ 2 * K' * (r * (v + l + (α + d))) +
        ε * (3 * ((v + l) * (α + d)) + κ * (α + d) ^ 2) + q + x * X + x' * Y →
      v ≤ K' * r + K * (κ * X + x) + ε * (v + l) → l ≤ r + κ * X + x → x ≤ c * Y + ε * (v + l) →
      α ≤ N * X + ε₁ * (α + d) → d ≤ r + κ * Y + x' → x' ≤ c * X + ε * (κ * (α + d)) →
      (κ ≤ 16 * (B * N) → q ≤ ε₁ * (l * (α + d)) + ε * ((v + l) * (α + d))) →
      q ≤ Y * (d / 4 + B * α) → v + l + (α + d) ≤ C * r := by
  have key {D t : ℝ} (hD : 0 < D) (h : t ≤ D) : D⁻¹ * t ≤ 1 := by
    rwa [inv_mul_le_iff₀ hD, mul_one]
  obtain ⟨ε₁, hε₁, a1, a2, a3⟩ : ∃ ε₁ > 0, ε₁ * 4 ≤ 1 ∧ ε₁ * (32 * B) ≤ 1 ∧
      ε₁ * (64 * (N + 16 * (B * N))) ≤ 1 := by
    have h1 : 0 ≤ 64 * (N + 16 * (B * N)) := by positivity
    refine ⟨(4 + 32 * B + 64 * (N + 16 * (B * N)))⁻¹, by positivity,
      key (by positivity) ?_, key (by positivity) ?_, key (by positivity) ?_⟩ <;> linarith
  refine ⟨ε₁, hε₁, fun M K hM hK => ?_⟩
  obtain ⟨ε, hε, b1, b2⟩ : ∃ ε > 0, ε * (32 * (K + 2)) ≤ 1 ∧
      ε * (16 * (16 * (K + 1) * (N + M) + 4 * (N + M) ^ 2)) ≤ 1 := by
    have h1 : 0 ≤ 16 * (16 * (K + 1) * (N + M) + 4 * (N + M) ^ 2) := by positivity
    refine ⟨(32 * (K + 2) + 16 * (16 * (K + 1) * (N + M) + 4 * (N + M) ^ 2))⁻¹, by positivity,
      key (by positivity) ?_, key (by positivity) ?_⟩ <;> linarith
  refine ⟨ε, hε, fun K' κ hK' hκ hκM => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * (K' + 1) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (N + κ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (K + 1) * κ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ by positivity
  have hR0 : 0 ≤ R := hR ▸ by positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * (P * 2 + P * Q + R * 2) + κ * (2 * 2 + 2 * Q + Q * 2) +
    ((P + 1) * 2 + (P + 1) * Q + 2 * κ * 2) + 2 * K' * (P + R + 2 + Q) + P + 5 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ by positivity
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 ≤ D ∧ κ * D = 2 * (8 * G) :=
    ⟨2 * (8 * G) / κ, by positivity, by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hκ.ne']⟩
  refine ⟨P + 2 + (R + Q) * (1 + D), by positivity,
    fun {X Y v l α d x x' c q r} hX hY hv hl hα hd hr hcκ h1 h2 h3 h4 h5 h6 h4' h7 h8 => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = v + l := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = α + d := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ add_nonneg hv hl
  have hz0 : 0 ≤ z := hz ▸ add_nonneg hα hd
  rw [← hw, ← hz] at h1 ⊢
  rw [← hw] at h2 h4 h7
  rw [← hz] at h5 h4' h7
  have hS : 0 ≤ X + Y := add_nonneg hX hY
  obtain ⟨S, hS'⟩ : ∃ S, S = X + Y := ⟨_, rfl⟩
  have h9 : c * Y ≤ κ / 16 * Y := mul_le_mul_of_nonneg_right (by linarith) hY
  have h9' : c * X ≤ κ / 16 * X := mul_le_mul_of_nonneg_right (by linarith) hX
  have hεκ : ε * ((N + κ) * 256) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) b2
    have k1 : 0 ≤ K * (N + M) := by positivity
    linarith [sq_nonneg (N + M)]
  have h10 : w ≤ P * r + R * S := by
    have k1 : w ≤ (K' + 1) * r + (K + 1) * (κ * X + x) + ε * w := by linarith
    have k2 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_left h9 _)) (by linarith : 0 ≤ K + 1)
    have k3 := mul_le_mul_of_nonneg_right b1 hw0
    have k4 : 0 ≤ (K + 1) * (κ * Y) := by positivity
    have k5 : 0 ≤ (K + 1) * (κ * X) := by positivity
    have k6 : 0 ≤ (K' + 1) * r := by positivity
    rw [hP, hR, hS']
    linarith
  have h11 : z ≤ 2 * r + Q * S := by
    have k1 := mul_le_mul_of_nonneg_right a1 hz0
    have k2 : 0 ≤ N * Y := mul_nonneg hN hY
    have k3 : 0 ≤ κ * X := mul_nonneg hκ.le hX
    have k4 : 0 ≤ κ * Y := mul_nonneg hκ.le hY
    have k5 : 0 ≤ N * X := mul_nonneg hN hX
    have k6 := mul_le_mul_of_nonneg_right hεκ hz0
    have k7 : 0 ≤ ε * N * z := by positivity
    rw [hQ, hS']
    linarith
  rw [← hS'] at hS
  have hT : 0 ≤ r * (r + S) := by positivity
  have hE : 0 ≤ κ * (X ^ 2 + Y ^ 2) := by positivity
  have hSE : κ * S ^ 2 ≤ 2 * (κ * (X ^ 2 + Y ^ 2)) := by
    have k1 := mul_le_mul_of_nonneg_left (add_sq_le (a := X) (b := Y)) hκ.le
    rw [hS']
    linarith
  have hε1 : ε ≤ 1 := by linarith [mul_nonneg hε.le hK]
  have hεR : ε * R * 16 ≤ κ := by
    have k1 := mul_le_mul_of_nonneg_right b1 hκ.le
    have k2 : 0 ≤ ε * κ := by positivity
    rw [hR]
    linarith
  have h12 : l ≤ (P + 1) * r + 2 * κ * S := by
    have k1 := mul_le_mul_of_nonneg_left h10 hε.le
    have k2 := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hP0 hr)
    have k3 := mul_le_mul_of_nonneg_right hεR hS
    have k4 : κ * S = κ * X + κ * Y := by rw [hS', mul_add]
    have k5 : 0 ≤ κ * X := by positivity
    have k6 : 0 ≤ κ * Y := by positivity
    linarith
  have h13 := mul_le_of_sizes hP0 hR0 zero_le_two hQ0 hr hS hz0 h10 h11
  have h14 := mul_le_of_sizes zero_le_two hQ0 zero_le_two hQ0 hr hS hz0 h11 h11
  have h15 := mul_le_of_sizes (by positivity) (by positivity) zero_le_two hQ0 hr hS hz0 h12 h11
  -- the product with the further term
  have h16 : x * X ≤ 5 / 32 * (κ * (X ^ 2 + Y ^ 2)) + P * (r * (r + S)) := by
    have k1 := mul_le_mul_of_nonneg_right (h4.trans (add_le_add_left h9 _)) hX
    have k2 : κ * (2 * (Y * X)) ≤ κ * (X ^ 2 + Y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (X - Y)]) hκ.le
    have k3 : ε * w * X ≤ ε * (P * r + R * S) * S := by
      gcongr
      linarith
    have k4 := mul_le_mul_of_nonneg_right hεR (sq_nonneg S)
    have k5 := mul_le_mul_of_nonneg_right hε1 (by positivity : 0 ≤ P * r * S)
    have k6 : 0 ≤ P * r ^ 2 := by positivity
    linarith
  have h16' : x' * Y ≤ 3 / 64 * (κ * (X ^ 2 + Y ^ 2)) + r * (r + S) := by
    have k1 := mul_le_mul_of_nonneg_right (h4'.trans (add_le_add_left h9' _)) hY
    have k2 : κ * (2 * (X * Y)) ≤ κ * (X ^ 2 + Y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (X - Y)]) hκ.le
    have k3 : ε * (κ * z) * Y ≤ ε * (κ * (2 * r + Q * S)) * S := by
      gcongr
      linarith
    have k4 := mul_le_mul_of_nonneg_right hεκ (by positivity : 0 ≤ κ * S ^ 2)
    have k5 := mul_le_mul_of_nonneg_right hεκ (by positivity : 0 ≤ r * S)
    have k6 : 0 ≤ r ^ 2 := by positivity
    have k7 : 0 ≤ ε * N * (r * S) := by positivity
    rw [hQ] at k3
    linarith
  -- the errors of the products
  have h17 : ε * (4 * (w * z) + κ * z ^ 2) ≤ 1 / 8 * (κ * (X ^ 2 + Y ^ 2)) +
      (4 * (P * 2 + P * Q + R * 2) + κ * (2 * 2 + 2 * Q + Q * 2)) * (r * (r + S)) := by
    have k1 : ε * (16 * (16 * (K + 1) * (N + κ) + 4 * (N + κ) ^ 2)) ≤ 1 := by
      refine le_trans ?_ b2
      gcongr
    have k2 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ κ * S ^ 2)
    have k3 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h13 zero_le_four)
      (mul_le_mul_of_nonneg_left h14 hκ.le)) hε.le
    have k4 := mul_le_mul_of_nonneg_right hε1
      (by positivity : 0 ≤ (4 * (P * 2 + P * Q + R * 2) + κ * (2 * 2 + 2 * Q + Q * 2)) *
        (r * (r + S)))
    have k5 : 4 * (R * Q) + κ * (Q * Q) =
      κ * (16 * (K + 1) * (N + κ) + 4 * (N + κ) ^ 2) := by rw [hR, hQ]; ring
    have k6 := congrArg (fun t => ε * t * S ^ 2) k5
    linarith
  have hwz : 0 ≤ ε * (w * z) := by positivity
  have h18 : ε * (3 * (w * z) + κ * z ^ 2) + q ≤ 33 / 64 * (κ * (X ^ 2 + Y ^ 2)) +
      (4 * (P * 2 + P * Q + R * 2) + κ * (2 * 2 + 2 * Q + Q * 2) +
        ((P + 1) * 2 + (P + 1) * Q + 2 * κ * 2) + 2) * (r * (r + S)) := by
    have k0 : 0 ≤ ((P + 1) * 2 + (P + 1) * Q + 2 * κ * 2) * (r * (r + S)) := by positivity
    rcases le_total κ (16 * (B * N)) with h | h
    · have k1 : ε₁ * (64 * (N + κ)) ≤ 1 := by
        refine le_trans ?_ a3
        gcongr
      have k2 := mul_le_mul_of_nonneg_left h15 hε₁.le
      have k3 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ κ * S ^ 2)
      have k4 := mul_le_mul_of_nonneg_right (by linarith : ε₁ ≤ 1) k0
      rw [hQ] at k2 k4 h17 ⊢
      linarith [h7 h]
    · have k1 : α ≤ 2 * (N * X) + 2 * (ε₁ * d) := by
        have k8 := mul_le_mul_of_nonneg_right a1 hα
        rw [hz] at h5
        have k9 : 0 ≤ ε₁ * d := mul_nonneg hε₁.le hd
        have k10 : 0 ≤ N * X := mul_nonneg hN hX
        linarith
      have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hB) hY
      have k3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a2 hd) hY
      have k4 := mul_le_mul_of_nonneg_right h6 hY
      have k5 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X ^ 2 + Y ^ 2)
      have k6 : B * N * (2 * (X * Y)) ≤ B * N * (X ^ 2 + Y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (X - Y)]) (mul_nonneg hB hN)
      have k7 : 0 ≤ κ * X ^ 2 := by positivity
      have k8 : r * Y ≤ r * (r + S) := by
        gcongr
        linarith
      linarith
  have h19 : 2 * K' * (r * (w + z)) ≤ 2 * K' * (P + R + 2 + Q) * (r * (r + S)) := by
    have k1 : r * (w + z) ≤ r * ((P + R + 2 + Q) * (r + S)) := by
      gcongr
      have k2 : 0 ≤ P * S := by positivity
      have k3 : 0 ≤ R * r := by positivity
      have k4 : 0 ≤ Q * r := by positivity
      linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * K')
    linarith
  have h20 : κ * S ^ 2 ≤ 8 * G * (r * (r + S)) := by
    have k1 : 0 ≤ G * (r * (r + S)) := by positivity
    have k2 := congrArg (· * (r * (r + S))) hG
    linarith
  have h21 := mul_le_of_sq_le hκ (by positivity) hr hS h20
  have h22 : S ≤ (1 + D) * r := by
    refine le_of_mul_le_mul_left (h21.trans_eq ?_) hκ
    rw [← hD]
    ring
  have h23 := mul_le_mul_of_nonneg_left h22 (add_nonneg hR0 hQ0)
  linarith

/-- **Coupled equations are bounded below**, also with further terms `x` and `x'` in both equations:
the bounds `N` and `B` come first, then a bound `ε₁` of the errors in the second equation, then the
largest factor `M` of the coupling and the bound `K`, and then a bound `ε` of all other errors. -/
theorem exists_coupled_add_le {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > 0, ∀ M K : ℝ, 0 < M → 0 ≤ K → ∃ ε > 0, ∀ K' κ : ℝ, 0 < κ → κ ≤ M → ∃ C, 0 ≤ C ∧
      ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] {V ℓ n n₂ x : H} {a δ b y y₂ x' : H'} {c : ℝ}, 16 * c ≤ κ →
      let r := ‖ℓ + κ • n + x‖ + ‖δ - κ • y + x'‖
      let w := ‖V‖ + ‖ℓ‖
      let z := ‖a‖ + ‖δ‖
      ‖n‖ ^ 2 ≤ ⟪n, n₂⟫ + ε * z ^ 2 → ‖y‖ ^ 2 ≤ ⟪y, y₂⟫ →
      |⟪x, n₂⟫| ≤ ‖x‖ * ‖n‖ + ε * (w * z) → |⟪x', y₂⟫| ≤ ‖x'‖ * ‖y‖ + ε * (w * z) →
      ‖n₂‖ ≤ K' * z → ‖y₂‖ ≤ K' * w →
      |⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫| ≤ ε * (w * z) + K' * (r * w) →
      ‖V‖ ≤ K' * r + K * (κ * ‖n‖ + ‖x‖) + ε * w → ‖x‖ ≤ c * ‖y‖ + ε * w →
      ‖a‖ ≤ N * ‖n‖ + ε₁ * z → ‖x'‖ ≤ c * ‖n‖ + ε * (κ * z) →
      (κ ≤ 16 * (B * N) → |⟪y₂, b⟫| ≤ ε₁ * (‖ℓ‖ * z) + ε * (w * z)) →
      |⟪y₂, b⟫| ≤ ‖y‖ * (‖δ‖ / 4 + B * ‖a‖) → w + z ≤ C * r := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_le_of_norms hN hB
  refine ⟨ε₁, hε₁, fun M K hM hK => ?_⟩
  obtain ⟨ε, hε, h2⟩ := h1 M K hM hK
  refine ⟨ε, hε, fun K' κ hκ hκM => ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 |K'| κ (abs_nonneg K') hκ hκM
  refine ⟨C, hC, fun {H H'} _ _ _ _ {V ℓ n n₂ x a δ b y y₂ x' c} hcκ => ?_⟩
  intro r w z e1 e2 e3 e3' e4 e5 e6 e7 e8 e9 e9' e10 e11
  have hr : 0 ≤ r := by positivity
  have hw : 0 ≤ w := by positivity
  have hz : 0 ≤ z := by positivity
  refine h3 (norm_nonneg n) (norm_nonneg y) (norm_nonneg V) (norm_nonneg ℓ) (norm_nonneg a)
    (norm_nonneg δ) hr hcκ (q := |⟪y₂, b⟫|) (x := ‖x‖) (x' := ‖x'‖) ?_ ?_ ?_ e8 e9 ?_ e9' e10 e11
  · have k1 : κ * (⟪n, n₂⟫ + ⟪y, y₂⟫) = ⟪ℓ + κ • n + x, n₂⟫ - ⟪δ - κ • y + x', y₂⟫ - ⟪x, n₂⟫ +
        ⟪x', y₂⟫ - (⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫) - ⟪y₂, b⟫ := by
      rw [inner_add_left, inner_add_left, inner_add_left, inner_sub_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_comm δ y₂]
      ring
    have k2 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hκ.le
    have k3 := real_inner_le_norm (ℓ + κ • n + x) n₂
    have k4 := neg_le_of_abs_le (abs_real_inner_le_norm (δ - κ • y + x') y₂)
    have k5 : ‖ℓ + κ • n + x‖ * ‖n₂‖ ≤ r * (|K'| * z) := by
      gcongr
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact e4.trans (mul_le_mul_of_nonneg_right (le_abs_self K') hz)
    have k6 : ‖δ - κ • y + x'‖ * ‖y₂‖ ≤ r * (|K'| * w) := by
      gcongr
      · exact le_add_of_nonneg_left (norm_nonneg _)
      · exact e5.trans (mul_le_mul_of_nonneg_right (le_abs_self K') hw)
    have k7 := mul_le_mul_of_nonneg_right (le_abs_self K') (mul_nonneg hr hw)
    have k8 : 0 ≤ |K'| * (r * z) := by positivity
    linarith [neg_le_of_abs_le e6, neg_abs_le ⟪y₂, b⟫, neg_le_of_abs_le e3, le_of_abs_le e3']
  · exact e7.trans (by gcongr; exact le_abs_self K')
  · have k1 : ℓ = (ℓ + κ • n + x) - κ • n - x := by abel
    have k2 := (norm_sub_le (ℓ + κ • n + x - κ • n) x).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [← k1, norm_smul, Real.norm_of_nonneg hκ.le] at k2
    linarith [norm_nonneg (δ - κ • y + x')]
  · have k1 : δ = (δ - κ • y + x') + κ • y - x' := by abel
    have k2 := (norm_sub_le (δ - κ • y + x' + κ • y) x').trans
      (add_le_add_left (norm_add_le _ _) _)
    rw [← k1, norm_smul, Real.norm_of_nonneg hκ.le] at k2
    linarith [norm_nonneg (ℓ + κ • n + x)]

/-- **Coupled equations are bounded below**: the bounds `N` and `B` come first, then a bound `ε₁` of
the errors in the second equation, then the largest factor `M` of the coupling and the bound `K`,
and then a bound `ε` of all other errors. -/
theorem exists_coupled_le {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > 0, ∀ M K : ℝ, 0 < M → 0 ≤ K → ∃ ε > 0, ∀ K' κ : ℝ, 0 < κ → κ ≤ M → ∃ C, 0 ≤ C ∧
      ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] {V ℓ n n₂ x : H} {a δ b y y₂ : H'} {c : ℝ}, 16 * c ≤ κ →
      let r := ‖ℓ + κ • n + x‖ + ‖δ - κ • y‖
      let w := ‖V‖ + ‖ℓ‖
      let z := ‖a‖ + ‖δ‖
      ‖n‖ ^ 2 ≤ ⟪n, n₂⟫ + ε * z ^ 2 → ‖y‖ ^ 2 ≤ ⟪y, y₂⟫ →
      |⟪x, n₂⟫| ≤ ‖x‖ * ‖n‖ + ε * (w * z) → ‖n₂‖ ≤ K' * z → ‖y₂‖ ≤ K' * w →
      |⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫| ≤ ε * (w * z) + K' * (r * w) →
      ‖V‖ ≤ K' * r + K * (κ * ‖n‖ + ‖x‖) + ε * w → ‖x‖ ≤ c * ‖y‖ + ε * w →
      ‖a‖ ≤ N * ‖n‖ + ε₁ * z →
      (κ ≤ 16 * (B * N) → |⟪y₂, b⟫| ≤ ε₁ * (‖ℓ‖ * z) + ε * (w * z)) →
      |⟪y₂, b⟫| ≤ ‖y‖ * (‖δ‖ / 4 + B * ‖a‖) → w + z ≤ C * r := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_coupled_add_le hN hB
  refine ⟨ε₁, hε₁, fun M K hM hK => ?_⟩
  obtain ⟨ε, hε, h2⟩ := h1 M K hM hK
  refine ⟨ε, hε, fun K' κ hκ hκM => ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 K' κ hκ hκM
  refine ⟨C, hC, fun {H H'} _ _ _ _ {V ℓ n n₂ x a δ b y y₂ c} hcκ => ?_⟩
  intro r w z e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hc : 16 * max c 0 ≤ κ := by
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    simp [hcκ, hκ.le]
  have h4 := h3 (V := V) (ℓ := ℓ) (n := n) (n₂ := n₂) (x := x) (a := a) (δ := δ) (b := b) (y := y)
    (y₂ := y₂) (x' := 0) hc
  rw [add_zero] at h4
  refine h4 e1 e2 e3 ?_ e4 e5 e6 e7 ?_ e9 ?_ e10 e11
  · rw [inner_zero_left, abs_zero, norm_zero, zero_mul, zero_add]
    positivity
  · exact e8.trans (by gcongr; exact le_max_left _ _)
  · rw [norm_zero]
    positivity

end SeibergWitten.VortexSurface
