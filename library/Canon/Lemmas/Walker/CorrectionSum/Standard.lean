/-
Sums over the characters of the slopes (1, 0), (0, 1) and (1, 1) on one handle.
-/
import Canon.Lemmas.Walker.CorrectionSum.Handle

/-!
# Sums over the characters of the standard slopes

Keep the first handlebody of a Heegaard splitting and the slopes on all handles but one, and let the
slope on this handle be `(1, 0)`, `(0, 1)` or `(1, 1)`.  The characters of the closed manifold with
the slope `(1, 1)` move to those with the slopes `(1, 0)` and `(0, 1)`, if these are multiplied by
characters whose squares are trivial.  This file compares sums over the three sets of characters.

## Main results

* `ComparisonTheorems.Walker.finsum_slopeCharacters_add_of_mul_pos`: the sums for the slopes `σ`, `τ` and
  `σ + τ`.
* `ComparisonTheorems.Walker.exists_finsum_slopeCharacters_eq`: the sums for the slopes `(1, 0)`, `(0, 1)`
  and `(1, 1)`.
-/

open Casson.IsCassonOrientation Function Set
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ} {j : Fin g}

/-! ### Opposite slopes -/

/-- The determinant for the opposite slope on one handle. -/
theorem slopeDet_update_neg (c : ℤ × ℤ) :
    slopeDet u (update s j (-c)) = -slopeDet u (update s j c) := by
  simpa [slopeDet] using det_slopeMatrix_update (α := classMatrix (evenTerms u))
    (β := classMatrix (oddTerms u)) (s := s) j (-1) 0 c c

/-- The value of a character on a curve of the opposite slope. -/
theorem slopeValue_neg (i : Fin g) (c : ℤ × ℤ) (χ : FreeGroup (Fin (2 * g)) →* Circle) :
    slopeValue i (-c) χ = (slopeValue i c χ)⁻¹ := by
  simp [slopeValue_apply, mul_comm]

/-- The conditions for the characters with the slope `c` on the handle `j`. -/
theorem mem_slopeCharacters_update {c : ℤ × ℤ} {χ : FreeGroup (Fin (2 * g)) →* Circle} :
    χ ∈ slopeCharacters u (update s j c) ↔ χ ∈ handleCharacters u s j ∧ slopeValue j c χ = 1 := by
  simp [slopeCharacters_update, and_comm]

/-- Opposite slopes have the same characters. -/
theorem slopeCharacters_update_neg (c : ℤ × ℤ) :
    slopeCharacters u (update s j (-c)) = slopeCharacters u (update s j c) := by
  ext χ
  simp [mem_slopeCharacters_update, slopeValue_neg]

/-! ### Moved characters -/

/-- Half a turn in either direction leads to the point opposite to `1`. -/
theorem exp_of_abs_eq_half {c : ℝ} (hc : |c| = 1 / 2) : Circle.exp (2 * π * c) = -1 := by
  rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl
  · rw [← turn_neg_one, exp_turn]
  · rw [mul_neg, Circle.exp_neg, ← turn_neg_one, exp_turn, inv_neg, inv_one]

variable {σ τ : ℤ × ℤ} {χ ε : FreeGroup (Fin (2 * g)) →* Circle} {θ c : ℝ}

/-- A character of slope `σ + τ` moved to the slope `τ`. -/
theorem mul_character_mem_slopeCharacters (hχ : χ ∈ slopeCharacters u (update s j (σ + τ)))
    (h : turn (slopeValue j σ χ) = θ * slopeDet u (update s j τ)) :
    χ * character (θ • handleLine u s j) ∈ slopeCharacters u (update s j τ) := by
  rw [mem_slopeCharacters_update] at hχ ⊢
  have h1 := slopeValue_handleLine (u := u) (s := s) (j := j) τ θ j
  rw [update_self, if_pos rfl, mul_comm _ θ, ← h, exp_turn] at h1
  exact ⟨mul_mem hχ.1 (character_handleLine_mem θ), by
    rw [map_mul, h1, mul_comm, ← MonoidHom.mul_apply, ← slopeValue_add, hχ.2]⟩

/-- A character of slope `σ + τ` moved to one that is `-1` on the curve of slope `σ`, and then to
the slope `σ`. -/
theorem mul_character_mul_mem_slopeCharacters (hχ : χ ∈ slopeCharacters u (update s j (σ + τ)))
    (hε : ε ∈ handleCharacters u s j) (hεσ : slopeValue j σ ε = -1) (hc : |c| = 1 / 2)
    (h : turn (slopeValue j σ χ) = c - θ * slopeDet u (update s j σ)) :
    χ * character (θ • handleLine u s j) * ε ∈ slopeCharacters u (update s j σ) := by
  rw [mem_slopeCharacters_update] at hχ ⊢
  have h1 := slopeValue_handleLine (u := u) (s := s) (j := j) σ θ j
  rw [update_self, if_pos rfl, mul_comm _ θ] at h1
  refine ⟨mul_mem (mul_mem hχ.1 (character_handleLine_mem θ)) hε, ?_⟩
  rw [map_mul, map_mul, h1, hεσ, ← exp_turn (slopeValue j σ χ), h, ← Circle.exp_add, ← mul_add,
    sub_add_cancel, exp_of_abs_eq_half hc, neg_mul_neg, one_mul]

/-- The inverse of a moved character. -/
theorem inv_mul_character_neg (χ : FreeGroup (Fin (2 * g)) →* Circle)
    (v : Additive (FreeGroup (Fin (2 * g))) →+ ℝ) :
    χ⁻¹ * character (-θ • v) = (χ * character (θ • v))⁻¹ := by
  ext γ
  simp [character, mul_comm]

/-- The turn of the inverse of a point that is not opposite to `1`. -/
theorem turn_inv_of_abs_lt {z : Circle} {x : ℝ} (hx : |x| < 1 / 2) (h : turn z = x) :
    turn z⁻¹ = -x := by
  rw [turn_inv, h]
  rintro rfl
  rw [turn_neg_one] at h
  rw [← h, abs_of_pos one_half_pos] at hx
  exact hx.false

/-- The turn of the inverse of a point, relative to the point opposite to `1`. -/
theorem exists_turn_inv_eq_sub {z : Circle} {x : ℝ} (hx : |x| < 1 / 2) (hc : |c| = 1 / 2)
    (h : turn z = c - x) : ∃ d : ℝ, |d| = 1 / 2 ∧ turn z⁻¹ = d - -x := by
  rcases eq_or_ne z (-1) with rfl | hz
  · refine ⟨c, hc, ?_⟩
    rw [turn_neg_one] at h
    rw [inv_neg, inv_one, turn_neg_one]
    rw [abs_lt] at hx
    rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl <;> linarith
  · exact ⟨-c, by rwa [abs_neg], by rw [turn_inv hz, h]; ring⟩

/-- The sum of two numbers of the same sign is not zero. -/
theorem add_ne_zero_of_mul_pos {P Q : ℝ} (h : 0 < P * Q) : P + Q ≠ 0 := fun h0 => by
  rw [eq_neg_of_add_eq_zero_right h0] at h
  nlinarith [sq_nonneg P]

/-- A short move along the one-parameter group is less than half a turn. -/
theorem abs_mul_lt_half {P Q : ℝ} (h : 0 < P * Q) (hθ : |θ| ≤ 1 / (2 * |P + Q|)) :
    |θ * P| < 1 / 2 := by
  have h1 : |P| < |P + Q| := sq_lt_sq.1 (by nlinarith [sq_nonneg Q])
  have h2 : 0 < |P + Q| := (abs_nonneg P).trans_lt h1
  calc |θ * P| ≤ 1 / (2 * |P + Q|) * |P| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hθ (abs_nonneg P)
    _ < 1 / (2 * |P + Q|) * |P + Q| := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 1 / 2 := by field_simp

/-- **Sums over the characters of three closed manifolds** whose splittings have the slopes `σ`, `τ`
and `σ + τ` on the handle `j` and agree on the other handles, for determinants of the same sign. -/
theorem finsum_slopeCharacters_add_of_mul_pos (hu : Surjective (FreeGroup.lift u)) {P Q : ℝ}
    (hP : slopeDet u (update s j σ) = P) (hQ : slopeDet u (update s j τ) = Q) (h : 0 < P * Q)
    (hε : ε ∈ handleCharacters u s j) (hε2 : ε * ε = 1) (hεσ : slopeValue j σ ε = -1) {κ : ℝ}
    {f k l : (FreeGroup (Fin (2 * g)) →* Circle) → ℝ}
    (hk : ∀ χ ∈ slopeCharacters u (update s j τ), k χ⁻¹ = k χ)
    (hl : ∀ χ ∈ slopeCharacters u (update s j σ), l χ⁻¹ = l χ)
    (hfk : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), ∀ θ : ℝ,
      turn (slopeValue j σ χ) = θ * Q → |θ| < 1 / (2 * |P + Q|) →
      k (χ * character (θ • handleLine u s j)) = f χ + κ * (θ * Q) ^ 2 * ((P + Q) / Q))
    (hfl : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), ∀ θ c : ℝ, |c| = 1 / 2 →
      turn (slopeValue j σ χ) = c - θ * P → |θ| < 1 / (2 * |P + Q|) →
      l (χ * character (θ • handleLine u s j) * ε) = f χ - κ * (θ * P) ^ 2 * ((P + Q) / P))
    (hv : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), ∀ θ : ℝ,
      turn (slopeValue j σ χ) = θ * Q → |θ| = 1 / (2 * |P + Q|) →
      k (χ * character (θ • handleLine u s j)) + l (χ * character (θ • handleLine u s j) * ε) =
        2 * f χ + κ * (Q - P) / (4 * (P + Q))) :
    ∑ᶠ χ ∈ slopeCharacters u (update s j τ), k χ + ∑ᶠ χ ∈ slopeCharacters u (update s j σ), l χ =
      ∑ᶠ χ ∈ slopeCharacters u (update s j (σ + τ)), f χ + κ * (|Q| - |P|) / 12 := by
  wlog hpos : 0 < P generalizing σ τ P Q
  · have hP0 : P < 0 := (not_lt.1 hpos).lt_of_ne fun h0 => by simp [h0] at h
    have h' : 0 < Q * P := by rwa [mul_comm]
    have key := this (σ := -σ) (τ := -τ) (P := -P) (Q := -Q)
      (by rw [slopeDet_update_neg]; simp [hP]) (by rw [slopeDet_update_neg]; simp [hQ])
      (by linarith) (by
        rw [slopeValue_neg, hεσ, inv_neg, inv_one]) (by rwa [slopeCharacters_update_neg])
      (by rwa [slopeCharacters_update_neg])
    have hPQ : |-P + -Q| = |P + Q| := by rw [← neg_add, abs_neg]
    have hPQ' : (-P + -Q) / -Q = (P + Q) / Q := by rw [← neg_add, neg_div_neg_eq]
    have hPQ'' : (-P + -Q) / -P = (P + Q) / P := by rw [← neg_add, neg_div_neg_eq]
    simp only [← neg_add σ, slopeCharacters_update_neg, slopeValue_neg, abs_neg, hPQ, hPQ', hPQ'',
      mul_neg, neg_sq] at key
    refine key (fun χ hχ θ h1 h2 => hfk χ hχ θ ?_ h2) (fun χ hχ θ c hc h1 h2 => ?_)
      (fun χ hχ θ h1 h2 => (hv χ hχ θ ?_ h2).trans ?_) (by linarith)
    · have h3 := turn_inv_of_abs_lt (by
        rw [abs_neg]; exact abs_mul_lt_half h' (by rw [add_comm]; exact h2.le)) h1
      rwa [inv_inv, neg_neg] at h3
    · obtain ⟨d, hd, h3⟩ := exists_turn_inv_eq_sub (by
        rw [abs_neg]; exact abs_mul_lt_half h h2.le) hc h1
      rw [inv_inv, neg_neg] at h3
      exact hfl χ hχ θ d hd h3 h2
    · have h3 := turn_inv_of_abs_lt (by
        rw [abs_neg]; exact abs_mul_lt_half h' (by rw [add_comm]; exact h2.le)) h1
      rwa [inv_inv, neg_neg] at h3
    · rw [← neg_add, mul_neg, show -Q - -P = -(Q - P) by ring, mul_neg, neg_div_neg_eq]
  have hQ0 : 0 < Q := (pos_iff_pos_of_mul_pos h).1 hpos
  have hPQ : |P + Q| = P + Q := abs_of_pos (by positivity)
  rw [abs_of_pos hpos, abs_of_pos hQ0]
  refine finsum_slopeCharacters_add hu (by exact_mod_cast hP ▸ hpos) (by exact_mod_cast hQ ▸ hQ0) hP
    hQ hε hε2 hεσ (fun χ hχ => ?_) hk hl (fun χ hχ y hy h0 h1 => ?_) (fun χ hχ y hy h1 => ?_)
    fun χ hχ hy => ?_
  · have hχ' : χ⁻¹ ∈ slopeCharacters u (update s j (σ + τ)) := by
      rw [mem_slopeCharacters_update] at hχ ⊢
      exact ⟨inv_mem hχ.1, by rw [map_inv, hχ.2, inv_one]⟩
    have hinv : ∀ θ : ℝ, χ⁻¹ * character (-θ • handleLine u s j) * ε =
        (χ * character (θ • handleLine u s j) * ε)⁻¹ := fun θ => by
      rw [mul_inv, inv_mul_character_neg, ← eq_inv_of_mul_eq_one_left hε2]
    have hr : ∀ θ : ℝ, turn (slopeValue j σ χ) = θ * Q → |θ| ≤ 1 / (2 * |P + Q|) →
        turn (slopeValue j σ χ⁻¹) = -θ * Q := fun θ h1 h2 => by
      rw [map_inv, neg_mul, turn_inv_of_abs_lt (abs_mul_lt_half (by rwa [mul_comm])
        (by rwa [add_comm])) h1]
    have hmemk := fun θ h1 => hk _ (mul_character_mem_slopeCharacters (θ := θ) hχ (by rwa [hQ]))
    have hmeml := fun θ c hc h1 => hl _ (mul_character_mul_mem_slopeCharacters (θ := θ) (c := c) hχ
      hε hεσ hc (by rwa [hP]))
    have hT := (div_mul_cancel₀ (turn (slopeValue j σ χ)) hQ0.ne').symm
    rcases lt_trichotomy |turn (slopeValue j σ χ) / Q| (1 / (2 * |P + Q|)) with h1 | h1 | h1
    · have h3 := hfk χ⁻¹ hχ' _ (hr _ hT h1.le) (by rwa [abs_neg])
      rw [inv_mul_character_neg, hmemk _ hT, hfk χ hχ _ hT h1, neg_mul, neg_sq] at h3
      linarith
    · have h3 := hv χ⁻¹ hχ' _ (hr _ hT h1.le) (by rwa [abs_neg])
      rw [hinv, inv_mul_character_neg, hmemk _ hT, hmeml _ (turn (slopeValue j σ χ) / Q * (P + Q))
        (by rw [abs_mul, h1, hPQ]; field_simp) (by rw [mul_add, ← hT]; ring), hv χ hχ _ hT h1] at h3
      linarith
    · obtain ⟨c, hc, h2⟩ : ∃ c : ℝ, |c| = 1 / 2 ∧
          |(c - turn (slopeValue j σ χ)) / P| < 1 / (2 * |P + Q|) := by
        have h3 := neg_half_lt_turn (slopeValue j σ χ)
        have h4 := turn_le_half (slopeValue j σ χ)
        rw [hPQ, abs_div, abs_of_pos hQ0, div_lt_div_iff₀ (by positivity) hQ0] at h1
        rw [hPQ]
        rcases abs_cases (turn (slopeValue j σ χ)) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] at h1
        · refine ⟨1 / 2, abs_of_pos one_half_pos, ?_⟩
          rw [abs_of_nonneg (div_nonneg (by linarith) hpos.le),
            div_lt_div_iff₀ hpos (by positivity)]
          linarith
        · refine ⟨-(1 / 2), by rw [abs_neg, abs_of_pos one_half_pos], ?_⟩
          rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le), ← neg_div,
            div_lt_div_iff₀ hpos (by positivity)]
          linarith
      have h3 : turn (slopeValue j σ χ) = c - (c - turn (slopeValue j σ χ)) / P * P := by
        rw [div_mul_cancel₀ _ hpos.ne', sub_sub_cancel]
      obtain ⟨d, hd, h4⟩ := exists_turn_inv_eq_sub (abs_mul_lt_half h h2.le) hc h3
      rw [← map_inv, ← neg_mul] at h4
      have h5 := hfl χ⁻¹ hχ' _ d hd h4 (by rwa [abs_neg])
      rw [hinv, hmeml _ c hc h3, hfl χ hχ _ c hc h3 h2, neg_mul, neg_sq] at h5
      linarith
  · have h2 := hfk χ hχ (y / Q) (by rw [hy, div_mul_cancel₀ _ hQ0.ne']) (by
      rw [hPQ, abs_of_nonneg (by positivity), div_lt_iff₀ hQ0]
      exact h1.trans_eq (by ring))
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  · have h3 : y ≤ 1 / 2 := hy ▸ turn_le_half _
    have h2 := hfl χ hχ ((1 / 2 - y) / P) (1 / 2) (abs_of_pos one_half_pos) (by
      rw [hy, div_mul_cancel₀ _ hpos.ne', sub_sub_cancel]) (by
      rw [hPQ, abs_of_nonneg (div_nonneg (by linarith) hpos.le),
        div_lt_div_iff₀ hpos (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith)
    rwa [div_mul_cancel₀ _ hpos.ne'] at h2
  · exact hv χ hχ _ (by rw [hy]; ring) (by rw [hPQ]; exact abs_of_pos (by positivity))

/-! ### The standard slopes -/

/-- At most half a turn leads to the point opposite to `1` only if it is half a turn. -/
theorem coe_exp_eq_neg_one_iff {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (Circle.exp (2 * π * x) : ℂ) = -1 ↔ |x| = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => by rw [exp_of_abs_eq_half h]; simp⟩
  have h1 : Circle.exp (2 * π * x) = -1 := Circle.ext (by simpa using h)
  by_contra h2
  have h3 := turn_exp (abs_lt.1 (lt_of_le_of_ne hx h2)).1 (abs_le.1 hx).2
  rw [h1, turn_neg_one] at h3
  exact h2 (by rw [← h3, abs_of_pos one_half_pos])

/-- At most half a turn leads to `1` only if it is zero. -/
theorem coe_exp_eq_one_iff {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (Circle.exp (2 * π * x) : ℂ) = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 : Circle.exp (2 * π * x) = 1 := Circle.ext h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
  have h2 : x = n := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hn, mul_comm])
  have h3 : |n| < 1 := by
    rw [h2] at hx
    exact_mod_cast hx.trans_lt one_half_lt_one
  rw [h2, Int.abs_lt_one_iff.1 h3, Int.cast_zero]

/-- The other coordinate of a character that moves to a line where one coordinate is half a turn. -/
theorem abs_sub_of_abs_eq_half {P Q : ℝ} (h : 0 < P * Q) (hc : |c| = 1 / 2)
    (ht : |c - θ * P| ≤ 1 / 2) (hθ : |θ| < 1 / (2 * |P + Q|)) :
    0 ≤ 2 * c * (θ * (P + Q)) ∧ 2 * c * (θ * (P + Q)) < 1 / 2 ∧
      |θ * (P + Q) - c| = 1 / 2 - 2 * c * (θ * (P + Q)) := by
  have h1 : 0 ≤ c * (θ * P) := by
    rw [abs_le] at ht
    rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl <;> linarith
  have h2 : 0 ≤ c * (θ * (P + Q)) := by
    have h3 : 0 < P ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne')
    refine nonneg_of_mul_nonneg_left (?_ : 0 ≤ c * (θ * (P + Q)) * P ^ 2) h3
    exact (mul_nonneg h1 (by positivity : 0 ≤ P ^ 2 + P * Q)).trans_eq (by ring)
  have h3 : |θ * (P + Q)| < 1 / 2 := by
    have h4 : 0 < |P + Q| := abs_pos.2 (add_ne_zero_of_mul_pos h)
    rw [lt_div_iff₀ (by positivity)] at hθ
    rw [abs_mul]
    linarith
  rw [abs_lt] at h3
  refine ⟨by linarith, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl
  · exact ⟨by linarith, by rw [abs_of_nonpos] <;> linarith⟩
  · exact ⟨by linarith, by rw [abs_of_nonneg] <;> linarith⟩

/-- The value of a character on the curve of slope `(0, 1)`. -/
theorem slopeValue_zero_one (χ : FreeGroup (Fin (2 * g)) →* Circle) :
    slopeValue j (0, 1) χ = χ (evenTerms FreeGroup.of j) := by
  simp [slopeValue_apply]

/-- The value of a character on the curve of slope `(1, 0)`. -/
theorem slopeValue_one_zero (χ : FreeGroup (Fin (2 * g)) →* Circle) :
    slopeValue j (1, 0) χ = χ (oddTerms FreeGroup.of j) := by
  simp [slopeValue_apply]

/-- **Sums over the characters of the slopes `(1, 0)`, `(0, 1)` and `(1, 1)`** on the handle `j`.
A character of slope `(1, 1)` moves along the one-parameter group.  When it arrives, `2 π x` and
`2 π y` are the angles of its values on the curves of slope `(0, 1)` and `(1, 0)`.  The functions
`f`, `k₁` and `k₂` are related as the correction terms are. -/
theorem exists_finsum_slopeCharacters_eq (hu : Surjective (FreeGroup.lift u))
    (hu' : commutatorWord u = 1) {s : Fin g → ℤ × ℤ} (hs : ∀ i, IsCoprime (s i).1 (s i).2)
    (h : 0 < slopeDet u (update s j (1, 0)) * slopeDet u (update s j (0, 1))) :
    ∃ e : ℝ, |e| = 1 ∧ ∃ ε₁ ∈ handleCharacters u s j, ∃ ε₂ ∈ handleCharacters u s j,
      ε₁ ^ 2 = 1 ∧ ε₂ ^ 2 = 1 ∧ (ε₁ (oddTerms FreeGroup.of j) : ℂ) = e ∧
      (ε₂ (evenTerms FreeGroup.of j) : ℂ) = -e ∧
      ∀ f k₁ k₂ : (FreeGroup (Fin (2 * g)) →* Circle) → ℝ,
        (∀ χ ∈ slopeCharacters u (update s j (1, 0)), k₁ χ⁻¹ = k₁ χ) →
        (∀ χ ∈ slopeCharacters u (update s j (0, 1)), k₂ χ⁻¹ = k₂ χ) →
        -- the character moves to the slope `(1, 0)`
        (∀ χ ∈ slopeCharacters u (update s j (1, 1)), ∀ x y θ : ℝ,
          x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (0, 1)) →
          y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (1, 0)) →
          |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → x * y ≤ 0 → (Circle.exp (2 * π * y) : ℂ) = e →
          (Circle.exp (2 * π * x) : ℂ) ≠ -e →
          k₁ (ε₁ * (χ * character (θ • handleLine u s j))) =
            f χ - 4 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) -
              2 * |y| * (1 - 2 * |x|)) →
        -- the character moves to the slope `(0, 1)`
        (∀ χ ∈ slopeCharacters u (update s j (1, 1)), ∀ x y θ : ℝ,
          x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (0, 1)) →
          y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (1, 0)) →
          |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → x * y ≤ 0 → (Circle.exp (2 * π * x) : ℂ) = -e →
          (Circle.exp (2 * π * y) : ℂ) ≠ e →
          k₂ (ε₂ * (χ * character (θ • handleLine u s j))) =
            f χ - 4 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) +
              2 * |x| * (1 - 2 * |y|)) →
        -- the character moves to the corner
        (∀ χ ∈ slopeCharacters u (update s j (1, 1)), ∀ x y θ : ℝ,
          x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (0, 1)) →
          y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet u (update s j (1, 0)) →
          |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → (Circle.exp (2 * π * x) : ℂ) = -e →
          (Circle.exp (2 * π * y) : ℂ) = e →
          k₁ (ε₁ * (χ * character (θ • handleLine u s j))) +
              k₂ (ε₂ * (χ * character (θ • handleLine u s j))) =
            2 * f χ - 8 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) -
              2 * |y| * (1 - 2 * |x|) + 2 * |x| * (1 - 2 * |y|)) →
        ∑ᶠ χ ∈ slopeCharacters u (update s j (1, 0)), k₁ χ +
            ∑ᶠ χ ∈ slopeCharacters u (update s j (0, 1)), k₂ χ =
          ∑ᶠ χ ∈ slopeCharacters u (update s j (1, 1)), f χ -
            (|(slopeDet u (update s j (1, 0)) : ℝ)| -
              |(slopeDet u (update s j (0, 1)) : ℝ)|) / 3 := by
  have h' : (0 : ℝ) < slopeDet u (update s j (1, 0)) * slopeDet u (update s j (0, 1)) := by
    exact_mod_cast h
  obtain ⟨ε, hε, hε2, h1 | h1⟩ := exists_involution (s := s) (j := j) hu' hu hs
    (σ := (1, 0)) (τ := (0, 1)) (by simp)
  · refine ⟨-1, by simp, ε, hε, 1, one_mem _, by rw [sq, hε2], one_pow 2, ?_, by simp,
      fun f k₁ k₂ hk₁ hk₂ hf₁ hf₂ hv => ?_⟩
    · rw [← slopeValue_one_zero, h1]
      simp
    have hinv : ∀ χ ∈ slopeCharacters u (update s j (1, 1)),
        slopeValue j (0, 1) χ = (slopeValue j (1, 0) χ)⁻¹ := fun χ hχ => by
      rw [← mul_eq_one_iff_eq_inv, ← MonoidHom.mul_apply, ← slopeValue_add]
      exact (mem_slopeCharacters_update.1 hχ).2
    have key := finsum_slopeCharacters_add_of_mul_pos hu (σ := (1, 0)) (τ := (0, 1)) rfl rfl h' hε
      hε2 h1 (κ := 4) (f := f) hk₂ hk₁
    simp only [Prod.mk_add_mk, add_zero, zero_add, ← slopeValue_zero_one] at key hf₁ hf₂ hv
    generalize (slopeDet u (update s j (1, 0)) : ℝ) = P at *
    generalize (slopeDet u (update s j (0, 1)) : ℝ) = Q at *
    have hP0 : P ≠ 0 := left_ne_zero_of_mul h'.ne'
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul h'.ne'
    have hPQ := abs_pos.2 (add_ne_zero_of_mul_pos h')
    rw [add_comm, key]
    · ring
    · intro χ hχ θ h2 h3
      have h4 := turn_inv_of_abs_lt (abs_mul_lt_half (by rwa [mul_comm]) (by
        rw [add_comm]; exact h3.le)) h2
      rw [← hinv χ hχ] at h4
      rw [lt_div_iff₀ (by positivity)] at h3
      have h6 : |θ * (P + Q)| < 1 / 2 := by
        rw [abs_mul]
        linarith
      have h5 := hf₂ χ hχ 0 (θ * (P + Q)) θ (by rw [h4]; ring) (by rw [h4]; ring) (by simp) h6.le
        (by simp) (by simp) (by
          rw [Complex.ofReal_neg, Complex.ofReal_one, Ne, coe_exp_eq_neg_one_iff h6.le]
          exact h6.ne)
      rw [one_mul] at h5
      rw [h5, h4, abs_zero]
      field_simp
      ring
    · intro χ hχ θ c hc h2 h3
      obtain ⟨d, hd, h4⟩ := exists_turn_inv_eq_sub (abs_mul_lt_half h' h3.le) hc h2
      rw [← hinv χ hχ, ← neg_mul] at h4
      obtain ⟨h5, h6, h7⟩ := abs_sub_of_abs_eq_half h' hd
        (h4 ▸ abs_le.2 ⟨(neg_half_lt_turn _).le, turn_le_half _⟩) (by rwa [abs_neg])
      rw [← abs_neg] at h7
      have h8 := hf₁ χ hχ (-(-θ * (P + Q) - d)) (-d) θ (by rw [h4]; ring) (by rw [h4]; ring)
        (by linarith) (by rw [abs_neg, hd]) (by nlinarith [sq_abs d]) (by
          rw [Complex.ofReal_neg, Complex.ofReal_one, coe_exp_eq_neg_one_iff] <;> rw [abs_neg, hd])
        (by
          rw [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, Ne, coe_exp_eq_one_iff (by linarith)]
          intro h0
          rw [h0, abs_zero] at h7
          linarith)
      rw [mul_comm _ ε, h8, h4, h7, abs_neg, hd]
      field_simp
      ring
    · intro χ hχ θ h2 h3
      have h4 := turn_inv_of_abs_lt (abs_mul_lt_half (by rwa [mul_comm]) (by
        rw [add_comm]; exact h3.le)) h2
      rw [← hinv χ hχ] at h4
      have h6 : |θ * (P + Q)| = 1 / 2 := by
        rw [abs_mul, h3]
        field_simp
      have h5 := hv χ hχ 0 (θ * (P + Q)) θ (by rw [h4]; ring) (by rw [h4]; ring) (by simp) h6.le
        (by simp) (by
          rw [Complex.ofReal_neg, Complex.ofReal_one, coe_exp_eq_neg_one_iff h6.le, h6])
      have h7 : (θ * (P + Q)) ^ 2 = 1 / 4 := by
        rw [← sq_abs, h6]
        norm_num
      rw [one_mul, add_comm] at h5
      rw [mul_comm _ ε, h5, h4, h6, abs_zero]
      have h8 : P + Q ≠ 0 := abs_pos.1 hPQ
      field_simp
      linear_combination (8 * Q) * h7
  · refine ⟨1, by simp, 1, one_mem _, ε, hε, one_pow 2, by rw [sq, hε2], by simp, ?_,
      fun f k₁ k₂ hk₁ hk₂ hf₁ hf₂ hv => ?_⟩
    · rw [← slopeValue_zero_one, h1]
      simp
    have key := finsum_slopeCharacters_add_of_mul_pos hu (σ := (0, 1)) (τ := (1, 0)) rfl rfl
      (by rwa [mul_comm]) hε hε2 h1 (κ := -4) (f := f) hk₁ hk₂
    simp only [Prod.mk_add_mk, add_zero, zero_add, ← slopeValue_zero_one] at key hf₁ hf₂ hv
    generalize (slopeDet u (update s j (1, 0)) : ℝ) = P at *
    generalize (slopeDet u (update s j (0, 1)) : ℝ) = Q at *
    have hP0 : P ≠ 0 := left_ne_zero_of_mul h'.ne'
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul h'.ne'
    have hPQ : 0 < |Q + P| := abs_pos.2 (add_ne_zero_of_mul_pos (by rwa [mul_comm]))
    rw [key]
    · ring
    · intro χ hχ θ h2 h3
      rw [lt_div_iff₀ (by positivity)] at h3
      have h4 : |θ * (Q + P)| < 1 / 2 := by
        rw [abs_mul]
        linarith
      have h5 := hf₁ χ hχ (θ * (Q + P)) 0 θ (by rw [h2]; ring) (by rw [h2]; ring) h4.le (by simp)
        (by simp) (by simp) (by
          rw [Complex.ofReal_one, Ne, coe_exp_eq_neg_one_iff h4.le]
          exact h4.ne)
      rw [one_mul] at h5
      rw [h5, h2, abs_zero]
      field_simp
      ring
    · intro χ hχ θ c hc h2 h3
      have h4 : |c - θ * Q| ≤ 1 / 2 := h2 ▸ abs_le.2 ⟨(neg_half_lt_turn _).le, turn_le_half _⟩
      obtain ⟨h5, h6, h7⟩ := abs_sub_of_abs_eq_half (by rwa [mul_comm]) hc h4 h3
      have h8 := hf₂ χ hχ c (θ * (Q + P) - c) θ (by rw [h2]; ring) (by rw [h2]; ring) hc.le
        (by linarith) (by nlinarith [sq_abs c]) (by
          rw [Complex.ofReal_one, coe_exp_eq_neg_one_iff hc.le, hc]) (by
          rw [Complex.ofReal_one, Ne, coe_exp_eq_one_iff (by linarith)]
          intro h0
          rw [h0, abs_zero] at h7
          linarith)
      rw [mul_comm _ ε, h8, h2, h7, hc]
      field_simp
      ring
    · intro χ hχ θ h2 h3
      have h4 : |θ * (Q + P)| = 1 / 2 := by
        rw [abs_mul, h3]
        field_simp
      have h5 := hv χ hχ (θ * (Q + P)) 0 θ (by rw [h2]; ring) (by rw [h2]; ring) h4.le (by simp)
        (by rw [Complex.ofReal_one, coe_exp_eq_neg_one_iff h4.le, h4]) (by simp)
      have h6 : (θ * (Q + P)) ^ 2 = 1 / 4 := by
        rw [← sq_abs, h4]
        norm_num
      rw [one_mul] at h5
      rw [mul_comm _ ε, h5, h2, h4, abs_zero]
      have h7 : Q + P ≠ 0 := abs_pos.1 hPQ
      field_simp
      linear_combination (-8 * P) * h6

end ComparisonTheorems.Walker

end
