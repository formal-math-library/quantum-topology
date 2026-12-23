/-
A chord from infinity to its image under a hyperbolic matrix is crossed by none of its translates.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.CrossingAxes

/-!
# The chord of a hyperbolic matrix with the least lower left entry

Let `B` be a group of matrices of determinant one without parabolics or elliptics, and `g` in `B`
a hyperbolic matrix that is no proper power in `B`, whose axis is crossed by none of its translates
and whose lower left entry is least in absolute value among the conjugates of `g` in `B`, so that
its axis reaches highest.  Then the line from `∞` to `g ∞` is crossed by none of its translates: the
product of the four lower left entries of `b`, `b g`, `g⁻¹ b` and `g⁻¹ b g` is not negative.  In a
frame of `g` this is an inequality between the entries of `b`.

## Main results

* `LowDimensionalTopology.Lerf.chordValue_mul_nonneg`: the inequality.
* `LowDimensionalTopology.Lerf.lowerLeft_mul_nonneg`: the four entries.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- Up to a positive factor, the lower left entry of a matrix with entries `α β γ δ` between two
diagonal matrices, in a frame. -/
def chordValue (α β γ δ X Y : ℝ) : ℝ := α * X * Y + β * X - γ * Y - δ

/-- Where the two quadratic conditions hold the sign of `chordValue` is the product of a sign in
`X` and a sign in `Y`. -/
theorem exists_sign_chordValue {α β γ δ : ℝ} (hdet : α * δ - β * γ = 1)
    (hN : 0 < α * β * γ * δ) :
    ∃ u v : ℝ → ℝ, ∀ X Y : ℝ, 0 < X → 0 < Y → X ≤ |(α * X - γ) * (δ - β * X)| →
      Y ≤ |(α * Y + β) * (γ * Y + δ)| →
        u X * v Y ≠ 0 ∧ 0 ≤ u X * v Y * chordValue α β γ δ X Y := by
  wlog hα : 0 < α generalizing α β γ δ
  · have h0 : α ≠ 0 := fun h => by simp [h] at hN
    obtain ⟨u, v, huv⟩ := this (α := -α) (β := -β) (γ := -γ) (δ := -δ) (by linarith) (by linarith)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hα) h0))
    refine ⟨fun X => -u X, v, fun X Y hX hY hT hQ => ?_⟩
    obtain ⟨h1, h2⟩ := huv X Y hX hY (hT.trans (le_of_eq (congrArg _ (by ring))))
      (hQ.trans (le_of_eq (congrArg _ (by ring))))
    exact ⟨by simpa using h1, h2.trans (le_of_eq (by simp only [chordValue]; ring))⟩
  have hβ0 : β ≠ 0 := fun h => by simp [h] at hN
  have hδ0 : δ ≠ 0 := fun h => by simp [h] at hN
  have hγeq : 0 < β * γ * δ := pos_of_mul_pos_right (by linarith) hα.le
  rcases hβ0.lt_or_gt with hβ | hβ <;> rcases hδ0.lt_or_gt with hδ | hδ
  · -- the translate faces the axis
    have hγ : 0 < γ := by nlinarith [mul_pos_of_neg_of_neg hβ hδ]
    refine ⟨fun X => α * X - γ, fun Y => α * Y + β, fun X Y hX hY hT hQ => ?_⟩
    set a := α * X - γ with ha
    set c := α * Y + β with hc
    have hT1 : -X < a * (δ - β * X) := by
      have : -β * (a * (δ - β * X) + X) = α * (β * X - δ) ^ 2 - δ := by
        simp only [ha]; linear_combination (β * X - δ) * hdet
      nlinarith [mul_nonneg hα.le (sq_nonneg (β * X - δ))]
    have hQ1 : -Y < c * (γ * Y + δ) := by
      have : γ * (c * (γ * Y + δ) + Y) = α * (γ * Y + δ) ^ 2 - δ := by
        simp only [hc]; linear_combination (-(γ * Y + δ)) * hdet
      nlinarith [mul_nonneg hα.le (sq_nonneg (γ * Y + δ))]
    have hT2 := (le_abs'.1 hT).resolve_left (not_le.2 hT1)
    have hQ2 := (le_abs'.1 hQ).resolve_left (not_le.2 hQ1)
    have hT3 : γ ≤ -β * a ^ 2 := by
      have : α * (a * (δ - β * X) - X) = -β * a ^ 2 - γ := by
        simp only [ha]; linear_combination (α * X - γ) * hdet
      nlinarith [mul_nonneg hα.le (sub_nonneg.2 hT2)]
    have hQ3 : -β ≤ γ * c ^ 2 := by
      have : α * (c * (γ * Y + δ) - Y) = γ * c ^ 2 + β := by
        simp only [hc]; linear_combination (α * Y + β) * hdet
      nlinarith [mul_nonneg hα.le (sub_nonneg.2 hQ2)]
    have hac : 1 ≤ (a * c) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hT3 (sq_nonneg c)]
    refine ⟨fun h => by nlinarith [hac], ?_⟩
    have hf : α * chordValue α β γ δ X Y = a * c - 1 := by
      simp only [chordValue, ha, hc]; linear_combination (-1 : ℝ) * hdet
    refine nonneg_of_mul_nonneg_right (a := α) ?_ hα
    rw [mul_left_comm, hf]
    rcases le_total (a * c) 0 with h | h
    · nlinarith
    · nlinarith
  · -- the sign depends on `Y` alone
    have hγ : γ < 0 := by nlinarith [mul_neg_of_neg_of_pos hβ hδ]
    refine ⟨fun _ => 1, fun Y => α * Y + β, fun X Y hX hY _ hQ => ?_⟩
    set c := α * Y + β with hc
    have hQ1 : c * (γ * Y + δ) < Y := by
      have : α * (c * (γ * Y + δ) - Y) = γ * c ^ 2 + β := by
        simp only [hc]; linear_combination (α * Y + β) * hdet
      by_contra h
      nlinarith [mul_nonneg hα.le (sub_nonneg.2 (not_lt.1 h)),
        mul_nonpos_of_nonpos_of_nonneg hγ.le (sq_nonneg c)]
    have hQ2 := (le_abs'.1 hQ).resolve_right (not_le.2 hQ1)
    have hf : c * chordValue α β γ δ X Y = c ^ 2 * X - c * (γ * Y + δ) := by
      simp only [chordValue, hc]; ring
    refine ⟨fun h => ?_, ?_⟩
    · have h' : c = 0 := by simpa using h
      rw [h', zero_mul] at hQ2; linarith
    · rw [one_mul, hf]
      nlinarith [mul_nonneg (sq_nonneg c) hX.le]
  · -- every term is positive
    have hγ : γ < 0 := by nlinarith [mul_neg_of_pos_of_neg hβ hδ]
    refine ⟨fun _ => 1, fun _ => 1, fun X Y hX hY _ _ => ⟨by norm_num, ?_⟩⟩
    simp only [chordValue, one_mul]
    nlinarith [mul_pos (mul_pos hα hX) hY, mul_pos hβ hX, mul_pos (neg_pos.2 hγ) hY]
  · -- the sign depends on `X` alone
    have hγ : 0 < γ := by nlinarith [mul_pos hβ hδ]
    refine ⟨fun X => α * X - γ, fun _ => 1, fun X Y hX hY hT _ => ?_⟩
    set a := α * X - γ with ha
    have hT1 : a * (δ - β * X) < X := by
      have : α * (a * (δ - β * X) - X) = -β * a ^ 2 - γ := by
        simp only [ha]; linear_combination (α * X - γ) * hdet
      by_contra h
      nlinarith [mul_nonneg hα.le (sub_nonneg.2 (not_lt.1 h)),
        mul_nonneg hβ.le (sq_nonneg a)]
    have hT2 := (le_abs'.1 hT).resolve_right (not_le.2 hT1)
    have hf : a * chordValue α β γ δ X Y = a ^ 2 * Y - a * (δ - β * X) := by
      simp only [chordValue, ha]; ring
    refine ⟨fun h => ?_, ?_⟩
    · have h' : a = 0 := by simpa using h
      rw [h', zero_mul] at hT2; linarith
    · rw [mul_one, hf]
      nlinarith [mul_nonneg (sq_nonneg a) hY.le]

/-- The product of `chordValue` at the four corners of a rectangle is not negative. -/
theorem chordValue_mul_nonneg {α β γ δ X X' Y Y' : ℝ} (hdet : α * δ - β * γ = 1)
    (hN : 0 < α * β * γ * δ) (hX : 0 < X) (hX' : 0 < X') (hY : 0 < Y) (hY' : 0 < Y')
    (hT : X ≤ |(α * X - γ) * (δ - β * X)|) (hT' : X' ≤ |(α * X' - γ) * (δ - β * X')|)
    (hQ : Y ≤ |(α * Y + β) * (γ * Y + δ)|) (hQ' : Y' ≤ |(α * Y' + β) * (γ * Y' + δ)|) :
    0 ≤ chordValue α β γ δ X Y * chordValue α β γ δ X Y' *
      (chordValue α β γ δ X' Y * chordValue α β γ δ X' Y') := by
  obtain ⟨u, v, huv⟩ := exists_sign_chordValue hdet hN
  obtain ⟨n1, p1⟩ := huv X Y hX hY hT hQ
  obtain ⟨n2, p2⟩ := huv X Y' hX hY' hT hQ'
  obtain ⟨-, p3⟩ := huv X' Y hX' hY hT' hQ
  obtain ⟨n4, p4⟩ := huv X' Y' hX' hY' hT' hQ'
  have hpos : 0 < (u X * v Y * (u X' * v Y')) ^ 2 :=
    pow_two_pos_of_ne_zero (mul_ne_zero n1 n4)
  refine nonneg_of_mul_nonneg_right ?_ hpos
  exact (mul_nonneg (mul_nonneg p1 p2) (mul_nonneg p3 p4)).trans (le_of_eq (by ring))

/-- The lower left entry of a matrix in a frame. -/
theorem lowerLeft_conj (P N : SL(2, ℝ)) :
    (P * N * P⁻¹ : SL(2, ℝ)) 1 0 =
      P 1 0 * P 1 1 * (N 0 0 - N 1 1) - P 1 0 ^ 2 * N 0 1 + P 1 1 ^ 2 * N 1 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_inv_two, mul_apply_two]
  simp
  ring

/-- The four lower left entries for a diagonal matrix between powers of a diagonal one. -/
theorem four_mul_nonneg_of_diagonal {a L : ℝ} (w : ℝ) (ha : a ≠ 0) (hL : L ≠ 0) (hL1 : 1 ≤ L ^ 2)
    (hp : a ^ 2 = 1 ∨ L ^ 2 ≤ a ^ 2 ∨ a ^ 2 * L ^ 2 ≤ 1) :
    0 ≤ w * (a - a⁻¹) * (w * (a * L - a⁻¹ * L⁻¹)) *
      (w * (L⁻¹ * a - L * a⁻¹) * (w * (a - a⁻¹))) := by
  have e : w * (a - a⁻¹) * (w * (a * L - a⁻¹ * L⁻¹)) *
      (w * (L⁻¹ * a - L * a⁻¹) * (w * (a - a⁻¹))) =
      (w ^ 2) ^ 2 / ((a ^ 2) ^ 2 * L ^ 2) *
        ((a ^ 2 - 1) ^ 2 * ((a ^ 2 - L ^ 2) * (a ^ 2 * L ^ 2 - 1))) := by
    field_simp
  rw [e]
  refine mul_nonneg (by positivity) ?_
  rcases hp with h | h | h
  · simp [h]
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by nlinarith))
  · refine mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith))
    nlinarith [sq_nonneg a]

/-- The four lower left entries as values of `chordValue`. -/
theorem four_mul_eq_chordValue {h k : ℝ} (p q r t L : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) (hL : L ≠ 0) :
    (h * k * (p - t) - h ^ 2 * q + k ^ 2 * r) *
        (h * k * (p * L - t * L⁻¹) - h ^ 2 * (q * L⁻¹) + k ^ 2 * (r * L)) *
      ((h * k * (L⁻¹ * p - L * t) - h ^ 2 * (L⁻¹ * q) + k ^ 2 * (L * r)) *
        (h * k * (p - t) - h ^ 2 * (L⁻¹ * q * L⁻¹) + k ^ 2 * (L * r * L))) =
      (h * k) ^ 4 * (chordValue p (-(h / k) * q) (-(k / h) * r) t 1 1 *
        chordValue p (-(h / k) * q) (-(k / h) * r) t 1 (L ^ 2) *
        (chordValue p (-(h / k) * q) (-(k / h) * r) t (L⁻¹ ^ 2) 1 *
          chordValue p (-(h / k) * q) (-(k / h) * r) t (L⁻¹ ^ 2) (L ^ 2))) := by
  simp only [chordValue]
  field_simp
  ring

/-- A bound against the second row of a product becomes a bound on the entries. -/
theorem le_abs_of_row_le {h k e e' : ℝ} (p q r t : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) (he : e * e' = 1)
    (hle : |h * k| ≤ |(h * (e * p) + k * (e' * r)) * (h * (e * q) + k * (e' * t))|) :
    e ^ 2 ≤ |(p * e ^ 2 - -(k / h) * r) * (t - -(h / k) * q * e ^ 2)| := by
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he
  obtain rfl : e' = e⁻¹ := eq_inv_of_mul_eq_one_right he
  have h2 : (h * (e * p) + k * (e⁻¹ * r)) * (h * (e * q) + k * (e⁻¹ * t)) =
      h * k / e ^ 2 * ((p * e ^ 2 - -(k / h) * r) * (t - -(h / k) * q * e ^ 2)) := by
    field_simp
    ring
  rw [h2, abs_mul (h * k / e ^ 2), abs_div, abs_of_pos (pow_two_pos_of_ne_zero he0)] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_two_pos_of_ne_zero he0)] at hle
  exact le_of_mul_le_mul_left hle (abs_pos.2 (mul_ne_zero hh hk))

variable {g P : SL(2, ℝ)} {L : ℝ}

/-- The lower left entries next to a matrix, in a frame of the second one. -/
theorem lowerLeft_four
    (hD : ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L, 0; 0, L⁻¹]) (b : SL(2, ℝ))
    {p q r t : ℝ} (hN : ((P⁻¹ * b * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![p, q; r, t]) :
    b 1 0 = P 1 0 * P 1 1 * (p - t) - P 1 0 ^ 2 * q + P 1 1 ^ 2 * r ∧
    (b * g : SL(2, ℝ)) 1 0 =
      P 1 0 * P 1 1 * (p * L - t * L⁻¹) - P 1 0 ^ 2 * (q * L⁻¹) + P 1 1 ^ 2 * (r * L) ∧
    (g⁻¹ * b : SL(2, ℝ)) 1 0 =
      P 1 0 * P 1 1 * (L⁻¹ * p - L * t) - P 1 0 ^ 2 * (L⁻¹ * q) + P 1 1 ^ 2 * (L * r) ∧
    (g⁻¹ * b * g : SL(2, ℝ)) 1 0 = P 1 0 * P 1 1 * (L⁻¹ * p * L - L * t * L⁻¹) -
      P 1 0 ^ 2 * (L⁻¹ * q * L⁻¹) + P 1 1 ^ 2 * (L * r * L) := by
  have eDi : (((P⁻¹ * g * P)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L⁻¹, 0; 0, L] := by
    rw [coe_inv_two, hD]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [show b = P * (P⁻¹ * b * P) * P⁻¹ by group]
    simp [lowerLeft_conj, hN]
  · rw [show b * g = P * ((P⁻¹ * b * P) * (P⁻¹ * g * P)) * P⁻¹ by group, lowerLeft_conj]
    simp only [Matrix.SpecialLinearGroup.coe_mul _ (P⁻¹ * g * P), mul_apply_two, hD, hN]
    simp
  · rw [show g⁻¹ * b = P * ((P⁻¹ * g * P)⁻¹ * (P⁻¹ * b * P)) * P⁻¹ by group, lowerLeft_conj]
    simp only [Matrix.SpecialLinearGroup.coe_mul _ (P⁻¹ * b * P), mul_apply_two, eDi, hN]
    simp
  · rw [show g⁻¹ * b * g = P * ((P⁻¹ * g * P)⁻¹ * (P⁻¹ * b * P) * (P⁻¹ * g * P)) * P⁻¹ by group,
      lowerLeft_conj]
    simp only [Matrix.SpecialLinearGroup.coe_mul _ (P⁻¹ * g * P),
      Matrix.SpecialLinearGroup.coe_mul _ (P⁻¹ * b * P), mul_apply_two, eDi, hN, hD]
    simp

/-- In a frame of a hyperbolic matrix the other matrices of the group have no zero on the
diagonal: none exchanges an end of the axis with the other. -/
theorem diagonal_entries_ne_zero {B : Subgroup SL(2, ℝ)}
    (hB : ∀ M ∈ B, M = 1 ∨ M = -1 ∨ 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) (hg : g ∈ B)
    (hL : 1 < |L|)
    (hD : ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L, 0; 0, L⁻¹]) {b : SL(2, ℝ)}
    (hb : b ∈ B)
    {p q r t : ℝ} (hN : ((P⁻¹ * b * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![p, q; r, t]) :
        p ≠ 0 ∧ t ≠ 0 := by
  by_contra h
  rw [not_and_or, not_not, not_not] at h
  have hdet : p * t - q * r = 1 := by
    have h' := (P⁻¹ * b * P : SL(2, ℝ)).2
    rw [hN, Matrix.det_fin_two] at h'
    simpa using h'
  have hL0 : L ≠ 0 := fun h => by simp [h] at hL; linarith
  have hLL : L - L⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : L * L = 1 := by nth_rw 2 [h]; exact mul_inv_cancel₀ hL0
    nlinarith [abs_mul_abs_self L]
  have hc : ((P⁻¹ * (b * g * b⁻¹) * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![p * L * t - q * L⁻¹ * r, -(p * q * (L - L⁻¹)); r * t * (L - L⁻¹),
        -(r * L * q) + t * L⁻¹ * p] := by
    rw [show P⁻¹ * (b * g * b⁻¹) * P =
      (P⁻¹ * b * P) * (P⁻¹ * g * P) * (P⁻¹ * b * P)⁻¹ by group, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul _ (P⁻¹ * g * P), coe_inv_two, hN, hD]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two] <;> ring
  obtain ⟨c1, c2⟩ := offDiag_eq_zero_of_mem hB hg (B.mul_mem (B.mul_mem hb hg) (B.inv_mem hb)) hL hD
    (by rw [hc]; rcases h with h | h <;> simp [h])
  rw [hc] at c1 c2
  have d1 : p * q = 0 := (mul_eq_zero.1 (by simpa using c1)).resolve_right hLL
  have d2 : r * t = 0 := (mul_eq_zero.1 (by simpa using c2)).resolve_right hLL
  have h00 : p = 0 ∧ t = 0 := by
    rcases h with h | h <;> simp [h] at hdet
    · exact ⟨h, (mul_eq_zero.1 d2).resolve_left fun h' => by simp [h'] at hdet⟩
    · exact ⟨(mul_eq_zero.1 d1).resolve_right fun h' => by simp [h'] at hdet, h⟩
  have htr : (b : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
    rw [show b = P * (P⁻¹ * b * P) * P⁻¹ by group, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
      show P⁻¹ * (P * (P⁻¹ * b * P)) = P⁻¹ * b * P by group, hN, Matrix.trace_fin_two, h00.1, h00.2]
    simp
  rcases hB b hb with rfl | rfl | h'
  · simp at htr
  · simp at htr
  · rw [htr] at h'; norm_num at h'

/-- The product of the four lower left entries is not negative. -/
theorem lowerLeft_mul_nonneg {B : Subgroup SL(2, ℝ)}
    (hB : ∀ M ∈ B, M = 1 ∨ M = -1 ∨ 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) (hg : g ∈ B)
    (hL : 1 < |L|)
    (hD : ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L, 0; 0, L⁻¹])
    (hg0 : g 1 0 ≠ 0)
    (hmin : ∀ x ∈ B, |g 1 0| ≤ |(x * g * x⁻¹ : SL(2, ℝ)) 1 0|)
    (hN : ∀ x ∈ B, ∀ p q r t, ((P⁻¹ * x * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![p, q; r, t] →
      0 ≤ p * q * r * t)
    (hprim : ∀ x ∈ B, ∀ a, ((P⁻¹ * x * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![a, 0; 0, a⁻¹] →
      a ^ 2 = 1 ∨ L ^ 2 ≤ a ^ 2 ∨ a ^ 2 * L ^ 2 ≤ 1)
    {b : SL(2, ℝ)} (hb : b ∈ B) :
    0 ≤ b 1 0 * (b * g : SL(2, ℝ)) 1 0 *
      ((g⁻¹ * b : SL(2, ℝ)) 1 0 * (g⁻¹ * b * g : SL(2, ℝ)) 1 0) := by
  have hL0 : L ≠ 0 := fun h => by simp [h] at hL; linarith
  have hLL : L - L⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : L * L = 1 := by nth_rw 2 [h]; exact mul_inv_cancel₀ hL0
    nlinarith [abs_mul_abs_self L]
  obtain ⟨p, q, r, t, hb'⟩ : ∃ p q r t,
      ((P⁻¹ * b * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![p, q; r, t] :=
    ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  have hdet : p * t - q * r = 1 := by
    have h' := (P⁻¹ * b * P : SL(2, ℝ)).2
    rw [hb', Matrix.det_fin_two] at h'
    simpa using h'
  obtain ⟨e1, e2, e3, e4⟩ := lowerLeft_four hD b hb'
  rw [e1, e2, e3, e4, show L⁻¹ * p * L = p by field_simp, show L * t * L⁻¹ = t by field_simp]
  obtain ⟨hp, ht⟩ := diagonal_entries_ne_zero hB hg hL hD hb hb'
  rcases (hN b hb p q r t hb').lt_or_eq with hpos | hzero
  · have e0 : g 1 0 = P 1 0 * P 1 1 * (L - L⁻¹) := by
      conv_lhs => rw [show g = P * (P⁻¹ * g * P) * P⁻¹ by group]
      simp [lowerLeft_conj, hD]
    obtain ⟨hh, hk⟩ := mul_ne_zero_iff.1
      (show P 1 0 * P 1 1 ≠ 0 from fun h => hg0 (by rw [e0, h, zero_mul]))
    have hrow : ∀ x ∈ B, ∀ n00 n01 n10 n11,
        ((P⁻¹ * x * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![n00, n01; n10, n11] →
        |P 1 0 * P 1 1| ≤
          |(P 1 0 * n00 + P 1 1 * n10) * (P 1 0 * n01 + P 1 1 * n11)| := by
      intro x hx n00 n01 n10 n11 hn
      have h := hmin x hx
      rw [show x * g * x⁻¹ = (P * (P⁻¹ * x * P)) * (P⁻¹ * g * P) * (P * (P⁻¹ * x * P))⁻¹ by group,
        e0, lowerLeft_conj] at h
      simp only [Matrix.SpecialLinearGroup.coe_mul P, mul_apply_two, hn, hD] at h
      simp [abs_mul] at h
      rw [abs_mul, abs_mul]
      exact le_of_mul_le_mul_right h (abs_pos.2 hLL)
    have hgi := B.inv_mem hg
    have hbi := B.inv_mem hb
    have eDi : (((P⁻¹ * g * P)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L⁻¹, 0; 0, L] := by
      rw [coe_inv_two, hD]; simp
    have hb'i : (((P⁻¹ * b * P)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![t, -q; -r, p] := by
      rw [coe_inv_two, hb']; simp
    have t1 := hrow b hb p q r t hb'
    have t2 := hrow (g⁻¹ * b) (B.mul_mem hgi hb) (L⁻¹ * p) (L⁻¹ * q) (L * r) (L * t) (by
      rw [show P⁻¹ * (g⁻¹ * b) * P = (P⁻¹ * g * P)⁻¹ * (P⁻¹ * b * P) by group,
        Matrix.SpecialLinearGroup.coe_mul, eDi, hb']
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two])
    have t3 := hrow b⁻¹ hbi t (-q) (-r) p (by
      rw [show P⁻¹ * b⁻¹ * P = (P⁻¹ * b * P)⁻¹ by group, hb'i])
    have t4 := hrow (g⁻¹ * b⁻¹) (B.mul_mem hgi hbi) (L⁻¹ * t) (L⁻¹ * -q) (L * -r) (L * p) (by
      rw [show P⁻¹ * (g⁻¹ * b⁻¹) * P = (P⁻¹ * g * P)⁻¹ * (P⁻¹ * b * P)⁻¹ by group,
        Matrix.SpecialLinearGroup.coe_mul, eDi, hb'i]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two])
    rw [four_mul_eq_chordValue p q r t L hh hk hL0]
    generalize P 1 0 = h at hh hk t1 t2 t3 t4 ⊢
    generalize P 1 1 = k at hh hk t1 t2 t3 t4 ⊢
    refine mul_nonneg (by positivity) (chordValue_mul_nonneg ?_ ?_ one_pos (by positivity) one_pos
      (by positivity) ?_ ?_ ?_ ?_)
    · field_simp
      linear_combination hdet
    · refine hpos.trans_le (le_of_eq ?_)
      field_simp
    · simpa using le_abs_of_row_le (e := 1) (e' := 1) p q r t hh hk (one_mul 1) (by simpa using t1)
    · exact le_abs_of_row_le p q r t hh hk (inv_mul_cancel₀ hL0) t2
    · have := le_abs_of_row_le (h := k) (k := h) (e := 1) (e' := 1) (-r) p t (-q) hk hh (one_mul 1)
        (by rw [mul_comm k h]; refine t3.trans (le_of_eq (congrArg _ ?_)); ring)
      refine (le_of_eq (one_pow 2).symm).trans (this.trans (le_of_eq ?_))
      refine congrArg _ ?_
      field_simp
      ring
    · have := le_abs_of_row_le (h := k) (k := h) (e := L) (e' := L⁻¹) (-r) p t (-q) hk hh
        (mul_inv_cancel₀ hL0)
        (by rw [mul_comm k h]; refine t4.trans (le_of_eq (congrArg _ ?_)); ring)
      refine this.trans (le_of_eq ?_)
      refine congrArg _ ?_
      field_simp
      ring
  · have hqr : q * r = 0 := by
      have h : p * t * (q * r) = 0 := by linear_combination -hzero
      exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hp ht)
    obtain ⟨h01, h10⟩ := offDiag_eq_zero_of_mem hB hg hb hL hD (by rw [hb']; simpa using hqr)
    rw [hb'] at h01 h10
    simp at h01 h10
    subst h01 h10
    obtain rfl : t = p⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
    have hL1 : 1 ≤ L ^ 2 := by nlinarith [sq_abs L]
    refine (four_mul_nonneg_of_diagonal (P 1 0 * P 1 1) hp hL0 hL1 (hprim b hb p hb')).trans
      (le_of_eq ?_)
    ring

end LowDimensionalTopology.Lerf
