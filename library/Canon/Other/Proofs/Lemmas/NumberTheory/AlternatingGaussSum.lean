import Canon.Other.Proofs.Lemmas.NumberTheory.AlternatingGaussSum.Fourier
import Canon.Other.Proofs.Lemmas.NumberTheory.AlternatingGaussSum.Selection

/-!
# A weighted quadratic exponential sum never vanishes

For odd `b = 2 m + 1 ≥ 3` and every residue `a` the sum of `(-1)^t t ζ^(a t² + t)`, over `|t| ≤ m`
and `ζ = exp (2 π i / b)`, is not zero. A vanishing sum vanishes at all conjugates of `ζ`, and in
the Fourier expansion of the weight one frequency outweighs all the others: for `a` not prime to
`b` at a single conjugate, and otherwise after the conjugates are combined so that only the
frequencies `κ` with `κ² ≡ 1` modulo a large divisor of `b` survive.

## Main results

* `Canon.AlternatingGaussSum.sum_neg_one_pow_mul_stdAddChar_ne_zero`
-/

noncomputable section

open Finset ZMod
open scoped ZMod

namespace Canon.AlternatingGaussSum

variable {b : ℕ} [NeZero b]

/-- Not vanishing for `a` not prime to `b`. -/
theorem sum_ne_zero_of_not_isUnit (hb : Odd b) (h3 : 3 ≤ b) {a : ZMod b} (ha : ¬IsUnit a) :
    ∑ x, (alternating x : ℂ) * stdAddChar (a * x ^ 2 + x) ≠ 0 := fun h => by
  have h2 := two_mul_half hb
  set u : (ZMod b)ˣ := -(IsUnit.of_mul_eq_one_right _ h2).unit
  have hu : (u : ZMod b) = -half b := by simp [u]
  have hs := sum_coeff_mul_quadSum_eq_zero h u
  rw [sum_eq_sum_oddBelow hb _ (by rw [coeff_zero hb, zero_mul]),
    ← add_sum_erase _ _ (one_mem_oddBelow (by omega : 1 < b))] at hs
  set A := (u : ZMod b) * a
  have hlast : quadSum A ((u : ZMod b) + -(half b * (1 : ℕ))) = 0 := by
    refine (quadSum_eq_zero_or hb _ _).resolve_right fun ⟨w, hw⟩ => ha ?_
    refine IsUnit.of_mul_eq_one w ?_
    simp only [A, hu, Nat.cast_one, mul_one] at hw
    linear_combination -hw + (1 - a * w) * h2
  have hfirst : quadSum A ((u : ZMod b) + half b * (1 : ℕ)) = quadSum A 0 := by simp [hu]
  rw [hfirst, hlast, mul_zero, add_zero, add_eq_zero_iff_eq_neg] at hs
  have hn := congrArg norm hs
  rw [norm_mul, norm_neg, norm_coeff hb (one_mem_oddBelow (by omega))] at hn
  have hle : weight b 1 * ‖quadSum A 0‖ ≤
      2 * (∑ κ ∈ (oddBelow b).erase 1, weight b κ) * ‖quadSum A 0‖ := by
    rw [hn, mul_sum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun κ hκ => (norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, coeff_neg hb, norm_neg, norm_coeff hb (mem_of_mem_erase hκ)]
    have hw := weight_nonneg (three_le_of_mem_erase hκ).2.1
    calc _ ≤ weight b κ * ‖quadSum A 0‖ + weight b κ * ‖quadSum A 0‖ := by
          gcongr <;> exact norm_quadSum_le hb _ _
      _ = _ := by ring
  exact not_le.2 (two_mul_sum_weight_lt h3 hb)
    (le_of_mul_le_mul_right hle (norm_pos_iff.2 (quadSum_zero_ne_zero hb A)))

/-- Not vanishing for `a` prime to `b`. -/
theorem sum_ne_zero_of_isUnit (hb : Odd b) (h3 : 3 ≤ b) (a : (ZMod b)ˣ) :
    ∑ x, (alternating x : ℂ) * stdAddChar ((a : ZMod b) * x ^ 2 + x) ≠ 0 := fun h => by
  have h2 := two_mul_half hb
  set h' : (ZMod b)ˣ := (IsUnit.of_mul_eq_one_right _ h2).unit
  have hh : (h' : ZMod b) = half b := rfl
  set c : (ZMod b)ˣ := h' * h' * a⁻¹ with hc
  have h4 : (c : ZMod b) * a = half b * half b := by
    rw [hc, Units.val_mul, Units.inv_mul_cancel_right, Units.val_mul, hh]
  set φ : ZMod b → ℂ := fun x => coeff (half b * x) * stdAddChar (-((c : ZMod b) * x))
  have hrel : ∀ v : (ZMod b)ˣ, ∑ x, φ x * stdAddChar ((v : ZMod b) * x ^ 2) = 0 := by
    intro v
    set u : (ZMod b)ˣ := -(c * h' * h' * v⁻¹)
    have huv : (u : ZMod b) * v = -((c : ZMod b) * half b * half b) := by
      simp [u, hh, mul_assoc]
    have hs := sum_coeff_mul_quadSum_eq_zero h u
    set A := (u : ZMod b) * a
    rw [← Equiv.sum_comp h'.mulLeft] at hs
    have hterm : ∀ x : ZMod b, coeff (half b * x) * quadSum A ((u : ZMod b) + half b * x) =
        stdAddChar (-((c : ZMod b) * (u : ZMod b))) * quadSum A 0 *
          (φ x * stdAddChar ((v : ZMod b) * x ^ 2)) := fun x => by
      set w := ((u : ZMod b) + half b * x) * half b * ((u * a)⁻¹ : (ZMod b)ˣ)
      have hua : A * ((u * a)⁻¹ : (ZMod b)ˣ) = 1 := by
        simp only [A]
        rw [← Units.val_mul u a, Units.mul_inv]
      have hw : 2 * A * w = (u : ZMod b) + half b * x := by
        simp only [w]
        linear_combination ((u : ZMod b) + half b * x) * (2 * half b) * hua +
          ((u : ZMod b) + half b * x) * h2
      rw [← hw, quadSum_two_mul_mul]
      have he : -(A * w ^ 2) = -((c : ZMod b) * (u : ZMod b)) +
          (-((c : ZMod b) * x) + v * x ^ 2) := by
        refine (IsUnit.mul_right_inj (u * a).isUnit).1 ?_
        rw [Units.val_mul]
        simp only [w, A] at hua ⊢
        linear_combination -((((u : ZMod b) + half b * x) * half b) ^ 2 *
            (A * ((u * a)⁻¹ : (ZMod b)ˣ) + 1)) * hua +
          ((u : ZMod b) ^ 2 + u * x) * h4 - ((a : ZMod b) * x ^ 2) * huv +
          ((half b) ^ 2 * x ^ 2) * h4 - (half b * half b * u * x) * h2
      rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      simp only [φ]
      ring
    simp only [Units.mulLeft_apply, hh, hterm, ← mul_sum] at hs
    exact (mul_eq_zero.1 hs).resolve_left (mul_ne_zero
      (fun e => one_ne_zero ((AddChar.norm_apply _ _).symm.trans
        ((congrArg norm e).trans norm_zero)))
      (quadSum_zero_ne_zero hb A))
  obtain ⟨σ, hσ1, hσle, hσsupp, hσrel⟩ := exists_selection hb
  have hs := hσrel φ hrel
  rw [← Equiv.sum_comp (IsUnit.of_mul_eq_one _ h2).unit.mulLeft] at hs
  simp only [Units.mulLeft_apply, IsUnit.unit_spec] at hs
  rw [sum_eq_sum_oddBelow hb _ (by simp [φ, coeff_zero hb]),
    ← add_sum_erase _ _ (one_mem_oddBelow (by omega : 1 < b))] at hs
  have hx : ∀ κ : ℕ, (2 : ZMod b) * (half b * κ) = κ ∧ (2 : ZMod b) * (-(half b * κ)) = -κ :=
    fun κ => ⟨by linear_combination (κ : ZMod b) * h2, by linear_combination -(κ : ZMod b) * h2⟩
  set δ : ℕ → ℂ := fun κ =>
    stdAddChar (-((c : ZMod b) * (κ : ZMod b))) - stdAddChar ((c : ZMod b) * (κ : ZMod b))
  have hpair : ∀ κ : ℕ, φ (2 * (half b * κ)) * σ ((2 * (half b * κ)) ^ 2) +
      φ (2 * -(half b * κ)) * σ ((2 * -(half b * κ)) ^ 2) =
        coeff (half b * (κ : ZMod b)) * δ κ * σ ((κ : ZMod b) ^ 2) := fun κ => by
    simp only [(hx κ).1, (hx κ).2, φ, δ, neg_sq, mul_neg, coeff_neg hb, neg_neg]
    ring
  simp only [hpair] at hs
  simp only [Nat.cast_one, one_pow, hσ1, mul_one] at hs
  rw [add_eq_zero_iff_eq_neg] at hs
  have hn := congrArg norm hs
  rw [norm_neg, norm_mul] at hn
  have h1 := norm_coeff hb (one_mem_oddBelow (by omega : 1 < b))
  rw [Nat.cast_one, mul_one] at h1
  rw [h1] at hn
  have hδ : δ 1 ≠ 0 := fun e => by
    simp only [δ, Nat.cast_one, mul_one, sub_eq_zero, injective_stdAddChar.eq_iff] at e
    have : (1 : ZMod b) = 0 := by
      have hcc : (c : ZMod b) * ((c⁻¹ : (ZMod b)ˣ) : ZMod b) = 1 := c.mul_inv
      linear_combination (-half b * ((c⁻¹ : (ZMod b)ˣ) : ZMod b)) * e - hcc -
        ((c : ZMod b) * ((c⁻¹ : (ZMod b)ˣ) : ZMod b)) * h2
    have hfact : Fact (1 < b) := ⟨by omega⟩
    exact one_ne_zero this
  have hδle : ∀ κ : ℕ, ‖δ κ‖ ≤ κ * ‖δ 1‖ := fun κ => by
    have e : ∀ y : ZMod b, stdAddChar (y * (κ : ZMod b)) = stdAddChar y ^ κ := fun y => by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
    simp only [δ, Nat.cast_one, mul_one, ← neg_mul, e]
    rw [← geom_sum₂_mul, norm_mul]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    simp
  have hle : weight b 1 * ‖δ 1‖ ≤ (∑ κ ∈ ((oddBelow b).erase 1).filter
      (fun κ => reduced b ∣ κ ^ 2 - 1), (κ : ℝ) * weight b κ) * ‖δ 1‖ := by
    rw [hn, sum_filter, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun κ hκ => ?_)
    have h := three_le_of_mem_erase hκ
    have hw := weight_nonneg h.2.1
    split_ifs with hd
    · rw [norm_mul, norm_mul, norm_coeff hb (mem_of_mem_erase hκ)]
      calc weight b κ * ‖δ κ‖ * ‖σ ((κ : ZMod b) ^ 2)‖
          ≤ weight b κ * (κ * ‖δ 1‖) * 1 := by
            gcongr
            · exact hδle κ
            · exact hσle _
        _ = _ := by ring
    · rw [show σ ((κ : ZMod b) ^ 2) = 0 from
        by_contra fun e => hd (hσsupp κ (by omega) e)]
      simp
  exact not_le.2 (sum_mul_weight_lt h3 hb (reduced_dvd b) (dvd_reduced_sq b))
    (le_of_mul_le_mul_right hle (norm_pos_iff.2 hδ))

/-- The sum of `(-1)^t t ζ^(a t² + t)` over `|t| ≤ m`, `ζ` the standard root of unity of order
`2 m + 1`, is not zero. -/
theorem sum_neg_one_pow_mul_stdAddChar_ne_zero (m : ℕ) (hm : 0 < m) (a : ZMod (2 * m + 1)) :
    ∑ t ∈ Icc (-(m : ℤ)) m,
      (-1 : ℂ) ^ t.natAbs * t *
        stdAddChar (a * (t : ZMod (2 * m + 1)) ^ 2 + (t : ZMod (2 * m + 1))) ≠ 0 := by
  have hb : Odd (2 * m + 1) := ⟨m, rfl⟩
  have h : ∑ x : ZMod (2 * m + 1), (alternating x : ℂ) * stdAddChar (a * x ^ 2 + x) ≠ 0 := by
    by_cases ha : IsUnit a
    · exact sum_ne_zero_of_isUnit hb (by omega) ha.unit
    · exact sum_ne_zero_of_not_isUnit hb (by omega) ha
  refine (ne_of_eq_of_ne ?_ h)
  refine sum_bij' (fun t _ => (t : ZMod (2 * m + 1))) (fun x _ => x.valMinAbs)
    (fun t _ => mem_univ _) (fun x _ => ?_) (fun t ht => ?_) (fun x _ => coe_valMinAbs x)
    fun t ht => ?_
  · have := natAbs_valMinAbs_le x
    rw [Finset.mem_Icc]
    omega
  all_goals
    have e : (t : ZMod (2 * m + 1)).valMinAbs = t := by
      rw [Finset.mem_Icc] at ht
      exact (valMinAbs_spec _ _).2 ⟨rfl, by push_cast; omega, by push_cast; omega⟩
  · exact e
  · rw [alternating, e]
    push_cast
    ring

end Canon.AlternatingGaussSum

end
