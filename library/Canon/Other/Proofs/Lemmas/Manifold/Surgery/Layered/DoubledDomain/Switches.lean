import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turns of a curve read at the changes of sign of a coordinate

Let a curve in the punctured plane, with a continuous logarithm, have a first coordinate which
vanishes at given times and is alternately positive and negative between them. The turns of the
curve are found from the signs of the second coordinate at those times, and every number of turns
up to half their number occurs for some choice of signs.

## Main results

* `four_mul_turns_eq`: the turns from the signs;
* `exists_switchSigns`: signs with given turns.
-/

noncomputable section

open Set Real

namespace Canon

/-- Between two zeros of the first coordinate, where it has the sign `(-1) ^ j`, the angle rises
by a half turn in that sense if the second coordinate changes from negative to positive. -/
theorem angle_sub_eq_of_sign {θ : ℝ → ℝ} (hθ : Continuous θ) {a b : ℝ} (hab : a < b) (j : ℕ)
    {σa σb : ℤ} (ha : cos (θ a) = 0) (hb : cos (θ b) = 0)
    (hσa : 0 < (σa : ℝ) * sin (θ a)) (hσb : 0 < (σb : ℝ) * sin (θ b))
    (hσa1 : σa = 1 ∨ σa = -1) (hσb1 : σb = 1 ∨ σb = -1)
    (hpos : ∀ t ∈ Ioo a b, 0 < (-1 : ℝ) ^ j * cos (θ t)) :
    θ b - θ a = (-1) ^ j * (π / 2) * ((σb : ℝ) - σa) := by
  set u := (a + b) / 2 with hu
  have huI : u ∈ Ioo a b := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  set m := ⌊(θ u + π / 2) / π⌋ with hm
  have h1 : (m : ℝ) * π ≤ θ u + π / 2 := (le_div_iff₀ pi_pos).1 (Int.floor_le _)
  have h2 : θ u + π / 2 < ((m : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).1 (Int.lt_floor_add_one _)
  have hne : ∀ n : ℤ, ∀ t ∈ Ioo a b, θ t ≠ n * π + π / 2 := fun n t ht e => by
    have := hpos t ht
    rw [e, cos_add_pi_div_two, sin_int_mul_pi] at this
    simp at this
  -- the angle stays between two odd multiples of a quarter turn
  have hin : ∀ t ∈ Ioo a b, θ t ∈ Ioo ((m : ℝ) * π - π / 2) ((m : ℝ) * π + π / 2) := by
    intro t ht
    have hsub : uIcc u t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset huI ht
    have hlo : (m : ℝ) * π - π / 2 = ((m - 1 : ℤ) : ℝ) * π + π / 2 := by push_cast; ring
    have hu1 : (m : ℝ) * π - π / 2 < θ u := by
      refine lt_of_le_of_ne (by linarith) fun e => hne (m - 1) u huI ?_
      rw [← hlo, e]
    have hu2 : θ u < (m : ℝ) * π + π / 2 := by
      rw [add_mul, one_mul] at h2
      linarith
    constructor
    · by_contra hc
      obtain ⟨x, hx, hxe⟩ := intermediate_value_uIcc hθ.continuousOn
        (mem_uIcc.2 (.inr ⟨not_lt.1 hc, hu1.le⟩) : (m : ℝ) * π - π / 2 ∈ uIcc (θ u) (θ t))
      exact hne (m - 1) x (hsub hx) (hxe.trans hlo)
    · by_contra hc
      obtain ⟨x, hx, hxe⟩ := intermediate_value_uIcc hθ.continuousOn
        (mem_uIcc.2 (.inl ⟨hu2.le, not_lt.1 hc⟩) : (m : ℝ) * π + π / 2 ∈ uIcc (θ u) (θ t))
      exact hne m x (hsub hx) hxe
  -- the parity of the half turn is that of the index
  have hsign : (-1 : ℝ) ^ j = (-1) ^ m := by
    have h := hin u huI
    have hc : 0 < cos (θ u - m * π) :=
      cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [cos_sub_int_mul_pi] at hc
    have := hpos u huI
    rcases neg_one_pow_eq_or ℝ j with e | e <;>
      rcases Int.even_or_odd m with f | f <;>
      simp only [e, f.neg_one_zpow] at hc this ⊢ <;> linarith
  -- an end is a quarter turn off the middle, on the side of its sign
  have hend : ∀ (x : ℝ) (σ : ℤ), x ∈ closure (Ioo a b) → cos (θ x) = 0 →
      0 < (σ : ℝ) * sin (θ x) → σ = 1 ∨ σ = -1 →
      θ x = m * π + (-1) ^ j * (π / 2) * σ := by
    intro x σ hx hc hs hσ
    have hm' : θ x ∈ Icc ((m : ℝ) * π - π / 2) ((m : ℝ) * π + π / 2) := by
      rw [← closure_Ioo (by linarith [pi_pos] : (m : ℝ) * π - π / 2 ≠ (m : ℝ) * π + π / 2)]
      exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hin t ht)
        (image_closure_subset_closure_image hθ ⟨x, hx, rfl⟩)
    have hends : θ x = m * π + π / 2 ∨ θ x = m * π - π / 2 := by
      by_contra hcon
      push Not at hcon
      have hp : 0 < cos (θ x - m * π) := cos_pos_of_mem_Ioo
        ⟨by linarith [lt_of_le_of_ne hm'.1 (Ne.symm hcon.2)],
          by linarith [lt_of_le_of_ne hm'.2 hcon.1]⟩
      rw [cos_sub_int_mul_pi, hc, mul_zero] at hp
      exact lt_irrefl 0 hp
    rw [hsign]
    rcases hends with e | e <;> rw [e] at hs ⊢ <;> rcases hσ with rfl | rfl <;>
      rcases Int.even_or_odd m with f | f <;>
      simp only [sin_add_pi_div_two, sin_sub_pi_div_two, cos_int_mul_pi, f.neg_one_zpow,
        Int.cast_one, Int.cast_neg] at hs ⊢ <;> linarith
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  rw [hend a σa (hcl ▸ left_mem_Icc.2 hab.le) ha hσa hσa1,
    hend b σb (hcl ▸ right_mem_Icc.2 hab.le) hb hσb hσb1]
  ring

/-- The turns of the curve `(z, w)` from the signs `σ` of `w` at the times `T` where `z` changes
its sign. -/
theorem four_mul_turns_eq {z w : ℝ → ℝ} {l : ℝ → ℂ} (hl : Continuous l)
    (hexp : ∀ t, Complex.exp (l t) = (z t : ℂ) + (w t : ℂ) * Complex.I) {k : ℤ}
    (hk : ∀ t, l (t + 1) = l t + k * (2 * π * Complex.I)) {N : ℕ} {T : ℕ → ℝ} {σ : ℕ → ℤ}
    (hT : ∀ j < N, T j < T (j + 1)) (hN : T N = T 0 + 1)
    (hz : ∀ j < N, ∀ t ∈ Ioo (T j) (T (j + 1)), 0 < (-1 : ℝ) ^ j * z t)
    (hz0 : ∀ j ≤ N, z (T j) = 0) (hw : ∀ j ≤ N, 0 < (σ j : ℝ) * w (T j))
    (hσ : ∀ j ≤ N, σ j = 1 ∨ σ j = -1) :
    4 * k = ∑ j ∈ Finset.range N, (-1) ^ j * (σ (j + 1) - σ j) := by
  set θ : ℝ → ℝ := fun t => (l t).im with hθ
  have hre : ∀ t, z t = Real.exp (l t).re * cos (θ t) ∧ w t = Real.exp (l t).re * sin (θ t) :=
    fun t => by
      have := hexp t
      simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im] at this
      exact ⟨this.1.symm, this.2.symm⟩
  have hpos : ∀ {x t : ℝ}, 0 < x * (Real.exp (l t).re * cos (θ t)) → 0 < x * cos (θ t) :=
    fun {x t} h => by
      rw [mul_left_comm] at h
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h
  have hstep : ∀ j < N, θ (T (j + 1)) - θ (T j) =
      (-1) ^ j * (π / 2) * ((σ (j + 1) : ℝ) - σ j) := by
    intro j hj
    have hs : ∀ i ≤ N, 0 < (σ i : ℝ) * sin (θ (T i)) := fun i hi => by
      have h := hw i hi
      rw [(hre _).2, mul_left_comm] at h
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h
    have hc : ∀ i ≤ N, cos (θ (T i)) = 0 := fun i hi => by
      have h := hz0 i hi
      rw [(hre _).1] at h
      exact (mul_eq_zero.1 h).resolve_left (Real.exp_ne_zero _)
    exact angle_sub_eq_of_sign (Complex.continuous_im.comp hl) (hT j hj) j (hc j hj.le)
      (hc (j + 1) hj) (hs j hj.le) (hs (j + 1) hj) (hσ j hj.le) (hσ (j + 1) hj)
      fun t ht => hpos ((hre t).1 ▸ hz j hj t ht)
  have hsum : (k : ℝ) * (2 * π) =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (π / 2) * ((σ (j + 1) : ℝ) - σ j) := by
    rw [← Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.1 hj),
      Finset.sum_range_sub (fun j => θ (T j)), hN, hθ]
    simp [hk]
  have : (4 * k : ℝ) = ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * ((σ (j + 1) : ℝ) - σ j) := by
    refine mul_left_cancel₀ (pi_div_two_pos.ne') ?_
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (hsum.trans (Finset.sum_congr rfl fun j _ => by ring))
    ring
  exact_mod_cast this

/-- Alternating sums of rises over pairs of steps. -/
theorem sum_range_two_mul_alternating (σ : ℕ → ℤ) (p : ℕ) :
    ∑ j ∈ Finset.range (2 * p), (-1) ^ j * (σ (j + 1) - σ j) =
      ∑ m ∈ Finset.range p, (2 * σ (2 * m + 1) - σ (2 * m) - σ (2 * m + 2)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    simp [pow_succ, pow_mul]
    ring

/-- Among `p` pairs of switches some signs give any number of turns up to `p`. -/
theorem exists_switchSigns {p : ℕ} {K : ℤ} (hK : |K| ≤ p) :
    ∃ σ : ℕ → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) ∧ σ (2 * p) = σ 0 ∧
      ∑ j ∈ Finset.range (2 * p), (-1) ^ j * (σ (j + 1) - σ j) = 4 * K := by
  set e : ℤ := if 0 < K then -1 else 1 with he
  have he1 : e = 1 ∨ e = -1 := by rw [he]; split_ifs <;> simp
  refine ⟨fun j => if j % 2 = 1 ∧ j / 2 < K.natAbs then -e else e, fun j => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> rcases he1 with h | h <;> simp [h]
  · simp
  refine (sum_range_two_mul_alternating
    (fun j => if j % 2 = 1 ∧ j / 2 < K.natAbs then -e else e) p).trans ?_
  have hK' : K.natAbs ≤ p := by rw [← Int.natCast_natAbs] at hK; exact_mod_cast hK
  have h : ∀ m ∈ Finset.range p,
      (2 * (if (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 < K.natAbs then -e else e) -
        (if 2 * m % 2 = 1 ∧ 2 * m / 2 < K.natAbs then -e else e) -
        if (2 * m + 2) % 2 = 1 ∧ (2 * m + 2) / 2 < K.natAbs then -e else e) =
      if m < K.natAbs then -4 * e else 0 := fun m _ => by
    rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show 2 * m % 2 = 0 by omega, show (2 * m + 2) % 2 = 0 by omega]
    split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const,
    show (Finset.range p).filter (fun m => m < K.natAbs) = Finset.range K.natAbs by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega]
  simp only [Finset.card_range, he, nsmul_eq_mul]
  split_ifs <;> omega

end Canon
