import Canon.Other.Proofs.Lemmas.NumberTheory.AlternatingGaussSum.Dominance
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The Fourier expansion of an alternating quadratic exponential sum

The weight `(-1)^t t` on the residues of `|t| ≤ m` modulo `b = 2 m + 1` has Fourier coefficients of
moduli `cos x / (2 sin² x)`, so a vanishing sum of it against `ζ^(a t² + t)`, which vanishes at all
conjugates, gives linear relations between quadratic exponential sums.

## Main results

* `Canon.AlternatingGaussSum.norm_coeff`
* `Canon.AlternatingGaussSum.sum_coeff_mul_quadSum_eq_zero`
-/

noncomputable section

open Finset ZMod
open scoped ZMod

namespace Canon.AlternatingGaussSum

variable {b : ℕ} [NeZero b]

/-- The quadratic exponential sum. -/
def quadSum (A B : ZMod b) : ℂ := ∑ t, stdAddChar (A * t ^ 2 + B * t)

theorem quadSum_two_mul_mul (A w : ZMod b) :
    quadSum A (2 * A * w) = stdAddChar (-(A * w ^ 2)) * quadSum A 0 := by
  rw [quadSum, quadSum, mul_sum, ← Equiv.sum_comp (Equiv.subRight w)]
  refine sum_congr rfl fun t _ => ?_
  rw [← AddChar.map_add_eq_mul, Equiv.subRight_apply]
  congr 1
  ring

theorem quadSum_eq_zero_or (hb : Odd b) (A B : ZMod b) :
    quadSum A B = 0 ∨ ∃ w, 2 * A * w = B := by
  set d := Nat.gcd A.val b
  have hdb : d ∣ b := Nat.gcd_dvd_right _ _
  have h2 : IsUnit (2 : ZMod b) := by
    rw [show (2 : ZMod b) = ((2 : ℕ) : ZMod b) by norm_num, isUnit_iff_coprime]
    exact Nat.coprime_two_left.2 hb
  have hd : (d : ZMod b) = A * (Nat.gcdA A.val b : ZMod b) := by
    have h := congrArg (Int.cast : ℤ → ZMod b) (Nat.gcd_eq_gcd_ab A.val b)
    push_cast at h
    rwa [natCast_self, zero_mul, add_zero, natCast_zmod_val] at h
  by_cases hB : d ∣ B.val
  · refine Or.inr ?_
    obtain ⟨k, hk⟩ := hB
    refine ⟨((h2.unit⁻¹ : (ZMod b)ˣ) : ZMod b) * (Nat.gcdA A.val b : ZMod b) * k, ?_⟩
    calc 2 * A * (((h2.unit⁻¹ : (ZMod b)ˣ) : ZMod b) * (Nat.gcdA A.val b : ZMod b) * k)
        = 2 * ((h2.unit⁻¹ : (ZMod b)ˣ) : ZMod b) * (A * (Nat.gcdA A.val b : ZMod b)) * k := by ring
      _ = ((d * k : ℕ) : ZMod b) := by rw [h2.mul_val_inv, ← hd]; push_cast; ring
      _ = B := by rw [← hk, natCast_zmod_val]
  · refine Or.inl ?_
    set s : ZMod b := ((b / d : ℕ) : ZMod b)
    have hAs : A * s = 0 := by
      rw [← natCast_zmod_val A, ← Nat.cast_mul, natCast_eq_zero_iff _ b]
      obtain ⟨j, hj⟩ : d ∣ A.val := Nat.gcd_dvd_left _ _
      exact ⟨j, by rw [hj, mul_comm d j, mul_assoc, Nat.mul_div_cancel' hdb, mul_comm]⟩
    have hBs : B * s ≠ 0 := fun h => hB <| by
      rw [← natCast_zmod_val B, ← Nat.cast_mul, natCast_eq_zero_iff _ b] at h
      have hq : 0 < b / d :=
        Nat.div_pos (Nat.le_of_dvd (NeZero.pos b) hdb) (Nat.pos_of_dvd_of_pos hdb (NeZero.pos b))
      exact Nat.dvd_of_mul_dvd_mul_right hq (by rwa [Nat.mul_div_cancel' hdb])
    have h : quadSum A B = stdAddChar (B * s) * quadSum A B := by
      conv_lhs => rw [quadSum, ← Equiv.sum_comp (Equiv.addRight s)]
      rw [quadSum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
      congr 1
      linear_combination (2 * t + s) * hAs
    have hne : stdAddChar (B * s) ≠ (1 : ℂ) := by
      rw [← (stdAddChar (N := b)).map_zero_eq_one]
      exact injective_stdAddChar.ne hBs
    by_contra h0
    exact hne ((mul_eq_right₀ h0).1 h.symm)

theorem norm_quadSum_le (hb : Odd b) (A B : ZMod b) : ‖quadSum A B‖ ≤ ‖quadSum A 0‖ := by
  rcases quadSum_eq_zero_or hb A B with h | ⟨w, rfl⟩
  · simp [h]
  · rw [quadSum_two_mul_mul, norm_mul, AddChar.norm_apply, one_mul]

theorem quadSum_zero_ne_zero (hb : Odd b) (A : ZMod b) : quadSum A 0 ≠ 0 := fun h => by
  have hsum : ∑ B, quadSum A B = b := by
    simp only [quadSum, AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar b), ZMod.card]
    simp
  rw [sum_eq_zero fun B _ => norm_le_zero_iff.1 ((norm_quadSum_le hb A B).trans (by simp [h]))]
    at hsum
  exact (Nat.cast_ne_zero.2 (NeZero.ne b)) hsum.symm

/-- A vanishing integral combination of `b`-th roots of unity vanishes at all conjugates. -/
theorem sum_stdAddChar_eq_zero_of_isUnit {ι : Type*} {s : Finset ι} {c : ι → ℤ} {q : ι → ZMod b}
    (h : ∑ i ∈ s, (c i : ℂ) * stdAddChar (q i) = 0) (u : (ZMod b)ˣ) :
    ∑ i ∈ s, (c i : ℂ) * stdAddChar ((u : ZMod b) * q i) = 0 := by
  set ζ : ℂ := stdAddChar (1 : ZMod b)
  have hpow : ∀ n : ℕ, ζ ^ n = stdAddChar (n : ZMod b) := fun n => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_one]
  have hz : IsPrimitiveRoot ζ b := by
    refine IsPrimitiveRoot.mk_of_lt _ (NeZero.pos b) (by rw [hpow, natCast_self,
      AddChar.map_zero_eq_one]) fun l hl hlb he => ?_
    rw [hpow, ← (stdAddChar (N := b)).map_zero_eq_one, injective_stdAddChar.eq_iff,
      natCast_eq_zero_iff _ b] at he
    exact absurd (Nat.le_of_dvd hl he) (not_le.2 hlb)
  set P : Polynomial ℤ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (q i).val
  have heval : ∀ ξ : ℂ, Polynomial.aeval ξ P = ∑ i ∈ s, (c i : ℂ) * ξ ^ (q i).val := fun ξ => by
    simp [P]
  have hdvd : Polynomial.cyclotomic b ℤ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos b)]
    refine minpoly.isIntegrallyClosed_dvd (hz.isIntegral (NeZero.pos b)) ?_
    simpa [heval, hpow] using h
  have hroot : Polynomial.aeval (ζ ^ (u : ZMod b).val) (Polynomial.cyclotomic b ℤ) = 0 := by
    have hu := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff.2 hu : _)
  obtain ⟨Q, hQ⟩ := hdvd
  have h0 : Polynomial.aeval (ζ ^ (u : ZMod b).val) P = 0 := by rw [hQ, map_mul, hroot, zero_mul]
  rw [heval] at h0
  rw [← h0]
  exact sum_congr rfl fun i _ => by
    rw [← pow_mul, hpow, Nat.cast_mul, natCast_zmod_val, natCast_zmod_val]

/-- The weight `(-1)^t t` at the residue of `t`, `2 |t| < b`. -/
def alternating (x : ZMod b) : ℤ := (-1) ^ x.valMinAbs.natAbs * x.valMinAbs

/-- Its Fourier coefficients. -/
def coeff (k : ZMod b) : ℂ := 𝓕 (fun x => (alternating x : ℂ)) k

theorem alternating_neg (hb : Odd b) (x : ZMod b) : alternating (-x) = -alternating x := by
  obtain ⟨j, rfl⟩ := hb
  rw [alternating, alternating, natAbs_valMinAbs_neg, valMinAbs_neg_of_ne_half (by omega)]
  ring

theorem coeff_neg (hb : Odd b) (k : ZMod b) : coeff (-k) = -coeff k :=
  dft_odd_iff.2 (fun x => by simp [alternating_neg hb]) k

theorem coeff_zero (hb : Odd b) : coeff (0 : ZMod b) = 0 := by
  have h := coeff_neg hb (0 : ZMod b)
  rw [neg_zero] at h
  linear_combination h / 2

/-- Half of one. -/
def half (b : ℕ) : ZMod b := ((b + 1) / 2 : ℕ)

omit [NeZero b] in
theorem two_mul_half (hb : Odd b) : 2 * half b = 1 := by
  obtain ⟨j, hj⟩ := hb
  have h : ((2 * ((b + 1) / 2) : ℕ) : ZMod b) = ((b + 1 : ℕ) : ZMod b) := by
    congr 1; omega
  simpa [half] using h

theorem sq_sub_one_mul_sum_zpow {x : ℂ} (hx : x ≠ 0) : ∀ m : ℕ,
    (x - 1) ^ 2 * ∑ j ∈ Icc (-(m : ℤ)) m, (j : ℂ) * x ^ j =
      m * x ^ ((m : ℤ) + 2) - (m + 1) * x ^ ((m : ℤ) + 1) + (m + 1) * x ^ (1 - (m : ℤ)) -
        m * x ^ (-(m : ℤ))
  | 0 => by simp
  | m + 1 => by
    have he : Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert (-((m : ℤ) + 1)) (insert ((m : ℤ) + 1) (Icc (-(m : ℤ)) m)) := by
      ext j; simp only [mem_insert, mem_Icc]; omega
    rw [he, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), mul_add, mul_add, sq_sub_one_mul_sum_zpow hx m]
    push_cast
    simp only [show -((m : ℤ) + 1) = -(m : ℤ) + (-1 : ℤ) by ring,
      show ((m : ℤ) + 1 + 2) = (m : ℤ) + 3 by ring, show ((m : ℤ) + 1 + 1) = (m : ℤ) + 2 by ring,
      show (1 - ((m : ℤ) + 1)) = -(m : ℤ) by ring, show (1 - (m : ℤ)) = -(m : ℤ) + 1 by ring,
      zpow_add₀ hx, zpow_ofNat, zpow_neg_one]
    field_simp
    ring

theorem norm_coeff (hb : Odd b) {κ : ℕ} (hκ : κ ∈ oddBelow b) :
    ‖coeff (half b * (κ : ZMod b))‖ = weight b κ := by
  obtain ⟨hκb, hodd⟩ := mem_oddBelow.1 hκ
  obtain ⟨m, hm⟩ := id hb
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 (NeZero.pos b)
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne b)
  set θ : ℝ := Real.pi * κ / b with hθ
  set x : ℂ := Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) with hx
  have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  have hhalf : (b + 1) / 2 = m + 1 := by omega
  have hz : ∀ j : ℤ, stdAddChar (-((j : ZMod b) * (half b * (κ : ZMod b)))) = (-x) ^ j := by
    intro j
    have e : -((j : ZMod b) * (half b * (κ : ZMod b))) =
        ((-(j * (((m : ℤ) + 1) * κ)) : ℤ) : ZMod b) := by
      simp [half, hhalf]
    have h1 : -x = Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℂ) + 1) * κ) / b)) := by
      obtain ⟨i, rfl⟩ := hodd
      have hbm : (b : ℂ) = 2 * (m : ℂ) + 1 := by rw [hm]; push_cast; ring
      rw [hx, hθ, neg_eq_neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(i : ℤ) + 1, ?_⟩
      push_cast
      field_simp
      rw [hbm]
      ring
    rw [e, stdAddChar_coe, h1, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  have hsum : coeff (half b * (κ : ZMod b)) = ∑ j ∈ Icc (-(m : ℤ)) m, (j : ℂ) * x ^ j := by
    have hval : ∀ y : ZMod b, -(m : ℤ) ≤ y.valMinAbs ∧ y.valMinAbs ≤ m := fun y => by
      have := natAbs_valMinAbs_le y
      omega
    have hcast : ∀ j ∈ Icc (-(m : ℤ)) m, (j : ZMod b).valMinAbs = j := fun j hj => by
      rw [Finset.mem_Icc] at hj
      exact (valMinAbs_spec _ _).2 ⟨rfl, by push_cast [hm]; omega, by push_cast [hm]; omega⟩
    rw [coeff, dft_apply]
    refine sum_bij' (fun y _ => y.valMinAbs) (fun j _ => (j : ZMod b))
      (fun y _ => Finset.mem_Icc.2 (hval y)) (fun j _ => mem_univ _)
      (fun y _ => coe_valMinAbs y) hcast fun y _ => ?_
    have h := hz y.valMinAbs
    rw [coe_valMinAbs] at h
    rw [h, smul_eq_mul, alternating]
    push_cast
    rw [← neg_one_mul x, mul_zpow]
    have hneg : ((-1 : ℂ)) ^ y.valMinAbs.natAbs * (-1) ^ y.valMinAbs.natAbs = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (-1 : ℂ) ^ y.valMinAbs = (-1) ^ y.valMinAbs.natAbs := by
      rcases Int.natAbs_eq y.valMinAbs with h' | h' <;> conv_lhs => rw [h']
      · rw [zpow_natCast]
      · rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    rw [hp]
    linear_combination ((y.valMinAbs : ℂ) * x ^ y.valMinAbs) * hneg
  have hmid : x ^ ((m : ℤ) + 1) = -x ^ (-(m : ℤ)) := by
    have hxb : x ^ ((b : ℤ)) = -1 := by
      rw [hx, ← Complex.exp_int_mul, hθ]
      obtain ⟨i, rfl⟩ := hodd
      rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(i : ℤ) - 1, ?_⟩
      push_cast
      field_simp
      ring
    rw [show ((m : ℤ) + 1) = (b : ℤ) + -(m : ℤ) by omega, zpow_add₀ hx0, hxb, neg_one_mul]
  have hid : (x - 1) ^ 2 * coeff (half b * (κ : ZMod b)) = x ^ (-(m : ℤ)) * (1 + x) := by
    rw [hsum, sq_sub_one_mul_sum_zpow hx0 m, show ((m : ℤ) + 2) = (m : ℤ) + 1 + 1 by ring,
      show (1 - (m : ℤ)) = -(m : ℤ) + 1 by ring, zpow_add₀ hx0 ((m : ℤ) + 1), hmid,
      zpow_add₀ hx0 (-(m : ℤ)), zpow_one]
    ring
  have hang : Real.pi * κ / (2 * b) = θ / 2 := by rw [hθ]; ring
  have hθ0 : 0 < θ := by
    have : (0 : ℝ) < κ := Nat.cast_pos.2 hodd.pos
    positivity
  have hθ1 : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hbR]
    nlinarith [Real.pi_pos, (Nat.cast_lt (α := ℝ)).2 hκb]
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hn1 : ‖x - 1‖ = 2 * Real.sin (θ / 2) := by
    rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one, neg_div, Real.sin_neg]
    simp [abs_of_pos hsin]
  have hn2 : ‖1 + x‖ = 2 * Real.cos (θ / 2) := by
    have e : Complex.exp (Complex.I * ((Real.pi - θ : ℝ) : ℂ)) - 1 = -(1 + x) := by
      rw [hx, show Complex.I * ((Real.pi - θ : ℝ) : ℂ) =
          Real.pi * Complex.I + Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [← norm_neg, ← e, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]
    simp [abs_of_pos hcos]
  have hxn : ‖x ^ (-(m : ℤ))‖ = 1 := by
    rw [norm_zpow, hx, Complex.norm_exp_I_mul_ofReal, one_zpow]
  have hn := congrArg norm hid
  rw [norm_mul, norm_mul, norm_pow, hn1, hn2, hxn, one_mul] at hn
  rw [weight, hang, eq_div_iff (by positivity)]
  linarith

/-- Pairing the nonzero residues as `± κ / 2` with `κ` odd and below `b`. -/
theorem sum_eq_sum_oddBelow (hb : Odd b) (φ : ZMod b → ℂ) (h0 : φ 0 = 0) :
    ∑ k, φ k = ∑ κ ∈ oddBelow b, (φ (half b * κ) + φ (-(half b * κ))) := by
  have hu : IsUnit (half b) := IsUnit.of_mul_eq_one_right _ (two_mul_half hb)
  have h1 : ∑ k, φ k = ∑ j ∈ range b, φ (half b * j) := by
    rw [← Equiv.sum_comp hu.unit.mulLeft]
    exact sum_bij' (fun y _ => y.val) (fun j _ => (j : ZMod b))
      (fun y _ => mem_range.2 (val_lt y)) (fun j _ => mem_univ _)
      (fun y _ => natCast_zmod_val y) (fun j hj => val_natCast_of_lt (mem_range.1 hj))
      fun y _ => by simp
  rw [h1, ← sum_filter_add_sum_filter_not (range b) fun j => Odd j, sum_add_distrib, ← oddBelow]
  congr 1
  rw [← sum_erase _ (a := 0) (by simp [h0])]
  refine sum_bij' (fun j _ => b - j) (fun κ _ => b - κ) (fun j hj => ?_) (fun κ hκ => ?_)
    (fun j hj => ?_) (fun κ hκ => ?_) (fun j hj => ?_)
  all_goals
    obtain ⟨i, hi⟩ := id hb
    simp only [mem_erase, mem_filter, mem_range, mem_oddBelow, Nat.not_odd_iff_even] at *
  · obtain ⟨h, hl, j', rfl⟩ := hj
    exact ⟨by omega, i - j', by omega⟩
  · obtain ⟨hl, j', rfl⟩ := hκ
    exact ⟨by omega, by omega, i - j', by omega⟩
  · omega
  · omega
  · rw [Nat.cast_sub hj.2.1.le, natCast_self, zero_sub, mul_neg, neg_neg]

/-- The sum of the weight against `ζ^(u (a t² + t))`, times `b`, in the frequencies. -/
theorem sum_coeff_mul_quadSum_eq_zero {a : ZMod b}
    (h : ∑ x, (alternating x : ℂ) * stdAddChar (a * x ^ 2 + x) = 0) (u : (ZMod b)ˣ) :
    ∑ k, coeff k * quadSum ((u : ZMod b) * a) ((u : ZMod b) + k) = 0 := by
  have hinv : ∀ x : ZMod b,
      ∑ k, stdAddChar (x * k) * coeff k = (b : ℂ) * (alternating x : ℂ) := fun x => by
    have h := congrFun (dft_dft fun x : ZMod b => (alternating x : ℂ)) (-x)
    simp only [dft_apply (fun k => 𝓕 _ k), neg_neg, smul_eq_mul] at h
    rw [← h]
    exact sum_congr rfl fun k _ => by rw [mul_neg, neg_neg, mul_comm k x, coeff]
  calc ∑ k, coeff k * quadSum ((u : ZMod b) * a) ((u : ZMod b) + k)
      = ∑ t, (∑ k, stdAddChar (t * k) * coeff k) * stdAddChar ((u : ZMod b) * (a * t ^ 2 + t)) := by
        simp only [quadSum, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
        rw [mul_comm (stdAddChar _) (coeff k), mul_assoc (coeff k), ← AddChar.map_add_eq_mul]
        congr 2
        ring
    _ = (b : ℂ) * ∑ t, (alternating t : ℂ) * stdAddChar ((u : ZMod b) * (a * t ^ 2 + t)) := by
        simp only [hinv, mul_sum, mul_assoc]
    _ = 0 := by rw [sum_stdAddChar_eq_zero_of_isUnit h u, mul_zero]

end Canon.AlternatingGaussSum

end
