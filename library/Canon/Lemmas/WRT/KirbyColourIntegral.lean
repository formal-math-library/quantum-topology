/-
Integrality of the Kirby colour at a root of unity of odd prime order in the basis of the powers
of `(z + 2) / (1 - q)`.
-/
import Canon.Lemmas.WRT.ChebyshevQInt
import Canon.Lemmas.WRT.KappaSquare
import Canon.Lemmas.WRT.KirbyColourCongruence
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Integrality of the Kirby colour

Let `q = A²` be a root of unity of odd prime order `p` and write `h = 1 - q`.  The colour
`∑ ⟨e_i⟩ μ_i ^ k e_i`, the sum over the even `i ≤ p - 3`, is expanded in the powers of `z + 2`.
The coefficient of `(z + 2) ^ j` is divisible by `h ^ ((p - 3) / 2 - j)`.  So `η` times the colour
is an integral combination of the powers of `(z + 2) / h` in every subring of `ℂ` that contains
`A` and `η h ^ ((p - 3) / 2)`.

## Main results

* `KirbyColour.one_sub_pow_dvd_colourCoeff`: the divisibility of the coefficients.
* `KirbyColour.exists_eta_mul_twistedColor_eq_sum`: the integrality of `η` times the colour.
-/

open Finset Polynomial

namespace KirbyColour

variable {R : Type*} [CommRing R]

/-- The coefficient of `(z + 2) ^ j` in the colour `∑ ⟨e_i⟩ μ_i ^ k e_i`, the sum over the colours
below `p - 1` that are even. -/
theorem twistedColor_even_eq_sum (A : Rˣ) (p : ℕ) (k : ℤ) :
    WRT.twistedColor A ((range (p - 1)).filter Even) k =
      ∑ j ∈ range (p - 1), C ((-1) ^ j *
        ∑ i ∈ (range (p - 1)).filter Even,
          QuantumGroup.qInt (A ^ 2) ((i : ℤ) + 1) * ((WRT.twistFactor A i ^ k : Rˣ) : R) *
            (((i + 1 + j).choose (2 * j + 1) : ℕ) : R)) * (X + C 2) ^ j := by
  simp only [mul_sum, map_sum, sum_mul, WRT.twistedColor]
  rw [sum_comm]
  refine (sum_congr rfl fun i hi => ?_).symm
  simp only [mem_filter, mem_range] at hi
  rw [WRT.eval_S_neg_qInt_two, S_eq_sum_choose_mul_pow, mul_sum]
  refine (Finset.sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm.trans
    (sum_congr rfl fun j _ => ?_)
  · rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [← mul_assoc (C _) (C _), ← C_mul, hi.2.neg_one_pow, pow_add, hi.2.neg_one_pow]
    congr 2
    ring

variable [IsDomain R]

/-- In a domain with a primitive root of unity `q` of prime order `p`, the number `p` is divisible
by `(1 - q) ^ (p - 1)`. -/
theorem one_sub_pow_dvd_natCast {p : ℕ} (hp : p.Prime) {q : R} (hq : IsPrimitiveRoot q p) :
    (1 - q) ^ (p - 1) ∣ (p : R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  push_cast
  rw [← hq.prod_one_sub_pow_eq_order]
  calc (1 - q) ^ n = ∏ _i ∈ range n, (1 - q) := by rw [prod_const, card_range]
    _ ∣ _ := prod_dvd_prod_of_dvd _ _ fun i _ => by
      simpa using sub_dvd_pow_sub_pow 1 q (i + 1)

/-- For a unit `A` of a domain whose square `q` is a primitive root of unity of odd prime order
`p`, the sum `∑ ⟨e_i⟩ μ_i ^ k C(i + 1 + j, 2j + 1)` over even `i < p - 1` is divisible by
`(1 - q) ^ ((p - 3) / 2 - j)`. -/
theorem one_sub_pow_dvd_colourCoeff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (A : Rˣ)
    (hA : IsPrimitiveRoot ((A : R) ^ 2) p) (k : ℤ) (j : ℕ) :
    (1 - (A : R) ^ 2) ^ ((p - 3) / 2 - j) ∣
      ∑ i ∈ (range (p - 1)).filter Even,
        QuantumGroup.qInt (A ^ 2) ((i : ℤ) + 1) * ((WRT.twistFactor A i ^ k : Rˣ) : R) *
          (((i + 1 + j).choose (2 * j + 1) : ℕ) : R) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two hp2
  rcases Nat.eq_zero_or_pos ((p - 3) / 2 - j) with h0 | hpos
  · simp [h0]
  set M := (p - 3) / 2 - j with hM
  set q : Rˣ := A ^ 2 with hq
  set h : R := 1 - (q : R) with hh
  have hA' : IsPrimitiveRoot (q : R) p := by rwa [hq, Units.val_pow_eq_pow_val]
  have hqp : q ^ p = 1 := Units.ext (by simpa using hA'.pow_eq_one)
  have hne : h ≠ 0 := sub_ne_zero.2 (hA'.ne_one hp.one_lt).symm
  rw [show (1 : R) - (A : R) ^ 2 = h by rw [hh, hq, Units.val_pow_eq_pow_val]]
  -- the sum over the colours, as a sum over odd `n = i + 1`
  set S := ∑ i ∈ (range (p - 1)).filter Even,
    QuantumGroup.qInt q ((i : ℤ) + 1) * ((WRT.twistFactor A i ^ k : Rˣ) : R) *
      (((i + 1 + j).choose (2 * j + 1) : ℕ) : R) with hS
  have hmul : ((q : R) - ((q⁻¹ : Rˣ) : R)) * S = ∑ n ∈ (range p).filter Odd,
      (((q ^ (n : ℤ) : Rˣ) : R) - ((q ^ (-(n : ℤ)) : Rˣ) : R)) *
        ((q ^ (k * (((n : ℤ) * n - 1) / 2)) : Rˣ) : R) *
        (((n + j).choose (2 * j + 1) : ℕ) : R) := by
    rw [hS, mul_sum]
    refine sum_bij' (fun i _ => i + 1) (fun n _ => n - 1) (fun i hi => ?_) (fun n hn => ?_)
      (fun i _ => by simp) (fun n hn => ?_) (fun i hi => ?_)
    all_goals simp only [mem_filter, mem_range] at *
    · exact ⟨by omega, hi.2.add_one⟩
    · obtain ⟨m, hm⟩ := hn.2
      exact ⟨by omega, ⟨m, by omega⟩⟩
    · obtain ⟨m, hm⟩ := hn.2
      omega
    · obtain ⟨m, hm⟩ := hi.2
      rw [← mul_assoc, ← mul_assoc, QuantumGroup.sub_inv_mul_qInt, Nat.cast_succ]
      congr 3
      simp only [WRT.twistFactor, hi.2.neg_one_pow, one_mul, hq]
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast A 2, ← zpow_mul]
      congr 1
      subst hm
      rw [show (((m + m : ℕ) : ℤ) + 1) * ((((m + m : ℕ) : ℤ) + 1)) - 1 = 2 * (2 * m * (m + 1)) by
        push_cast; ring, Int.mul_ediv_cancel_left _ two_ne_zero]
      push_cast
      ring
  -- the sum vanishes modulo `h ^ (M + 1)`
  set I := Ideal.span ({h ^ (M + 1)} : Set R)
  set f := Ideal.Quotient.mk I
  have hfh : f (h ^ (M + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hpQ : (p : R ⧸ I) = 0 := by
    rw [← map_natCast f, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow h (show M + 1 ≤ p - 1 by omega)).trans (one_sub_pow_dvd_natCast hp hA')
  have hfq : ((Units.map (f : R →* R ⧸ I) q : (R ⧸ I)ˣ) : R ⧸ I) - 1 = f (-h) := by
    simp [hh]
  have hzero : f (((q : R) - ((q⁻¹ : Rˣ) : R)) * S) = 0 := by
    rw [hmul, map_sum]
    refine Eq.trans (sum_congr rfl fun n _ => ?_) (sum_odd_mul_choose_eq_zero (p := p)
      (N := M + 1) hp2 hpQ (q := Units.map (f : R →* R ⧸ I) q)
      (by rw [← map_pow, hqp, map_one]) (by rw [hfq, ← map_pow, neg_pow, map_mul, hfh, mul_zero])
      (j := j) (by omega) k)
    rw [map_mul, map_mul, map_sub, map_natCast]
    simp only [← map_zpow, Units.coe_map, MonoidHom.coe_coe]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hzero
  -- `q - q⁻¹` is a unit times `h`
  have hv : (1 + (q : R)) * (∑ i ∈ range (d + 1), (q : R) ^ (2 * i)) = 1 := by
    refine mul_left_cancel₀ hne ?_
    calc h * ((1 + (q : R)) * ∑ i ∈ range (d + 1), (q : R) ^ (2 * i))
        = (1 - (q : R) ^ 2) * ∑ i ∈ range (d + 1), ((q : R) ^ 2) ^ i := by
          rw [hh]; simp only [pow_mul]; ring
      _ = 1 - ((q : R) ^ 2) ^ (d + 1) := by rw [mul_neg_geom_sum]
      _ = h * 1 := by
          rw [← pow_mul, show 2 * (d + 1) = p + 1 by omega, pow_succ, hA'.pow_eq_one, hh]
          ring
  obtain ⟨c, hc⟩ := hzero
  refine ⟨-(c * (q : R) * ∑ i ∈ range (d + 1), (q : R) ^ (2 * i)), ?_⟩
  refine mul_left_cancel₀ hne ?_
  have hkey : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (q : R) = -(h * (1 + (q : R))) := by
    rw [sub_mul, Units.inv_mul, hh]
    ring
  linear_combination (exp := 1) (-(q : R) * ∑ i ∈ range (d + 1), (q : R) ^ (2 * i)) * hc +
    (S * ∑ i ∈ range (d + 1), (q : R) ^ (2 * i)) * hkey + (-(h * S)) * hv

/-- For a complex number `A` whose square `q` is a primitive root of unity of odd prime order `p`,
and a subring `O` of `ℂ` containing `A` and `η (1 - q) ^ ((p - 3) / 2)`, the colour
`η ∑ ⟨e_i⟩ μ_i ^ k e_i` over the colours of level `p` is a combination, with coefficients in `O`,
of the powers of `(z + 2) / (1 - q)`. -/
theorem exists_eta_mul_twistedColor_eq_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (A : ℂˣ)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) p) (O : Subring ℂ) (hAO : (A : ℂ) ∈ O)
    (hη : WRT.eta p A * (1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2) ∈ O) (k : ℤ) :
    ∃ c : ℕ → ℂ, (∀ j, c j ∈ O) ∧
      C (WRT.eta p A) * WRT.twistedColor A (WRT.levelColours p) k =
        ∑ j ∈ range (p - 1), C (c j) * (C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ j := by
  classical
  set a : O := ⟨A, hAO⟩ with ha
  have hap : a ^ (2 * p) = 1 := Subtype.ext (by simpa [ha, pow_mul] using hA.pow_eq_one)
  obtain ⟨a', ha'⟩ : IsUnit a := IsUnit.of_pow_eq_one hap (by have := hp.pos; omega)
  have hval : ((a' : O) : ℂ) = A := by rw [ha']
  have hmap : Units.map (O.subtype : O →* ℂ) a' = A := Units.ext hval
  have hA' : IsPrimitiveRoot ((a' : O) ^ 2) p :=
    IsPrimitiveRoot.of_map_of_injective (f := O.subtype) (by simpa [ha'] using hA)
      Subtype.val_injective
  have hodd : Odd p := hp.odd_of_ne_two hp2
  choose t ht using fun j => one_sub_pow_dvd_colourCoeff hp hp2 a' hA' k j
  set h : ℂ := 1 - (A : ℂ) ^ 2 with hh
  have hne : h ≠ 0 := sub_ne_zero.2 (hA.ne_one hp.one_lt).symm
  refine ⟨fun j => (-1) ^ j * (WRT.eta p A * h ^ ((p - 3) / 2)) *
    h ^ (j - (p - 3) / 2) * (t j : ℂ), fun j => ?_, ?_⟩
  · have hhO : h ∈ O := O.sub_mem O.one_mem (O.pow_mem hAO 2)
    exact O.mul_mem (O.mul_mem (O.mul_mem (O.pow_mem (O.neg_mem O.one_mem) _) hη)
      (O.pow_mem hhO _)) (t j).2
  rw [WRT.levelColours_of_odd hodd, twistedColor_even_eq_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have htj : ∑ i ∈ (range (p - 1)).filter Even,
      QuantumGroup.qInt (A ^ 2) ((i : ℤ) + 1) * ((WRT.twistFactor A i ^ k : ℂˣ) : ℂ) *
        (((i + 1 + j).choose (2 * j + 1) : ℕ) : ℂ) = h ^ ((p - 3) / 2 - j) * (t j : ℂ) := by
    have h2 := congrArg O.subtype (ht j)
    simp only [map_sum, map_mul, map_natCast, map_pow, map_sub, map_one] at h2
    rw [← hval] at hh
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (h2.trans (by simp [hh]))
    rw [← hmap, QuantumGroup.map_qInt, map_pow]
    have htw : Units.map (O.subtype : O →* ℂ) (WRT.twistFactor a' i ^ k) =
        WRT.twistFactor (Units.map (O.subtype : O →* ℂ) a') i ^ k := by
      rw [map_zpow]
      congr 1
    rw [← htw]
    rfl
  beta_reduce
  rw [htj, mul_pow, ← map_pow, ← mul_assoc (C _) (C _), ← mul_assoc (C _) (C _), ← C_mul, ← C_mul]
  congr 2
  have e : (p - 3) / 2 + (j - (p - 3) / 2) = j + ((p - 3) / 2 - j) := by omega
  rw [inv_pow]
  field_simp
  have e' : h ^ j * h ^ ((p - 3) / 2 - j) = h ^ ((p - 3) / 2) * h ^ (j - (p - 3) / 2) := by
    rw [← pow_add, ← pow_add, e]
  linear_combination (WRT.eta p A * (t j : ℂ)) * e'

end KirbyColour
