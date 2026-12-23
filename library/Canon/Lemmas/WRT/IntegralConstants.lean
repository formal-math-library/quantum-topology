/-
The constants of the quantum field theory at a root of unity of odd prime order are units, up to
powers of `1 - q`, in the cyclotomic rings.
-/
import Canon.Lemmas.WRT.KirbyColourIntegral
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# The constants `η`, `κ` and the quantum integers in a cyclotomic ring

Let `A` be a primitive `2p`-th root of unity, `p` an odd prime, `q = A²` and `h = 1 - q`, and let
`O` be a subring of `ℂ` that contains `A`, and `i` when `p ≡ 1 (mod 4)`.  The quadratic Gauss sum
of `q` is `± i √p` or `± √p` and is divisible by `h ^ ((p - 1) / 2)`, so `η h ^ ((p - 3) / 2)` is
a unit of `O`.  The constant `κ` is a square root of a power of `A`, hence a unit of `O`, and the
quantum integers `[n]`, `p ∤ n`, are cyclotomic units.

## Main results

* `KirbyColour.associated_natCast_one_sub_pow`: `p` is `h ^ (p - 1)` up to a unit.
* `KirbyColour.exists_unit_eq_eta_mul`: `η h ^ ((p - 3) / 2)` is a unit of `O`.
* `KirbyColour.exists_unit_eq_kappa`: `κ` is a unit of `O`.
* `KirbyColour.isUnit_qInt`: `[n]` is a unit for `p ∤ n`.
-/

open Finset Polynomial

namespace KirbyColour

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}

/-- In a domain with a primitive root of unity `q` of prime order `p`, the number `p` is
`(1 - q) ^ (p - 1)` up to a unit. -/
theorem associated_natCast_one_sub_pow (hp : p.Prime) {q : R} (hq : IsPrimitiveRoot q p) :
    Associated ((1 - q) ^ (p - 1)) (p : R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  push_cast
  rw [← hq.prod_one_sub_pow_eq_order,
    show (1 - q) ^ n = ∏ _i ∈ range n, (1 - q) by rw [prod_const, card_range]]
  refine Associated.prod _ _ _ fun i hi => ?_
  rw [mem_range] at hi
  have hco : (i + 1).Coprime (n + 1) :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt i.succ_pos
      (by omega)))
  have := (hq.associated_sub_one_pow_sub_one_of_coprime hco).neg_left.neg_right
  simpa using this

/-- For a unit `v` that is a primitive root of unity of odd prime order `p`, the quantum integer
`[n]` is a unit when `p` does not divide `n`. -/
theorem isUnit_qInt (hp : p.Prime) (hp2 : p ≠ 2) {v : Rˣ} (hv : IsPrimitiveRoot (v : R) p) {n : ℕ}
    (hn : ¬ p ∣ n) : IsUnit (QuantumGroup.qInt v (n : ℤ)) := by
  have hco : ∀ m : ℕ, ¬ p ∣ m → m.Coprime p := fun m hm =>
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  have h2n : ¬ p ∣ 2 * n := fun h => (hp.dvd_mul.1 h).elim
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)) hn
  have h2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  obtain ⟨u, hu⟩ := (hv.associated_sub_one_pow_sub_one_of_coprime (hco 2 h2)).symm.trans
    (hv.associated_sub_one_pow_sub_one_of_coprime (hco _ h2n))
  have hne : (v : R) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 fun h => by
    have := Nat.le_of_dvd two_pos ((hv.pow_eq_one_iff_dvd 2).1 h)
    have := hp.two_le
    omega
  have h := QuantumGroup.sub_inv_mul_qInt v (n : ℤ)
  have hkey : QuantumGroup.qInt v (n : ℤ) = ((v ^ (1 - (n : ℤ)) : Rˣ) : R) * u := by
    refine mul_left_cancel₀ hne ?_
    have e : (v : R) ^ 2 - 1 = (v : R) * ((v : R) - ((v⁻¹ : Rˣ) : R)) := by
      rw [mul_sub, Units.mul_inv, sq]
    rw [mul_left_comm, hu]
    rw [e, mul_assoc, h, mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_one_add, ← zpow_one_add,
      mul_sub, mul_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
      show (1 - (n : ℤ)) + ((2 * n : ℕ) : ℤ) = 1 + n by push_cast; ring]
    ring_nf
  rw [hkey]
  exact (Units.isUnit _).mul u.isUnit

end Domain

variable {p : ℕ} [hp : Fact p.Prime]

/-- The square of the quadratic Gauss sum `∑ q ^ x²` over the residues modulo an odd prime. -/
theorem sum_pow_sq_sq_eq (hp2 : p ≠ 2) {q : ℂ} (hq : IsPrimitiveRoot q p) :
    (∑ x : ZMod p, q ^ (x ^ 2).val) ^ 2 = (ZMod.χ₄ (p : ZMod 4) : ℂ) * p := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  set ψ := AddChar.zmodChar p hq.pow_eq_one with hψd
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hq
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχd
  have hsum : ∑ x : ZMod p, q ^ (x ^ 2).val = gaussSum χ ψ := by
    have hψ1 : ψ ≠ 1 := fun h => hψ one_ne_zero (by rw [AddChar.mulShift_one, h])
    calc ∑ x : ZMod p, q ^ (x ^ 2).val = ∑ x : ZMod p, ψ (x ^ 2) := by
          simp [hψd, AddChar.zmodChar_apply]
      _ = ∑ a : ZMod p, ((#{x : ZMod p | x ^ 2 = a}.toFinset : ℤ) : ℂ) * ψ a := by
          rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 2)
            (fun x _ => mem_univ (x ^ 2)) fun x => ψ (x ^ 2)]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2] : ∀ x ∈ univ.filter
            (fun x : ZMod p => x ^ 2 = a), ψ (x ^ 2) = ψ a), sum_const, nsmul_eq_mul,
            Int.cast_natCast]
          congr 3
          ext x
          simp
      _ = gaussSum χ ψ + ∑ a, ψ a := by
          rw [gaussSum, ← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [quadraticChar_card_sqrts hF a, Int.cast_add, Int.cast_one, add_mul, one_mul, hχd,
            MulChar.ringHomComp_apply, eq_intCast]
      _ = gaussSum χ ψ := by rw [AddChar.sum_eq_zero_of_ne_one hψ1, add_zero]
  have hχ1 : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (RingHom.injective_int _)).2 (quadraticChar_ne_one hF)
  rw [hsum, gaussSum_sq hχ1 ((quadraticChar_isQuadratic _).comp _) hψ, hχd,
    MulChar.ringHomComp_apply, quadraticChar_neg_one hF, ZMod.card, eq_intCast]

/-- The quadratic Gauss sum of `q` is divisible by `(1 - q) ^ ((p - 1) / 2)`. -/
theorem one_sub_pow_dvd_sum_pow_sq {R : Type*} [CommRing R] [IsDomain R] (hp2 : p ≠ 2) {q : R}
    (hq : IsPrimitiveRoot q p) :
    (1 - q) ^ ((p - 1) / 2) ∣ ∑ x : ZMod p, q ^ (x ^ 2).val := by
  obtain ⟨d, hd⟩ := hp.out.odd_of_ne_two hp2
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  set f := Ideal.Quotient.mk (Ideal.span ({(1 - q) ^ ((p - 1) / 2)} : Set R)) with hf
  have hz : f ((1 - q) ^ ((p - 1) / 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hpQ : (p : R ⧸ Ideal.span ({(1 - q) ^ ((p - 1) / 2)} : Set R)) = 0 := by
    rw [← map_natCast f, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (by omega)).trans (associated_natCast_one_sub_pow hp.out hq).dvd
  have hnil : (f q - 1) ^ ((p - 1) / 2) = 0 := by
    rw [← map_one f, ← map_sub, ← map_pow, ← neg_sub 1 q, neg_pow, map_mul, hz, mul_zero]
  have hdeg : (1 : (ZMod p)[X]).natDegree + (X ^ 2 : (ZMod p)[X]).natDegree * ((p - 1) / 2 - 1)
      < p - 1 := by
    rw [natDegree_one, natDegree_X_pow]
    have := hp.out.two_le
    omega
  refine Eq.trans (sum_congr rfl fun x _ => ?_)
    (sum_pow_eval_mul_eq_zero hpQ hnil (by omega) 1 (X ^ 2) hdeg)
  rw [map_pow, eval_one, eval_pow, eval_X, ZMod.val_one, Nat.cast_one, one_mul]

variable {A : ℂˣ} {O : Subring ℂ}

/-- For a primitive `2p`-th root of unity `A`, its square is a primitive `p`-th root of unity,
also in a subring containing `A`. -/
theorem isPrimitiveRoot_sq_subring (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O) :
    IsPrimitiveRoot ((⟨A, hAO⟩ : O) ^ 2) p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := O.subtype) ?_ Subtype.val_injective
  simpa using hA.pow (by have := hp.out.pos; omega) rfl

/-- For an odd prime `p`, a primitive `2p`-th root of unity `A` and a subring `O` of `ℂ` with `A`,
and with `i` when `p ≡ 1 (mod 4)`, the number `η (1 - A²) ^ ((p - 3) / 2)` is a unit of `O`. -/
theorem exists_unit_eq_eta_mul (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hAO : (A : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O) :
    ∃ u : Oˣ, ((u : O) : ℂ) = WRT.eta p A * (1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2) := by
  obtain ⟨d, hd⟩ := hp.out.odd_of_ne_two hp2
  have hd1 : 1 ≤ d := by have := hp.out.two_le; omega
  set q : O := (⟨A, hAO⟩ : O) ^ 2 with hqd
  have hq : IsPrimitiveRoot q p := isPrimitiveRoot_sq_subring hA hAO
  have hqC : (q : ℂ) = (A : ℂ) ^ 2 := rfl
  have hq' : IsPrimitiveRoot (q : ℂ) p := hq.map_of_injective (f := O.subtype) Subtype.val_injective
  -- `i √p` is the Gauss sum times a unit
  set g : O := ∑ x : ZMod p, q ^ (x ^ 2).val with hg
  have hgC : (g : ℂ) ^ 2 = (ZMod.χ₄ (p : ZMod 4) : ℂ) * p := by
    rw [← sum_pow_sq_sq_eq hp2 hq', hg]
    simp
  set s : ℂ := Complex.I * (Real.sqrt p : ℂ) with hs
  have hs2 : s ^ 2 = -(p : ℂ) := by
    rw [hs, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
    ring
  obtain ⟨c, hc⟩ : ∃ c : O, (c : ℂ) * g = s := by
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)) with h4 | h4
    · have h1 : ((⟨Complex.I, hI h4⟩ : O) : ℂ) * g = s ∨
          ((⟨Complex.I, hI h4⟩ : O) : ℂ) * g = -s := by
        refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
        rw [mul_pow, hgC, hs2, Complex.I_sq, ZMod.χ₄_nat_one_mod_four h4]
        simp
      rcases h1 with h1 | h1
      · exact ⟨_, h1⟩
      · exact ⟨-⟨Complex.I, hI h4⟩, by push_cast; linear_combination -h1⟩
    · have h1 : (g : ℂ) = s ∨ (g : ℂ) = -s := by
        refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
        rw [hgC, hs2, ZMod.χ₄_nat_three_mod_four h4]
        simp
      rcases h1 with h1 | h1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [h1]⟩
  obtain ⟨t, ht⟩ := one_sub_pow_dvd_sum_pow_sq hp2 hq
  rw [← hg, show (p - 1) / 2 = d by omega] at ht
  obtain ⟨w, hw⟩ := associated_natCast_one_sub_pow hp.out hq
  have hne : (1 : O) - q ≠ 0 := sub_ne_zero.2 (hq.ne_one hp.out.one_lt).symm
  -- `i √p = h ^ d e` with `e` a unit
  set e : O := c * t with he
  have hse : ((1 - q) ^ d * e) ^ 2 = -((1 - q) ^ (p - 1) * (w : O)) := by
    rw [hw]
    refine Subtype.ext ?_
    have hcs : (c : ℂ) * g = ((((1 - q) ^ d * e) : O) : ℂ) := by
      rw [he, ht]; push_cast; ring
    rw [Subring.coe_pow, ← hcs, hc, hs2]
    simp
  have hu : IsUnit e := by
    have he2 : e ^ 2 = -(w : O) := by
      refine mul_left_cancel₀ (pow_ne_zero (p - 1) hne) ?_
      rw [mul_neg, ← hse, show p - 1 = d * 2 by omega, pow_mul, ← mul_pow]
    have h2 : IsUnit (e ^ 2) := by rw [he2]; exact w.isUnit.neg
    exact (isUnit_pow_iff two_ne_zero).1 h2
  have hqu : IsUnit q := hq.isUnit hp.out.ne_zero
  have h1q : IsUnit (1 + q) := by
    have := hq.geom_sum_isUnit hp.out.two_le (j := 2)
      (((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)).symm)
    simpa [sum_range_succ] using this
  obtain ⟨v, hv⟩ : IsUnit (-(1 + q) * ((hqu.unit⁻¹ : Oˣ) : O) * ((hu.unit⁻¹ : Oˣ) : O)) :=
    (h1q.neg.mul (Units.isUnit _)).mul (Units.isUnit _)
  refine ⟨v, ?_⟩
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hval : ∀ {x : O} (hx : IsUnit x), ((((hx.unit⁻¹ : Oˣ) : O)) : ℂ) = ((x : ℂ))⁻¹ :=
    fun hx => by
    refine eq_inv_of_mul_eq_one_left ?_
    exact_mod_cast congrArg Subtype.val hx.val_inv_mul
  have hsC : s = (1 - (A : ℂ) ^ 2) ^ d * (e : ℂ) := by
    rw [← hc, ht, he]; push_cast; rw [hqC]; ring
  have he0 : (e : ℂ) ≠ 0 := fun h => hu.ne_zero (Subtype.ext h)
  have hne' : (1 - (A : ℂ) ^ 2) ≠ 0 := sub_ne_zero.2 (hq'.ne_one hp.out.one_lt).symm
  rw [hv]
  push_cast
  rw [hval, hval, hqC, WRT.eta, ← hs, hsC, show (p - 3) / 2 = d - 1 by omega,
    Units.val_inv_eq_inv_val]
  rw [show (1 - (A : ℂ) ^ 2) ^ d = (1 - (A : ℂ) ^ 2) ^ (d - 1) * (1 - (A : ℂ) ^ 2) by
    rw [← pow_succ, Nat.sub_add_cancel hd1]]
  field_simp
  ring

/-- For an odd prime `p`, a primitive `2p`-th root of unity `A` and a subring `O` of `ℂ` with `A`,
and with `i` when `p ≡ 1 (mod 4)`, the constant `κ` is a unit of `O`. -/
theorem exists_unit_eq_kappa (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hAO : (A : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O) :
    ∃ u : Oˣ, ((u : O) : ℂ) = WRT.kappa p A := by
  have hodd := hp.out.odd_of_ne_two hp2
  set m := 6 + p * (p + 1) / 2 with hm
  have hκ := WRT.kappa_sq_mul_pow hodd (by have := hp.out.two_le; omega) A hA
  rw [← hm] at hκ
  set a : O := ⟨A, hAO⟩ with ha
  obtain ⟨x, hx⟩ : ∃ x : O, (x : ℂ) ^ 2 * (A : ℂ) ^ m = 1 := by
    have hp' : (A : ℂ) ^ (2 * p) = 1 := hA.pow_eq_one
    rcases Nat.even_or_odd m with ⟨l, hl⟩ | ⟨l, hl⟩
    · refine ⟨a ^ (l * (2 * p - 1)), ?_⟩
      push_cast
      rw [← pow_mul, ← pow_add, hl, show l * (2 * p - 1) * 2 + (l + l) = 2 * p * (2 * l) by
        obtain ⟨P, hP⟩ : ∃ P, 2 * p = P + 1 := ⟨2 * p - 1, by have := hp.out.pos; omega⟩
        rw [hP, Nat.add_sub_cancel]; ring, pow_mul, hp', one_pow]
    · have h4 : p % 4 = 1 := by
        rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hodd) with h4 | h4
        · exact h4
        · exfalso
          have h8 : p * (p + 1) / 2 = p * ((p + 1) / 2) := Nat.mul_div_assoc _ (by omega)
          have h9 : 2 ∣ p * ((p + 1) / 2) := dvd_mul_of_dvd_right (by omega) _
          omega
      obtain ⟨j, hj⟩ := hodd
      -- `-1 = A ^ p` turns the odd power into an even one
      have hneg : (A : ℂ) ^ p = -1 := by
        rcases mul_self_eq_one_iff.1 (show (A : ℂ) ^ p * (A : ℂ) ^ p = 1 by
          rw [← pow_add, ← two_mul, hp']) with h | h
        · exfalso
          have := Nat.le_of_dvd hp.out.pos ((hA.pow_eq_one_iff_dvd p).1 h)
          have := hp.out.pos
          omega
        · exact h
      refine ⟨⟨Complex.I, hI h4⟩ * a ^ (l * (2 * p - 1) + j), ?_⟩
      push_cast
      rw [mul_pow, Complex.I_sq, ← pow_mul, mul_assoc, ← pow_add, hl,
        show (l * (2 * p - 1) + j) * 2 + (2 * l + 1) = 2 * p * (2 * l) + p by
          obtain ⟨P, hP⟩ : ∃ P, 2 * p = P + 1 := ⟨2 * p - 1, by have := hp.out.pos; omega⟩
          rw [hP, Nat.add_sub_cancel, hj]; ring,
        pow_add, pow_mul, hp', one_pow, hneg]
      ring
  have hsq : (x : ℂ) = WRT.kappa p A ∨ (x : ℂ) = -WRT.kappa p A :=
    sq_eq_sq_iff_eq_or_eq_neg.1
      (mul_right_cancel₀ (pow_ne_zero m A.ne_zero) (hx.trans hκ.symm))
  obtain ⟨y, hy⟩ : ∃ y : O, (y : ℂ) = WRT.kappa p A := by
    rcases hsq with h | h
    · exact ⟨x, h⟩
    · exact ⟨-x, by simp [h]⟩
  obtain ⟨u, hu⟩ : IsUnit y :=
    IsUnit.of_mul_eq_one (y * a ^ m)
      (Subtype.ext (by push_cast; rw [← mul_assoc, ← sq, hy]; exact hκ))
  exact ⟨u, by rw [hu, hy]⟩

end KirbyColour
