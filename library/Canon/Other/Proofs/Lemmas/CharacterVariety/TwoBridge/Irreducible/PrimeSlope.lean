import Canon.Other.Proofs.Lemmas.Algebra.SquareSubstitution
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.RelationSquare
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The curve of a slope with prime first entry

For a slope `(a, b)` with `|a| = p` an odd prime, the monic square root `Φ` of the trace less two
is at `c = 0` the minimal polynomial of `± 2 cos (2 π / p)`, so it is irreducible over `ℚ`. If
`b ≡ ± m` modulo `p` for an odd `m < p` with `(p - 1) / 2` prime to `(m - 1) / 2`, the exponents
in its part of highest degree are coprime, so it is irreducible over `ℂ`, also with `x ^ 2` for
`c`.

## Main results

* `Canon.CharacterVariety.irreducible_squareRoot_of_prime`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- The distance is congruent to the second entry up to sign. -/
theorem dvd_slopeDistance {v : ℤ × ℤ} (hv : v.1 ≠ 0) :
    2 * |v.1| ∣ v.2 - slopeDistance v ∨ 2 * |v.1| ∣ v.2 + slopeDistance v := by
  have h0 : 0 < |v.1| := abs_pos.2 hv
  have h1 := Int.emod_nonneg v.2 (b := 2 * |v.1|) (by omega)
  have h2 := Int.emod_lt_of_pos v.2 (b := 2 * |v.1|) (by omega)
  have h3 := Int.emod_add_mul_ediv v.2 (2 * |v.1|)
  rcases le_total (v.2 % (2 * |v.1|)) (|v.1|) with h | h
  · refine .inl ⟨v.2 / (2 * |v.1|), ?_⟩
    have : (slopeDistance v : ℤ) = v.2 % (2 * |v.1|) := by simp only [slopeDistance]; omega
    rw [this]; linear_combination -h3
  · refine .inr ⟨v.2 / (2 * |v.1|) + 1, ?_⟩
    have : (slopeDistance v : ℤ) = 2 * |v.1| - v.2 % (2 * |v.1|) := by
      simp only [slopeDistance]; omega
    rw [this]; linear_combination -h3

/-- For `b ≡ ± m` with `m` odd the two exponents are those of `m`. -/
theorem slopeDistance_eq_of_dvd {v : ℤ × ℤ} (hodd : Odd v.1) {m : ℕ} (hm : Odd m)
    (hmlt : m < v.1.natAbs) (hb : v.1 ∣ v.2 - m ∨ v.1 ∣ v.2 + m) :
    slopeDistance v = if Even v.2 then v.1.natAbs - m else m := by
  have hv : v.1 ≠ 0 := fun h => by simp [h] at hodd
  have hle := slopeDistance_le hv
  have hpar := even_slopeDistance_iff hv
  have hd : v.1 ∣ (slopeDistance v : ℤ) - m ∨ v.1 ∣ (slopeDistance v : ℤ) + m := by
    have h2 : v.1 ∣ 2 * |v.1| := (dvd_abs v.1 v.1).2 dvd_rfl |>.mul_left 2
    rcases dvd_slopeDistance hv with h | h <;> rcases hb with h' | h'
    · left; exact (dvd_sub h' (h2.trans h)).trans (dvd_of_eq (by ring))
    · right; exact (dvd_sub h' (h2.trans h)).trans (dvd_of_eq (by ring))
    · right; exact (dvd_sub (h2.trans h) h').trans (dvd_of_eq (by ring))
    · left; exact (dvd_sub (h2.trans h) h').trans (dvd_of_eq (by ring))
  have hdis : slopeDistance v = m ∨ slopeDistance v = v.1.natAbs - m := by
    rcases hd with h | h
    · left
      have hm1 : 1 ≤ m := hm.pos
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    · right
      have hlt : ((slopeDistance v : ℤ) + m - v.1.natAbs).natAbs < v.1.natAbs := by
        obtain ⟨j, hj⟩ := hm
        omega
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (dvd_sub h ((Int.dvd_natAbs).2 dvd_rfl)) hlt
      omega
  have hodd' : Odd v.1.natAbs := Int.natAbs_odd.2 hodd
  split_ifs with hev
  · refine hdis.resolve_left fun he => ?_
    exact Nat.not_even_iff_odd.2 hm (he ▸ hpar.2 hev)
  · refine hdis.resolve_right fun he => hev (hpar.1 ?_)
    rw [he, Nat.even_sub (by omega)]
    simp [Nat.not_even_iff_odd.2 hodd', Nat.not_even_iff_odd.2 hm]

/-- A root `± 2 cos (2 π / p)` has degree at least `(p - 1) / 2` over `ℚ`. -/
theorem le_natDegree_of_root {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {s : ℤˣ}
    {q : ℚ[X]} (hq : q ≠ 0)
    (hroot : aeval (((s : ℤ) : ℂ) * (ζ + ζ⁻¹)) q = 0) : p - 1 ≤ 2 * q.natDegree := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  set e := q.natDegree
  set Q : ℚ[X] :=
    ∑ j ∈ Finset.range (e + 1), C (q.coeff j * (s : ℤ) ^ j) * (X ^ 2 + 1) ^ j * X ^ (e - j)
  have hQ : aeval ζ Q = 0 := by
    have key : ∀ j ∈ Finset.range (e + 1),
        aeval ζ (C (q.coeff j * (s : ℤ) ^ j) * (X ^ 2 + 1) ^ j * X ^ (e - j)) =
          ζ ^ e * (algebraMap ℚ ℂ (q.coeff j) * (((s : ℤ) : ℂ) * (ζ + ζ⁻¹)) ^ j) := fun j hj => by
      have hsum : ζ ^ 2 + 1 = ζ * (ζ + ζ⁻¹) := by field_simp
      rw [map_mul, map_mul, aeval_C, map_pow, map_pow, map_add, map_pow, aeval_X, map_one, hsum,
        mul_pow, mul_pow, map_mul, map_pow, map_intCast,
        ← Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hj)), pow_add,
        Nat.add_sub_cancel_left]
      ring
    rw [map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum]
    rw [aeval_eq_sum_range] at hroot
    simp only [Algebra.smul_def] at hroot
    rw [hroot, mul_zero]
  have hdeg : Q.natDegree ≤ 2 * e := natDegree_sum_le_of_forall_le _ _ fun j hj => by
    have := Finset.mem_range.1 hj
    refine natDegree_mul_le.trans ((add_le_add ((natDegree_C_mul_le _ _).trans
      (natDegree_pow_le_of_le j (natDegree_add_le_of_degree_le (natDegree_X_pow_le 2)
        (natDegree_one.le.trans zero_le_two)))) (natDegree_X_pow_le _)).trans ?_)
    omega
  have hc : Q.coeff (2 * e) = q.leadingCoeff * (s : ℤ) ^ e := by
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem e (Finset.self_mem_range_succ e)]
    · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, mul_comm 2 e,
        coeff_pow_of_natDegree_le]
      · simp [coeff_one, e]
      · exact natDegree_add_le_of_degree_le (natDegree_X_pow_le 2)
          (natDegree_one.le.trans zero_le_two)
    · intro j hj hje
      refine coeff_eq_zero_of_natDegree_lt ?_
      have := Finset.mem_range.1 hj
      refine lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans
        (natDegree_pow_le_of_le j (natDegree_add_le_of_degree_le (natDegree_X_pow_le 2)
          (natDegree_one.le.trans zero_le_two)))) (natDegree_X_pow_le _))) ?_
      omega
  have hQ0 : Q ≠ 0 := fun h => by
    rw [h, coeff_zero, eq_comm] at hc
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hq) (pow_ne_zero _ (by simp)) hc
  have h1 := natDegree_le_of_dvd (minpoly.dvd ℚ ζ hQ) hQ0
  rw [← cyclotomic_eq_minpoly_rat hζ hp.pos, natDegree_cyclotomic, Nat.totient_prime hp] at h1
  omega

variable {v : ℤ × ℤ} {f Φ : ℤ[X][X]}

/-- At `c = 0` the square root of a slope with prime first entry is irreducible over `ℚ`. -/
theorem irreducible_map_eval_zero (h : IsSlopeTrace v f) (hΦ : IsSquareRoot v f Φ)
    (hp : v.1.natAbs.Prime) (hodd : Odd v.1) :
    Irreducible ((Φ.map (evalRingHom 0)).map (Int.castRingHom ℚ)) := by
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  set p := v.1.natAbs with hp'
  have hp2 : p ≠ 2 := fun h2 => by
    have := Int.natAbs_odd.2 hodd
    rw [← hp', h2] at this
    exact absurd this (by decide)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set s : ℤˣ := (v.1 + v.2 + 1).negOnePow
  set z : ℂ := ((s : ℤ) : ℂ) * (ζ + ζ⁻¹)
  have hs : s = if Even v.2 then 1 else -1 := by
    have h1 : Even (v.1 + 1) := Int.even_add_one.2 (Int.not_even_iff_odd.2 hodd)
    split_ifs with hb
    · exact Int.negOnePow_even _ (by rw [add_right_comm]; exact h1.add hb)
    · exact Int.negOnePow_odd _
        (by rw [add_right_comm]; exact h1.add_odd (Int.not_even_iff_odd.1 hb))
  have hs2 : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hcheb : (Chebyshev.C ℂ v.1).eval (ζ + ζ⁻¹) = 2 := by
    rw [← Chebyshev.C_natAbs, ← hp', show ζ + ζ⁻¹ = 2 * Complex.cos (2 * Real.pi / p) by
        rw [Complex.two_cos]; simp only [ζ, ← Complex.exp_neg]; congr 2 <;> ring,
      Chebyshev.C_two_mul_complex_cos, show ((p : ℤ) : ℂ) * (2 * Real.pi / p) = 2 * Real.pi by
        push_cast; field_simp [Nat.cast_ne_zero.2 hp.ne_zero],
      Complex.cos_two_pi, mul_one]
  have hchebz : (Chebyshev.C ℂ v.1).eval z = 2 * ((s : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or s with h1 | h1
    · simp [z, h1, hcheb]
    · obtain ⟨k, hk⟩ := Int.natAbs_odd.2 hodd
      rw [show z = -(ζ + ζ⁻¹) by simp [z, h1], h1, ← Chebyshev.C_natAbs, ← hp',
        show -(ζ + ζ⁻¹) = 2 * Complex.cos (2 * Real.pi / p + Real.pi) by
          rw [Complex.cos_add_pi, mul_neg, Complex.two_cos]
          simp only [ζ, ← Complex.exp_neg]; congr 3 <;> ring,
        Chebyshev.C_two_mul_complex_cos, show ((p : ℤ) : ℂ) * (2 * Real.pi / p + Real.pi) =
          ((k + 1 : ℕ) : ℤ) * (2 * Real.pi) + Real.pi by
          have hpk : (p : ℂ) = 2 * k + 1 := by exact_mod_cast hk
          push_cast
          field_simp [Nat.cast_ne_zero.2 hp.ne_zero]
          linear_combination hpk,
        Complex.cos_add_pi, Complex.cos_int_mul_two_pi]
      simp
  set ψ : ℤ[X][X] →+* ℂ := eval₂RingHom ((Int.castRingHom ℂ).comp (evalRingHom 0)) z
  have hψf : ψ f = 2 := by
    have : ψ f = (f.map (evalRingHom 0)).eval₂ (Int.castRingHom ℂ) z := by
      simp only [ψ, coe_eval₂RingHom, eval₂_map]
    rw [this, h.map_eval_zero, eval₂_mul, eval₂_C, ← eval_map, Chebyshev.map_C, hchebz,
      eq_intCast]
    linear_combination 2 * hs2
  have hψK : ψ (abelianForm v.2) ≠ 0 := by
    have hne : ζ + ζ⁻¹ ≠ 2 := fun h2 => by
      have : (ζ - 1) ^ 2 = 0 := by
        have := congrArg (· * ζ) h2
        simp only [add_mul, inv_mul_cancel₀ (hζ.ne_zero hp.ne_zero)] at this
        linear_combination this
      exact hζ.ne_one hp.one_lt (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    rw [abelianForm]
    split_ifs with hb
    · simpa [ψ, z, hs, hb, sub_eq_zero] using hne
    · simp only [ψ, z, hs, hb, if_false, coe_eval₂RingHom, eval₂_sub, eval₂_C, eval₂_X,
        RingHom.comp_apply, coe_evalRingHom, eval_sub, eval_X, eval_ofNat, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, eq_intCast, Int.cast_sub, Int.cast_zero,
        Int.cast_ofNat]
      exact fun h0 => hne (by linear_combination h0)
  have hψΦ : ψ Φ = 0 := by
    have := congrArg ψ hε
    rw [map_sub, hψf, map_ofNat, sub_self, map_mul, map_mul, map_pow, eq_comm] at this
    simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero, hψK, or_false] at this
    exact this.resolve_left (by simp [ψ])
  set Φ₀ := (Φ.map (evalRingHom 0)).map (Int.castRingHom ℚ)
  have hm : Φ₀.Monic := (hΦ.monic.map _).map _
  have hdeg : 2 * Φ₀.natDegree + 1 = p := by
    rw [(hΦ.monic.map _).natDegree_map, hΦ.monic.natDegree_map]
    exact hΦ.natDegree_eq
  have hroot : aeval z Φ₀ = 0 := by
    rw [← hψΦ, aeval_def, eval₂_map, eval₂_map]
    simp only [ψ, coe_eval₂RingHom]
    congr 1
  have hint : IsIntegral ℚ z := ⟨Φ₀, hm, hroot⟩
  have hle := le_natDegree_of_root hp hζ (minpoly.ne_zero hint) (minpoly.aeval ℚ z)
  have heq : minpoly ℚ z = Φ₀ :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ z hroot)
      (by omega)).symm
  rw [← heq]
  exact minpoly.irreducible hint

/-- For a prime first entry and coprime exponents the square root is irreducible over `ℂ`, also
with `x ^ 2` for `c`. -/
theorem irreducible_squareRoot_of_prime (h : IsSlopeTrace v f) (hΦ : IsSquareRoot v f Φ)
    (hp : v.1.natAbs.Prime) (hodd : Odd v.1) {m : ℕ} (hm : Odd m) (hmlt : m < v.1.natAbs)
    (hb : v.1 ∣ v.2 - m ∨ v.1 ∣ v.2 + m)
    (hgcd : Nat.gcd ((v.1.natAbs - 1) / 2) ((m - 1) / 2) = 1) :
    Irreducible (Φ.map (mapRingHom (Int.castRingHom ℂ))) ∧
      Irreducible ((Φ.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom) := by
  set Φq := Φ.map (mapRingHom (Int.castRingHom ℚ))
  have hcomm : Φq.map (evalRingHom 0) = (Φ.map (evalRingHom 0)).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext <;> simp
  have h0 := irreducible_map_eval_zero h hΦ hp hodd
  rw [← hcomm] at h0
  have hΦq : Irreducible Φq :=
    Monic.irreducible_of_irreducible_map (evalRingHom 0) _ (hΦ.monic.map _) h0
  have hex : Nat.Coprime ((topHom ℚ Φq).leadingCoeff.rootMultiplicity 0)
      ((topHom ℚ Φq).leadingCoeff.rootMultiplicity 1) := by
    have hδ := slopeDistance_eq_of_dvd hodd hm hmlt hb
    have e0 : 2 * (topHom ℚ Φq).leadingCoeff.rootMultiplicity 0 = _ :=
      hΦ.two_mul_rootMultiplicity_zero
    have e1 : 2 * (topHom ℚ Φq).leadingCoeff.rootMultiplicity 1 = _ :=
      hΦ.two_mul_rootMultiplicity_one
    obtain ⟨j, hj⟩ := hm
    obtain ⟨k, hk⟩ := Int.natAbs_odd.2 hodd
    rw [hδ] at e0 e1
    have hsum : Nat.Coprime ((m - 1) / 2) ((v.1.natAbs - m) / 2) := by
      rw [show (v.1.natAbs - m) / 2 = k - j by omega, show (m - 1) / 2 = j by omega]
      rw [show (v.1.natAbs - 1) / 2 = k by omega, show (m - 1) / 2 = j by omega] at hgcd
      rw [Nat.coprime_sub_self_right (by omega)]
      exact Nat.Coprime.symm hgcd
    by_cases hev : Even v.2 <;> simp only [hev, if_true, if_false] at e0 e1
    · convert hsum using 1 <;> omega
    · convert hsum.symm using 1 <;> omega
  have hmapC : Φq.map (mapRingHom (algebraMap ℚ ℂ)) = Φ.map (mapRingHom (Int.castRingHom ℂ)) := by
    rw [Polynomial.map_map, mapRingHom_comp]
    congr 2
  have hirr := irreducible_map_of_coprime_rootMultiplicity (hΦ.monic.map _) hΦq hex
  rw [hmapC] at hirr
  refine ⟨hirr, irreducible_map_expand_two (hΦ.monic.map _) hirr ?_⟩
  have hsep := h0.separable.map (f := algebraMap ℚ ℂ)
  convert hsep.squarefree using 1
  rw [← hmapC]
  ext j
  simp [← coeff_zero_eq_eval_zero, aeval_def, eval₂_at_zero]

end Canon.CharacterVariety

end
