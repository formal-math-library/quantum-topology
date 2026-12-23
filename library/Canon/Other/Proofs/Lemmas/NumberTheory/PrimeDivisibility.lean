import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Divisibility of algebraic integers by rational primes and by `ζ - 1`
-/

open Polynomial Finset

namespace Canon

variable {K : Type*} [Field K] [CharZero K]

/-- An element that is divisible by all powers of `p` among algebraic integers vanishes. -/
theorem eq_zero_of_forall_isIntegral_pow_mul {p : ℕ} (hp : 1 < p) {x : K}
    (h : ∀ k : ℕ, ∃ w, IsIntegral ℤ w ∧ x = (p : K) ^ k * w) : x = 0 := by
  by_contra hx0
  obtain ⟨x', hx', hxx'⟩ := h 0
  have hx : IsIntegral ℤ x := by simpa [hxx'] using hx'
  have hQ : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hg0 : (minpoly ℤ x).coeff 0 ≠ 0 := fun h0 =>
    minpoly.coeff_zero_ne_zero hx.tower_top hx0 (by rw [hQ, coeff_map, h0, map_zero])
  have key : ∀ k : ℕ, ((p : ℤ) ^ k) ∣ (minpoly ℤ x).coeff 0 := by
    intro k
    obtain ⟨w, hw, hxw⟩ := h k
    have hdvd : minpoly ℤ x ∣ (minpoly ℤ w).scaleRoots ((p : ℤ) ^ k) := by
      refine minpoly.isIntegrallyClosed_dvd hx ?_
      convert scaleRoots_aeval_eq_zero (r := ((p : ℤ) ^ k)) (minpoly.aeval ℤ w) using 2
      simp [hxw]
    have hdeg : (minpoly ℤ w).natDegree ≤ (minpoly ℤ x).natDegree := by
      have hw' : aeval w ((minpoly ℚ x).scaleRoots (((p : ℚ) ^ k)⁻¹)) = 0 := by
        convert scaleRoots_aeval_eq_zero (r := (((p : ℚ) ^ k)⁻¹)) (minpoly.aeval ℚ x) using 2
        have : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        simp [hxw, this]
      have := natDegree_le_of_dvd (minpoly.dvd ℚ w hw')
        (scaleRoots_ne_zero (minpoly.ne_zero hx.tower_top) _)
      rwa [natDegree_scaleRoots, hQ, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hw,
        (minpoly.monic hw).natDegree_map, (minpoly.monic hx).natDegree_map] at this
    have heq : (minpoly ℤ w).scaleRoots ((p : ℤ) ^ k) = minpoly ℤ x :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx)
        ((monic_scaleRoots_iff _).2 (minpoly.monic hw)) hdvd (by rwa [natDegree_scaleRoots])
    rw [← heq, coeff_scaleRoots]
    exact Dvd.dvd.mul_left (dvd_pow_self _ (by simpa using (minpoly.natDegree_pos hw).ne')) _
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hg0)
    (Int.natCast_dvd.1 (by exact_mod_cast key ((minpoly ℤ x).coeff 0).natAbs) :
      p ^ ((minpoly ℤ x).coeff 0).natAbs ∣ ((minpoly ℤ x).coeff 0).natAbs)
  exact absurd hle (Nat.lt_pow_self hp).not_ge

/-- For a `p ^ e`-th root of unity `ζ`, the element `(ζ - 1) ^ (p ^ e)` is a multiple of `p` in
`ℤ[ζ]`. -/
theorem exists_mem_adjoin_sub_one_pow_eq {A : Type*} [CommRing A] {p e : ℕ} (hp : p.Prime) {ζ : A}
    (h : ζ ^ p ^ e = 1) :
    ∃ w ∈ Algebra.adjoin ℤ ({ζ} : Set A), (ζ - 1) ^ p ^ e = (p : A) * w := by
  let S := Algebra.adjoin ℤ ({ζ} : Set A)
  let z : S := ⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  have hz : z ^ p ^ e = 1 := Subtype.ext (by simpa [z] using h)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (z - 1) 1 e
  simp only [sub_add_cancel, hz, one_pow, mul_one] at hr
  refine ⟨((-((z - 1) * r) : S) : A), Subtype.prop _, ?_⟩
  have : (z - 1) ^ p ^ e = (p : S) * (-((z - 1) * r)) := by linear_combination -hr
  simpa [z] using congrArg (fun t : S => (t : A)) this

/-- An integer that is an algebraic-integer multiple of `ζ - 1`, for `ζ` a primitive `p`-th root
of unity, is divisible by `p`. -/
theorem prime_dvd_of_intCast_eq_sub_one_mul {p : ℕ} (hp : p.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {n : ℤ} {w : K} (hw : IsIntegral ℤ w)
    (h : (n : K) = (ζ - 1) * w) : (p : ℤ) ∣ n := by
  have hζi : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨s, hs, hps⟩ :=
    exists_mem_adjoin_sub_one_pow_eq (e := 1) hp (by simpa using hζ.pow_eq_one)
  rw [pow_one] at hps
  have hs' : IsIntegral ℤ s := IsIntegral.of_mem_of_fg _ hζi.fg_adjoin_singleton _ hs
  have hint : IsIntegral ℤ (((n : ℚ) ^ p / p : ℚ) : K) := by
    have e : (((n : ℚ) ^ p / p : ℚ) : K) = s * w ^ p := by
      push_cast
      rw [h, mul_pow, hps]
      field_simp
    rw [e]
    exact hs'.mul (hw.pow p)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).1 (by simpa using hint) :
      IsIntegral ℤ ((n : ℚ) ^ p / p))
  refine (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (n := p) ⟨m, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [eq_div_iff hpq] at hm
  exact_mod_cast (by simpa [mul_comm] using hm.symm : (n : ℚ) ^ p = p * m)

end Canon
