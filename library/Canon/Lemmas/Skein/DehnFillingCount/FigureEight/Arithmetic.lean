/-
Arithmetic of the equations that cut out the irreducible characters of the Dehn fillings of the
figure-eight knot.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Arithmetic of the fillings of the figure-eight knot

For a meridian eigenvalue `m` with inverse `n`, put `u = m ^ 2 + n ^ 2`.  Riley's relation of the
figure-eight knot is `t ^ 2 + (3 - u) * (1 - t) = 0` and the eigenvalue `l` of the longitude is
`n ^ 4 - 2 n ^ 2 - 1 + m ^ 2 + (n ^ 2 - m ^ 2) t`; on Riley's relation it satisfies
`l + l⁻¹ = u ^ 2 - u - 4`.

The arithmetic fact behind the reducedness of the character scheme of the `p / q` filling is
`Skein.FigureEightFilling.sq_mul_ne_of_isIntegral`: for coprime `p`, `q` with `|p| ≠ 4 |q|` no
algebraic integer `u` satisfies `p ^ 2 (u - 3) (u + 1) = 4 q ^ 2 (2 u - 1) ^ 2`.
-/

open Polynomial

namespace Skein

namespace FigureEightFilling

section Ring

variable {R : Type*} [CommRing R]

/-- Riley's relation of the figure-eight knot at a meridian eigenvalue `m` with inverse `n`. -/
def rileyRel (m n t : R) : R :=
  t ^ 2 + (3 - (m ^ 2 + n ^ 2)) * (1 - t)

/-- The eigenvalue of the longitude of the figure-eight knot at a meridian eigenvalue `m` with
inverse `n` and the parameter `t` of Riley's relation. -/
def longitudeEntry (m n t : R) : R :=
  n ^ 4 - 2 * n ^ 2 - 1 + m ^ 2 + (n ^ 2 - m ^ 2) * t

/-- Riley's relation does not distinguish `m` from its inverse. -/
theorem rileyRel_swap (m n t : R) : rileyRel n m t = rileyRel m n t := by
  unfold rileyRel
  ring

/-- A ring homomorphism commutes with Riley's relation. -/
theorem map_rileyRel {S : Type*} [CommRing S] (f : R →+* S) (m n t : R) :
    f (rileyRel m n t) = rileyRel (f m) (f n) (f t) := by
  simp [rileyRel, map_ofNat]

/-- A ring homomorphism commutes with the eigenvalue of the longitude. -/
theorem map_longitudeEntry {S : Type*} [CommRing S] (f : R →+* S) (m n t : R) :
    f (longitudeEntry m n t) = longitudeEntry (f m) (f n) (f t) := by
  simp [longitudeEntry, map_ofNat]

/-- The eigenvalues of the longitude at `m` and at its inverse add up to `u ^ 2 - u - 4`. -/
theorem longitudeEntry_add_swap (m n t : R) (h : m * n = 1) :
    longitudeEntry m n t + longitudeEntry n m t =
      (m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 + n ^ 2) - 4 := by
  unfold longitudeEntry
  linear_combination (-2 * (m * n + 1)) * h

/-- The product of the eigenvalues of the longitude at `m` and at its inverse differs from one by
a multiple of Riley's relation. -/
theorem longitudeEntry_mul_swap (m n t : R) (h : m * n = 1) :
    longitudeEntry m n t * longitudeEntry n m t =
      1 - (n ^ 2 - m ^ 2) ^ 2 * rileyRel m n t := by
  unfold longitudeEntry rileyRel
  grind

/-- On Riley's relation the eigenvalues of the longitude at `m` and at its inverse are inverse to
each other. -/
theorem longitudeEntry_mul_swap_eq_one {m n t : R} (h : m * n = 1) (ht : rileyRel m n t = 0) :
    longitudeEntry m n t * longitudeEntry n m t = 1 := by
  rw [longitudeEntry_mul_swap m n t h, ht, mul_zero, sub_zero]

end Ring

section Integer

/-- An algebraic integer annihilated by an integral quadratic polynomial is an integer, or the
leading coefficient of the polynomial divides the other two. -/
theorem exists_intCast_or_dvd_of_quadratic {u : ℂ} (hu : IsIntegral ℤ u) {a b c : ℤ} (ha : a ≠ 0)
    (h : (a : ℂ) * u ^ 2 + b * u + c = 0) :
    (∃ k : ℤ, u = k) ∨ (a ∣ b ∧ a ∣ c) := by
  set Q : ℤ[X] := C a * X ^ 2 + C b * X + C c with hQ
  have hQ0 : aeval u Q = 0 := by
    simpa [hQ] using h
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hu hQ0
  have hdeg : Q.natDegree = 2 := natDegree_quadratic ha
  have hQne : Q ≠ 0 := ne_zero_of_natDegree_gt (hdeg ▸ Nat.two_pos)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hQne (by rw [hr, mul_zero])
  have hm := minpoly.monic hu
  have hsum : (minpoly ℤ u).natDegree + r.natDegree = 2 := by
    rw [← natDegree_mul hm.ne_zero hr0, ← hr, hdeg]
  have hpos := minpoly.natDegree_pos hu
  rcases (show (minpoly ℤ u).natDegree = 1 ∨ (minpoly ℤ u).natDegree = 2 by omega) with h1 | h2
  · left
    refine ⟨-(minpoly ℤ u).coeff 0, ?_⟩
    have h' := minpoly.aeval ℤ u
    rw [hm.eq_X_add_C h1] at h'
    simp only [map_add, aeval_X, eq_intCast, map_intCast] at h'
    rw [Int.cast_neg]
    linear_combination h'
  · right
    obtain ⟨k, rfl⟩ := natDegree_eq_zero.1 (show r.natDegree = 0 by omega)
    have hc : ∀ i, Q.coeff i = (minpoly ℤ u).coeff i * k := fun i => by
      rw [hr, coeff_mul_C]
    have hk : a = k := by
      have h' := hc 2
      rw [show (minpoly ℤ u).coeff 2 = 1 by rw [← h2]; exact hm.coeff_natDegree, one_mul] at h'
      simpa [hQ, coeff_X, coeff_C, -eq_intCast] using h'
    subst hk
    constructor
    · exact ⟨(minpoly ℤ u).coeff 1, by
        rw [mul_comm]; simpa [hQ, coeff_X, coeff_C, -eq_intCast] using hc 1⟩
    · exact ⟨(minpoly ℤ u).coeff 0, by
        rw [mul_comm]; simpa [hQ, coeff_X, coeff_C, -eq_intCast] using hc 0⟩

/-- Two squares of integers that differ by four are four and zero. -/
theorem eq_zero_of_sq_sub_sq_eq_four {a r : ℤ} (h : a ^ 2 - r ^ 2 = 4) : r = 0 := by
  have h' : (a - r) * (a + r) = 4 := by linear_combination h
  obtain ⟨h1, h2⟩ := abs_le.1 (Int.le_of_dvd (by norm_num) ((abs_dvd _ _).2 (Dvd.intro _ h')))
  obtain ⟨h3, h4⟩ :=
    abs_le.1 (Int.le_of_dvd (by norm_num) ((abs_dvd _ _).2 (Dvd.intro_left _ h')))
  have ha1 : a ≤ 4 := by omega
  have ha2 : -4 ≤ a := by omega
  have hr1 : r ≤ 4 := by omega
  have hr2 : -4 ≤ r := by omega
  interval_cases a <;> interval_cases r <;> simp_all

/-- For coprime integers `p`, `q` with `p`, `q` nonzero and `|p| ≠ 4 |q|` no algebraic integer `u`
satisfies `p ^ 2 (u - 3) (u + 1) = 4 q ^ 2 (2 u - 1) ^ 2`. -/
theorem sq_mul_ne_of_isIntegral {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (h4 : |p| ≠ 4 * |q|) {u : ℂ} (hu : IsIntegral ℤ u) :
    (p : ℂ) ^ 2 * (u - 3) * (u + 1) ≠ 4 * (q : ℂ) ^ 2 * (2 * u - 1) ^ 2 := by
  intro h
  have hfac : p ^ 2 - 16 * q ^ 2 = (|p| - 4 * |q|) * (|p| + 4 * |q|) := by
    rw [← sq_abs p, ← sq_abs q]
    ring
  have hbig : 5 ≤ |p| + 4 * |q| := by
    have := abs_pos.2 hp
    have := abs_pos.2 hq
    omega
  have ha : p ^ 2 - 16 * q ^ 2 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.2 h4) (by omega)
  rcases exists_intCast_or_dvd_of_quadratic hu (b := 16 * q ^ 2 - 2 * p ^ 2)
      (c := -3 * p ^ 2 - 4 * q ^ 2) ha (by push_cast; linear_combination h) with ⟨k, rfl⟩ | ⟨hb, hc⟩
  · have hk : p ^ 2 * ((k - 1) ^ 2 - 4) = (2 * q * (2 * k - 1)) ^ 2 := by
      have h' : (p : ℂ) ^ 2 * ((k - 1) ^ 2 - 4) = (2 * q * (2 * k - 1)) ^ 2 := by
        linear_combination h
      exact_mod_cast h'
    obtain ⟨r, hr⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hk.symm⟩
    rw [hr, mul_pow] at hk
    have hr2 := mul_left_cancel₀ (pow_ne_zero 2 hp) hk
    have hr0 : r = 0 := eq_zero_of_sq_sub_sq_eq_four (a := k - 1) (by linear_combination hr2)
    rw [hr0, mul_zero] at hr
    rcases mul_eq_zero.1 hr with h0 | h0
    · exact hq (by omega)
    · omega
  · have h1 : p ^ 2 - 16 * q ^ 2 ∣ p ^ 2 := by
      have := (dvd_add dvd_rfl hb).neg_right
      ring_nf at this ⊢
      exact this
    have h2 : p ^ 2 - 16 * q ^ 2 ∣ 4 * q ^ 2 := by
      have := (dvd_add hc (h1.mul_left 3)).neg_right
      ring_nf at this ⊢
      exact this
    obtain ⟨x, y, hxy⟩ := (hpq.pow (m := 2) (n := 2))
    have h3 : p ^ 2 - 16 * q ^ 2 ∣ 4 := by
      rw [show (4 : ℤ) = 4 * x * p ^ 2 + y * (4 * q ^ 2) by linear_combination -4 * hxy]
      exact dvd_add (h1.mul_left _) (h2.mul_left _)
    have h5 : |p ^ 2 - 16 * q ^ 2| ≤ 4 := Int.le_of_dvd (by norm_num) ((abs_dvd _ _).2 h3)
    rw [hfac, abs_mul, abs_of_pos (show 0 < |p| + 4 * |q| by omega)] at h5
    have h6 : 1 ≤ |(|p| - 4 * |q|)| := Int.one_le_abs (sub_ne_zero.2 h4)
    nlinarith

end Integer

/-- For a root of unity `m` with inverse `n` the number `m ^ 2 + n ^ 2` is not three. -/
theorem sq_add_sq_ne_three {m n : ℂ} {p : ℤ} (hp : p ≠ 0) (hmn : m * n = 1) (h : m ^ p = 1) :
    m ^ 2 + n ^ 2 ≠ 3 := by
  intro h3
  have hm : ‖m‖ = 1 := by
    refine Complex.norm_eq_one_of_pow_eq_one (n := p.natAbs) ?_ (Int.natAbs_ne_zero.2 hp)
    rcases Int.natAbs_eq p with hp' | hp' <;> rw [hp'] at h
    · exact_mod_cast h
    · rwa [zpow_neg, inv_eq_one, zpow_natCast] at h
  have hn : ‖n‖ = 1 := by
    have := congrArg norm hmn
    rwa [norm_mul, hm, one_mul, norm_one] at this
  have := norm_add_le (m ^ 2) (n ^ 2)
  rw [h3, norm_pow, norm_pow, hm, hn] at this
  norm_num at this

end FigureEightFilling

end Skein
