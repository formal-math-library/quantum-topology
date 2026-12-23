import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kernel of a screening derivation on Laurent polynomials

One step of the description of the kernel of a screening operator. If `d` is a derivation of `B`
with `d y = c * e`, then the derivation of `B[T, T⁻¹]` extending it by `T ↦ e * T²` kills exactly
the polynomials in `y + c * T⁻¹` over the kernel of `d`. The step is iterated over the variables
`Y (i, x q²ⁿ)` of one orbit.
-/

open LaurentPolynomial

namespace QuantumAffine

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- An element killed by some power of the derivation `δ` is a polynomial over the kernel of `δ`
in an element `y` whose derivative is a unit of the kernel. -/
theorem exists_polynomial_of_iterate_eq_zero (δ : Derivation ℚ B B) {y : B} {c : Bˣ}
    (hy : δ y = c) (hc : δ (c : B) = 0) (r : ℕ) (p : B) (hp : δ^[r] p = 0) :
    ∃ f : Polynomial B, (∀ j, δ (f.coeff j) = 0) ∧ f.eval y = p := by
  induction r generalizing p with
  | zero => exact ⟨0, by simp, by simpa using hp.symm⟩
  | succ r ih =>
    set u : B := algebraMap ℚ B (r.factorial : ℚ)⁻¹ with hu
    set g : B := δ^[r] p * ↑(c⁻¹ ^ r) * u with hg
    have hcinv : δ ((c⁻¹ : Bˣ) : B) = 0 := by
      have h := congrArg δ c.mul_inv
      rw [Derivation.leibniz, hc, smul_zero, add_zero, Derivation.map_one_eq_zero,
        smul_eq_mul] at h
      exact c.mul_right_eq_zero.mp h
    have hu0 : δ u = 0 := δ.map_algebraMap _
    have hg0 : δ g = 0 := by
      have hk : δ (δ^[r] p) = 0 := by rwa [← Function.iterate_succ_apply' δ r p]
      simp [hg, Derivation.leibniz, Derivation.leibniz_pow, hk, hcinv, hu0]
    have hiter : ∀ (j n : ℕ) (k : B), δ k = 0 →
        δ^[j] (k * y ^ n) = (n.descFactorial j : B) * k * (c : B) ^ j * y ^ (n - j) := by
      intro j n k hk
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Function.iterate_succ_apply', ihj, Nat.descFactorial_succ]
        simp only [Derivation.leibniz, Derivation.leibniz_pow, hy, hk, hc, smul_eq_mul,
          Derivation.map_natCast, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_mul,
          Nat.sub_add_eq, pow_succ]
        ring
    have hfac : (r.factorial : B) * u = 1 := by
      rw [hu, ← map_natCast (algebraMap ℚ B) r.factorial, ← map_mul,
        mul_inv_cancel₀ (by exact_mod_cast r.factorial_ne_zero), map_one]
    have htop : δ^[r] (g * y ^ r) = δ^[r] p := by
      rw [hiter r r g hg0, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, hg,
        show (r.factorial : B) * (δ^[r] p * ↑(c⁻¹ ^ r) * u) * (c : B) ^ r =
          ((r.factorial : B) * u) * δ^[r] p * ((↑(c⁻¹ ^ r) : B) * ↑(c ^ r)) by
            rw [Units.val_pow_eq_pow_val c r]; ring,
        hfac, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_mul, mul_one]
    obtain ⟨f, hf, hfy⟩ := ih (p - g * y ^ r) (by
      rw [iterate_map_sub, htop, sub_self])
    refine ⟨f + Polynomial.monomial r g, fun j => ?_, by simp [hfy]⟩
    rw [Polynomial.coeff_add, map_add, hf j, Polynomial.coeff_monomial]
    split_ifs <;> simp [hg0]

/-- The kernel of the extension of `d` to Laurent polynomials by `T ↦ e * T²` consists of the
polynomials in `y + c * T⁻¹` over the kernel of `d`, when `d y = c * e` with `c` a unit killed
by `d` and `e` a unit. -/
theorem exists_polynomial_of_laurent_derivation_eq_zero
    (D : Derivation ℚ B[T;T⁻¹] B[T;T⁻¹]) (d : Derivation ℚ B B) {y : B} {c e : Bˣ}
    (hy : d y = c * e) (hc : d (c : B) = 0) (hDC : ∀ b, D (C b) = C (d b))
    (hDT : D (T 1) = C (e : B) * T 2) {P : B[T;T⁻¹]} (hP : D P = 0) :
    ∃ f : Polynomial B, (∀ j, d (f.coeff j) = 0) ∧
      P = f.eval₂ C (C y + C (c : B) * T (-1)) := by
  set δ : Derivation ℚ B B := ((e⁻¹ : Bˣ) : B) • d with hδ
  have hδ_apply : ∀ b, δ b = ((e⁻¹ : Bˣ) : B) * d b := fun b => rfl
  have hDneg : D (T (-1)) = -C (e : B) := by
    have h : D (T (1 + -1) : B[T;T⁻¹]) = 0 := by
      rw [show (1 : ℤ) + -1 = 0 by norm_num, T_zero, Derivation.map_one_eq_zero]
    rw [T_add, Derivation.leibniz, hDT, smul_eq_mul, smul_eq_mul, ← mul_left_comm,
      ← T_add] at h
    have h' : T (-1) * (T 1 * D (T (-1)) + C (e : B) * T (-1 + 2)) = 0 := by rw [h, mul_zero]
    rw [mul_add, ← mul_assoc, ← T_add, mul_left_comm (T (-1)) (C (e : B)), ← T_add,
      show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) + (-1 + 2) = 0 by norm_num, T_zero,
      one_mul, mul_one] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hDn : ∀ n : ℤ, D (T n) = C ((n : B) * e) * T (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [T_add, Derivation.leibniz, ih, hDT, smul_eq_mul, smul_eq_mul,
        ← mul_left_comm, ← T_add, ← mul_left_comm, ← T_add,
        show (n : ℤ) + 2 = (n : ℤ) + 1 + 1 by ring, show 1 + ((n : ℤ) + 1) = n + 1 + 1 by ring]
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, map_mul, map_add, map_one]
      ring
    | pred n ih =>
      rw [sub_eq_add_neg, T_add, Derivation.leibniz, ih, hDneg, smul_eq_mul, smul_eq_mul,
        ← mul_left_comm (C ((((-n : ℤ)) : B) * e)), ← T_add,
        show -1 + (-(n : ℤ) + 1) = -n by ring, show -(n : ℤ) + -1 + 1 = -n by ring]
      simp only [Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_one, map_mul, map_add,
        map_neg, map_one]
      ring
  have hcoeff : ∀ (Q : B[T;T⁻¹]) (n : ℤ),
      (D Q).coeff n = d (Q.coeff n) + ((n - 1 : ℤ) : B) * e * Q.coeff (n - 1) := by
    intro Q n
    induction Q using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
      ring
    | C_mul_T m a =>
      rw [Derivation.leibniz, hDC, hDn, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_mul,
        mul_comm (T m), ← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply]
      rw [apply_ite d, map_zero]
      by_cases h : m + 1 = n
      · subst h
        simp; ring
      · simp [h, show ¬ m = n - 1 by omega, add_comm]
  have hunit : ∀ n : ℤ, n ≠ 0 → IsUnit ((n : B)) := fun n hn => by
    rw [← map_intCast (algebraMap ℚ B) n]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)).map _
  have hpos : ∀ n : ℤ, 0 < n → P.coeff n = 0 := by
    by_contra h
    push Not at h
    obtain ⟨n, hn, hne⟩ := h
    obtain ⟨N, hN, hNmax⟩ := P.coeff.support.exists_max_image id ⟨n, Finsupp.mem_support_iff.mpr hne⟩
    have hnN : n ≤ N := hNmax n (Finsupp.mem_support_iff.mpr hne)
    have h1 := hcoeff P (N + 1)
    rw [hP, add_sub_cancel_right] at h1
    have h2 : P.coeff (N + 1) = 0 := Finsupp.notMem_support_iff.mp fun hm => by
      have := hNmax (N + 1) hm
      simp only [id] at this
      omega
    rw [h2, map_zero, zero_add] at h1
    exact Finsupp.mem_support_iff.mp hN
      ((((hunit N (by omega)).mul e.isUnit).mul_right_eq_zero).mp h1.symm)
  have hstep : ∀ (Q : B[T;T⁻¹]), D Q = 0 → ∀ k : ℕ,
      δ (Q.coeff (-(k : ℤ))) = ((k + 1 : ℕ) : B) * Q.coeff (-((k + 1 : ℕ) : ℤ)) := by
    intro Q hQ k
    have h1 := hcoeff Q (-(k : ℤ))
    rw [hQ, show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h1
    have h2 : d (Q.coeff (-(k : ℤ))) = ((k + 1 : ℕ) : B) * e * Q.coeff (-((k + 1 : ℕ) : ℤ)) := by
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_neg, Int.cast_natCast] at h1
      linear_combination -h1
    rw [hδ_apply, h2, ← mul_assoc, mul_left_comm, e.inv_mul, mul_one]
  have hiter : ∀ k : ℕ, δ^[k] (P.coeff 0) = (k.factorial : B) * P.coeff (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.map_natCast,
        smul_zero, add_zero, smul_eq_mul, hstep P hP, Nat.factorial_succ, Nat.cast_mul]
      ring
  obtain ⟨r, hr⟩ : ∃ r : ℕ, P.coeff (-(r : ℤ)) = 0 := by
    by_contra h
    push Not at h
    exact Set.infinite_range_of_injective (f := fun r : ℕ => -(r : ℤ))
      (fun a b hab => by simpa using hab)
      (P.coeff.support.finite_toSet.subset (by rintro _ ⟨r, rfl⟩; simpa using h r))
  have hδy : δ y = (c : B) := by rw [hδ_apply, hy, mul_left_comm, e.inv_mul, mul_one]
  obtain ⟨f, hf, hfy⟩ := exists_polynomial_of_iterate_eq_zero δ hδy
    (by rw [hδ_apply, hc, mul_zero]) r (P.coeff 0) (by rw [hiter, hr, mul_zero])
  have hf' : ∀ j, d (f.coeff j) = 0 := fun j =>
    (e⁻¹).isUnit.mul_right_eq_zero.mp ((hδ_apply _).symm.trans (hf j))
  refine ⟨f, hf', ?_⟩
  set t : B[T;T⁻¹] := C y + C (c : B) * T (-1)
  have hDt : D t = 0 := by
    rw [map_add, hDC, hy, Derivation.leibniz, hDC, hc, hDneg]
    simp
  have hQ : D (f.eval₂ C t) = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDC, hf' j, hDt]
    simp
  let proj : Polynomial B →ₐ[B] B[T;T⁻¹] := Polynomial.aeval (T (-1))
  have hproj : ∀ g : Polynomial B, proj g = (Polynomial.toLaurent g).invert := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial j b =>
      simp [proj, Polynomial.toLaurent_C_mul_T, Polynomial.aeval_monomial, T_pow]
  have hev : f.eval₂ C t = proj (f.comp (Polynomial.C y + Polynomial.C (c : B) * Polynomial.X)) := by
    simp [proj, t, Polynomial.aeval_def, Polynomial.eval₂_comp,
      show algebraMap B B[T;T⁻¹] = C from RingHom.ext fun b => (C_eq_algebraMap b).symm]
  have hQneg : ∀ n : ℤ, 0 < n → (f.eval₂ C t).coeff n = 0 := fun n hn => by
    rw [hev, hproj, invert_apply]
    refine Finsupp.notMem_support_iff.mp fun h => ?_
    rw [support_coeff_toLaurent] at h
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
    simp only [Nat.castEmbedding_apply] at ha
    omega
  have hQ0 : (f.eval₂ C t).coeff 0 = P.coeff 0 := by
    rw [hev, hproj, invert_apply, neg_zero, ← hfy, coeff_toLaurent]
    exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ 0).trans
      (show (f.comp _).coeff 0 = _ by simp [Polynomial.coeff_zero_eq_eval_zero])
  have hnonpos : ∀ k : ℕ, (f.eval₂ C t).coeff (-(k : ℤ)) = P.coeff (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => simpa using hQ0
    | succ k ih =>
      have h1 := hstep _ hQ k
      rw [ih, hstep P hP] at h1
      have hu : IsUnit (((k + 1 : ℕ) : B)) := by
        simpa using hunit ((k + 1 : ℕ) : ℤ) (by omega)
      exact (hu.mul_left_cancel h1).symm
  refine LaurentPolynomial.ext fun n => ?_
  rcases lt_or_ge 0 n with hn | hn
  · rw [hpos n hn, hQneg n hn]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    exact (hnonpos k).symm

end QuantumAffine
