import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.LinearCombination

/-!
# Parameters of quiver Hecke algebras

A Khovanov–Lauda–Rouquier algebra depends on a matrix of two-variable polynomials `Q i j`, which
says what a double crossing of strands with colours `i` and `j` is equal to.
-/

noncomputable section

open MvPolynomial

namespace Canon

variable {I : Type*}

/-- Parameters `Q i j ∈ k[u, v]` for the Khovanov–Lauda–Rouquier algebras of a Cartan datum:
`Q i i = 0`, `Q i j (u, v) = Q j i (v, u)`, and for `i ≠ j` the polynomial `Q i j` is homogeneous
of degree `-2 (i · j)` when `u` has degree `i · i` and `v` has degree `j · j`, its coefficient of
`u ^ (-a i j)` being invertible.




-/
structure KLRParameters (D : CartanDatum I) (k : Type*) [CommRing k] where
  /-- The polynomial `Q i j (u, v)`. -/
  Q : I → I → MvPolynomial (Fin 2) k
  Q_self : ∀ i, Q i i = 0
  Q_swap : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i
  isWeightedHomogeneous : ∀ ⦃i j⦄, i ≠ j →
    IsWeightedHomogeneous ![D.dot i i, D.dot j j] (Q i j) (-2 * D.dot i j)
  isUnit_coeff : ∀ ⦃i j⦄, i ≠ j → IsUnit (coeff (Finsupp.single 0 (-D.a i j).toNat) (Q i j))

namespace KLRParameters

variable (D : CartanDatum I) (k : Type*) [CommRing k]

lemma isWeightedHomogeneous_X_pow_a (i j : I) (h : i ≠ j) :
    IsWeightedHomogeneous ![D.dot i i, D.dot j j]
        (X 0 ^ (-D.a i j).toNat : MvPolynomial (Fin 2) k) (-2 * D.dot i j) ∧
      IsWeightedHomogeneous ![D.dot i i, D.dot j j]
        (X 1 ^ (-D.a j i).toNat : MvPolynomial (Fin 2) k) (-2 * D.dot i j) := by
  constructor
  · convert (isWeightedHomogeneous_X k ![D.dot i i, D.dot j j] 0).pow (-D.a i j).toNat
    rw [nsmul_eq_mul, Int.toNat_of_nonneg (by have := D.a_nonpos h; omega)]
    simp [CartanDatum.dot, D.a_self]
    ring
  · convert (isWeightedHomogeneous_X k ![D.dot i i, D.dot j j] 1).pow (-D.a j i).toNat
    rw [nsmul_eq_mul, Int.toNat_of_nonneg (by have := D.a_nonpos h.symm; omega)]
    rw [D.dot_comm i j]
    simp [CartanDatum.dot, D.a_self]
    ring

open scoped Classical in
/-- The parameters of Khovanov and Lauda: `Q i j = 1` for orthogonal colours and
`u ^ (-a i j) + v ^ (-a j i)` for the others; in the simply-laced case this is `u + v`.



-/
def khovanovLauda : KLRParameters D k where
  Q i j := if i = j then 0 else if D.a i j = 0 then 1
    else X 0 ^ (-D.a i j).toNat + X 1 ^ (-D.a j i).toNat
  Q_self i := if_pos rfl
  Q_swap i j := by
    rcases eq_or_ne i j with rfl | h
    · simp
    by_cases ha : D.a i j = 0
    · simp [h, h.symm, ha, D.a_eq_zero_symm ha]
    · have ha' : D.a j i ≠ 0 := fun h0 => ha (D.a_eq_zero_symm h0)
      simp [h, h.symm, ha, ha', add_comm]
  isWeightedHomogeneous i j h := by
    rw [if_neg h]
    by_cases ha : D.a i j = 0
    · rw [if_pos ha]
      simpa [CartanDatum.dot, ha] using isWeightedHomogeneous_one k ![D.dot i i, D.dot j j]
    · rw [if_neg ha]
      exact (isWeightedHomogeneous_X_pow_a D k i j h).1.add
        (isWeightedHomogeneous_X_pow_a D k i j h).2
  isUnit_coeff i j h := by
    rw [if_neg h]
    by_cases ha : D.a i j = 0
    · simp [ha]
    · have h0 : (-D.a i j).toNat ≠ 0 := by have := D.a_nonpos h; omega
      rw [if_neg ha, coeff_add, coeff_X_pow, coeff_X_pow, if_pos rfl, if_neg]
      · simp
      · intro he
        have := DFunLike.congr_fun he 0
        simp at this
        omega

variable {D k}

/-- In the simply-laced case the condition on the numbers of arrows says that there is exactly one
arrow on each edge, so the quiver is an orientation of the Dynkin graph. -/
lemma arrows_mul_lcm_of_isSimplyLaced (hD : D.IsSimplyLaced) {m : I → I → ℕ}
    (hm : ∀ i j, i ≠ j → (m i j + m j i : ℤ) = -D.a i j) (i j : I) (h : i ≠ j) :
    (((m i j + m j i) * Nat.lcm (D.d i) (D.d j) : ℕ) : ℤ) = -D.dot i j := by
  simp [CartanDatum.dot, hD.1 i, hD.1 j, hm i j h]

open scoped Classical in
lemma isWeightedHomogeneous_signed {m : I → I → ℕ}
    (hm : ∀ i j, i ≠ j → (((m i j + m j i) * Nat.lcm (D.d i) (D.d j) : ℕ) : ℤ) = -D.dot i j)
    {i j : I} (h : i ≠ j) :
    IsWeightedHomogeneous ![D.dot i i, D.dot j j]
      ((X 1 ^ (Nat.lcm (D.d i) (D.d j) / D.d j) - X 0 ^ (Nat.lcm (D.d i) (D.d j) / D.d i)) ^ m i j *
        (X 0 ^ (Nat.lcm (D.d i) (D.d j) / D.d i) - X 1 ^ (Nat.lcm (D.d i) (D.d j) / D.d j)) ^ m j i :
        MvPolynomial (Fin 2) k)
      (-2 * D.dot i j) := by
  set L := Nat.lcm (D.d i) (D.d j) with hL
  have h0 : IsWeightedHomogeneous ![D.dot i i, D.dot j j]
      (X 0 ^ (L / D.d i) : MvPolynomial (Fin 2) k) (2 * L) := by
    convert (isWeightedHomogeneous_X k ![D.dot i i, D.dot j j] 0).pow (L / D.d i) using 1
    rw [nsmul_eq_mul, Matrix.cons_val_zero, D.dot_self]
    have e : ((L / D.d i : ℕ) : ℤ) * D.d i = L := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)
    linear_combination -2 * e
  have h1 : IsWeightedHomogeneous ![D.dot i i, D.dot j j]
      (X 1 ^ (L / D.d j) : MvPolynomial (Fin 2) k) (2 * L) := by
    convert (isWeightedHomogeneous_X k ![D.dot i i, D.dot j j] 1).pow (L / D.d j) using 1
    rw [nsmul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, D.dot_self]
    have e : ((L / D.d j : ℕ) : ℤ) * D.d j = L := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right _ _)
    linear_combination -2 * e
  convert ((h1.sub h0).pow (m i j)).mul ((h0.sub h1).pow (m j i)) using 1
  have e := hm i j h
  simp only [← hL, Nat.cast_mul, Nat.cast_add] at e
  simp only [nsmul_eq_mul]
  linear_combination -2 * e

/-- Setting `v = 0` does not change the coefficients of the powers of `u`. -/
lemma coeff_single_zero_aeval (p : MvPolynomial (Fin 2) k) (n : ℕ) :
    coeff (Finsupp.single 0 n) (aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] p) =
      coeff (Finsupp.single 0 n) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d c =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    rcases eq_or_ne (d 1) 0 with hd | hd
    · have hd' : d = Finsupp.single 0 (d 0) := by ext x; fin_cases x <;> simp [hd]
      conv_rhs => rw [hd']
      simp [hd, X_pow_eq_monomial, C_mul_monomial, algebraMap_eq]
    · have hd' : d ≠ Finsupp.single 0 n := fun he => hd (by simp [he])
      simp [zero_pow hd, hd', coeff_monomial]

open scoped Classical in
lemma isUnit_coeff_signed {m : I → I → ℕ}
    (hm : ∀ i j, i ≠ j → (((m i j + m j i) * Nat.lcm (D.d i) (D.d j) : ℕ) : ℤ) = -D.dot i j)
    {i j : I} (h : i ≠ j) :
    IsUnit (coeff (Finsupp.single 0 (-D.a i j).toNat)
      ((X 1 ^ (Nat.lcm (D.d i) (D.d j) / D.d j) - X 0 ^ (Nat.lcm (D.d i) (D.d j) / D.d i)) ^ m i j *
        (X 0 ^ (Nat.lcm (D.d i) (D.d j) / D.d i) - X 1 ^ (Nat.lcm (D.d i) (D.d j) / D.d j)) ^ m j i :
        MvPolynomial (Fin 2) k)) := by
  set L := Nat.lcm (D.d i) (D.d j) with hL
  have hb : L / D.d j ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos (D.d_pos i) (D.d_pos j)) (Nat.dvd_lcm_right _ _))
      (D.d_pos j)).ne'
  have e : (-D.a i j).toNat = L / D.d i * (m i j + m j i) := by
    have e₁ := hm i j h
    have e₂ : ((L / D.d i : ℕ) : ℤ) * D.d i = L := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)
    have e₃ : ((L / D.d i * (m i j + m j i) : ℕ) : ℤ) = -D.a i j := by
      apply mul_left_cancel₀ (show (D.d i : ℤ) ≠ 0 by exact_mod_cast (D.d_pos i).ne')
      simp only [CartanDatum.dot, ← hL, Nat.cast_mul, Nat.cast_add] at e₁ ⊢
      linear_combination e₁ + ((m i j : ℤ) + m j i) * e₂
    rw [← e₃, Int.toNat_natCast]
  rw [e, ← coeff_single_zero_aeval]
  simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_pow hb, zero_sub, sub_zero]
  rw [neg_pow, mul_assoc, ← pow_add, ← pow_mul, show ((-1 : MvPolynomial (Fin 2) k) ^ m i j) =
    C ((-1) ^ m i j) by simp, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  exact isUnit_one.neg.pow _

variable (D k)

open scoped Classical in
/-- The signed parameters of a quiver, possibly with an automorphism, whose Cartan datum is `D`
and which has `m i j` orbits of arrows from `i` to `j`: with `l = lcm (d i, d j)`, `a = l / d i`
and `b = l / d j` one has `Q i j = (v ^ b - u ^ a) ^ m i j * (u ^ a - v ^ b) ^ m j i` for `i ≠ j`.
In the simply-laced case this is `1` for orthogonal colours, `v - u` for an arrow from `i` to `j`
and `u - v` for one back.


-/
def signed (m : I → I → ℕ)
    (hm : ∀ i j, i ≠ j → (((m i j + m j i) * Nat.lcm (D.d i) (D.d j) : ℕ) : ℤ) = -D.dot i j) :
    KLRParameters D k where
  Q i j := if i = j then 0 else
    (X 1 ^ (Nat.lcm (D.d i) (D.d j) / D.d j) - X 0 ^ (Nat.lcm (D.d i) (D.d j) / D.d i)) ^ m i j *
      (X 0 ^ (Nat.lcm (D.d i) (D.d j) / D.d i) - X 1 ^ (Nat.lcm (D.d i) (D.d j) / D.d j)) ^ m j i
  Q_self i := if_pos rfl
  Q_swap i j := by
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm, Nat.lcm_comm (D.d j) (D.d i), mul_comm]
  isWeightedHomogeneous i j h := by
    rw [if_neg h]
    exact isWeightedHomogeneous_signed hm h
  isUnit_coeff i j h := by
    rw [if_neg h]
    exact isUnit_coeff_signed hm h

end KLRParameters

end Canon
