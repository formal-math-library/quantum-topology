import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Sequences given by polynomials and their linear coefficient

A sequence in a `ℚ`-algebra that is given by a polynomial is given by exactly one, so it has a
linear coefficient: this is additive, kills a product of two sequences vanishing at `0`, and
commutes with maps of algebras.  Partial sums of such a sequence are again of this kind.

## Main definitions

* `IsPolynomialSequence F`: `F n` is a polynomial in `n`.
* `linearCoefficient F`: its linear coefficient.

## Main results

* `IsPolynomialSequence.eq_of_eval_eq`: uniqueness of the polynomial.
* `IsPolynomialSequence.sum_range`: partial sums.
* `IsPolynomialSequence.of_succ_sub`: a sequence with a polynomial difference sequence.
* `linearCoefficient_mul_eq_zero`: products of sequences vanishing at `0`.
-/

universe u v

open Polynomial

variable {T : Type u} [CommRing T]

/-- `F n` is a polynomial in `n`. -/
def IsPolynomialSequence (F : ℕ → T) : Prop :=
  ∃ P : T[X], ∀ n : ℕ, P.eval (n : T) = F n

open Classical in
/-- The coefficient of `n` in the polynomial giving `F n`, and `0` if there is none. -/
noncomputable def linearCoefficient (F : ℕ → T) : T :=
  if h : IsPolynomialSequence F then h.choose.coeff 1 else 0

namespace IsPolynomialSequence

/-- Constants. -/
theorem const (a : T) : IsPolynomialSequence fun _ => a :=
  ⟨C a, fun _ => eval_C⟩

/-- The sequence `n ↦ n a`. -/
theorem natCast_mul (a : T) : IsPolynomialSequence fun n => (n : T) * a :=
  ⟨X * C a, fun n => by rw [eval_mul, eval_X, eval_C]⟩

/-- Sums. -/
theorem add {F G : ℕ → T} (hF : IsPolynomialSequence F) (hG : IsPolynomialSequence G) :
    IsPolynomialSequence fun n => F n + G n :=
  ⟨hF.choose + hG.choose, fun n => by rw [eval_add, hF.choose_spec, hG.choose_spec]⟩

/-- Products. -/
theorem mul {F G : ℕ → T} (hF : IsPolynomialSequence F) (hG : IsPolynomialSequence G) :
    IsPolynomialSequence fun n => F n * G n :=
  ⟨hF.choose * hG.choose, fun n => by rw [eval_mul, hF.choose_spec, hG.choose_spec]⟩

/-- Multiples. -/
theorem const_mul {F : ℕ → T} (c : T) (hF : IsPolynomialSequence F) :
    IsPolynomialSequence fun n => c * F n :=
  (const c).mul hF

/-- Finite sums. -/
theorem sum {ι : Type v} (s : Finset ι) {F : ι → ℕ → T}
    (hF : ∀ i ∈ s, IsPolynomialSequence (F i)) :
    IsPolynomialSequence fun n => ∑ i ∈ s, F i n := by
  choose P hP using hF
  refine ⟨∑ i ∈ s.attach, P i.1 i.2, fun n => ?_⟩
  rw [eval_finsetSum]
  refine Eq.trans ?_ (Finset.sum_attach s fun i => F i n)
  exact Finset.sum_congr rfl fun i _ => hP i.1 i.2 n

/-- Images under maps of rings. -/
theorem map {T' : Type v} [CommRing T'] (φ : T →+* T') {F : ℕ → T}
    (hF : IsPolynomialSequence F) : IsPolynomialSequence fun n => φ (F n) :=
  ⟨hF.choose.map φ, fun n => by
    rw [← map_natCast φ, eval_map_apply, hF.choose_spec]⟩

variable [Algebra ℚ T]

/-- A polynomial vanishing at the natural numbers is zero. -/
theorem eq_zero_of_eval_eq_zero {P : T[X]} (h : ∀ n : ℕ, P.eval (n : T) = 0) : P = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree < d := ⟨_, Nat.lt_succ_self _⟩
  let M : Matrix (Fin d) (Fin d) T := Matrix.vandermonde fun i : Fin d => ((i : ℕ) : T)
  have hM : IsUnit M.det := by
    have hq : IsUnit (Matrix.vandermonde fun i : Fin d => ((i : ℕ) : ℚ)).det := by
      rw [isUnit_iff_ne_zero, Ne, Matrix.det_vandermonde_eq_zero_iff]
      rintro ⟨i, j, hij, hne⟩
      exact hne (Fin.ext (by exact_mod_cast hij))
    have hmap : M = (Matrix.vandermonde fun i : Fin d => ((i : ℕ) : ℚ)).map (algebraMap ℚ T) := by
      ext i j
      simp [M, Matrix.vandermonde_apply]
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hq.map (algebraMap ℚ T)
  have hv : M.mulVec (fun i : Fin d => P.coeff i) = 0 := by
    funext i
    rw [Pi.zero_apply, ← h i, eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range
      (fun j => P.coeff j * ((i : ℕ) : T) ^ j)]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).2 hM)
  have hzero := hinj (hv.trans (M.mulVec_zero).symm)
  refine ext fun i => ?_
  rw [coeff_zero]
  rcases lt_or_ge i d with hi | hi
  · exact congrFun hzero ⟨i, hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (hd.trans_le hi)

/-- **The polynomial of a sequence is unique.** -/
theorem eq_of_eval_eq {P Q : T[X]} (h : ∀ n : ℕ, P.eval (n : T) = Q.eval (n : T)) : P = Q :=
  sub_eq_zero.1 (eq_zero_of_eval_eq_zero fun n => by rw [eval_sub, h, sub_self])

/-- **Partial sums of a polynomial sequence are polynomial.** -/
theorem sum_range {F : ℕ → T} (hF : IsPolynomialSequence F) :
    IsPolynomialSequence fun n => ∑ j ∈ Finset.range n, F j := by
  obtain ⟨P, hP⟩ := hF
  have hpow : ∀ p : ℕ, IsPolynomialSequence fun n => ∑ j ∈ Finset.range n, (j : T) ^ p := by
    intro p
    refine ⟨(C ((p : ℚ) + 1)⁻¹ * (Polynomial.bernoulli p.succ - C (_root_.bernoulli p.succ))).map
      (algebraMap ℚ T), fun n => ?_⟩
    have e : (((p : ℚ) + 1)⁻¹ * ((Polynomial.bernoulli p.succ).eval (n : ℚ) -
        _root_.bernoulli p.succ)) = ∑ j ∈ Finset.range n, (j : ℚ) ^ p := by
      rw [← sum_range_pow_eq_bernoulli_sub, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_add_one_ne_zero p), one_mul]
    rw [← map_natCast (algebraMap ℚ T) n, eval_map_apply, eval_mul, eval_C, eval_sub, eval_C, e,
      map_sum]
    simp
  have hsum := sum (Finset.range (P.natDegree + 1))
    (F := fun i n => P.coeff i * ∑ j ∈ Finset.range n, (j : T) ^ i)
    fun i _ => (hpow i).const_mul _
  obtain ⟨Q, hQ⟩ := hsum
  refine ⟨Q, fun n => ?_⟩
  change Q.eval (n : T) = ∑ j ∈ Finset.range n, F j
  rw [hQ, Finset.sum_congr rfl fun j _ => (hP j).symm.trans (eval_eq_sum_range (p := P) (j : T)),
    Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- **A sequence with a polynomial difference sequence is polynomial.** -/
theorem of_succ_sub {F : ℕ → T} (h : IsPolynomialSequence fun n => F (n + 1) - F n) :
    IsPolynomialSequence F := by
  obtain ⟨P, hP⟩ := h.sum_range.add (const (F 0))
  refine ⟨P, fun n => (hP n).trans ?_⟩
  beta_reduce
  rw [Finset.sum_range_sub, sub_add_cancel]

end IsPolynomialSequence

section LinearCoefficient

variable [Algebra ℚ T] {F G : ℕ → T}

/-- The linear coefficient is that of any polynomial giving the sequence. -/
theorem linearCoefficient_eq {P : T[X]} (h : ∀ n : ℕ, P.eval (n : T) = F n) :
    linearCoefficient F = P.coeff 1 := by
  have hF : IsPolynomialSequence F := ⟨P, h⟩
  rw [linearCoefficient, dif_pos hF]
  congr 1
  exact IsPolynomialSequence.eq_of_eval_eq fun n => (hF.choose_spec n).trans (h n).symm

/-- The linear coefficient of `n ↦ n a` is `a`. -/
theorem linearCoefficient_natCast_mul (a : T) : linearCoefficient (fun n => (n : T) * a) = a := by
  rw [linearCoefficient_eq (P := X * C a) fun n => by rw [eval_mul, eval_X, eval_C]]
  simp

/-- Constants have linear coefficient zero. -/
theorem linearCoefficient_const (a : T) : linearCoefficient (fun _ : ℕ => a) = 0 := by
  rw [linearCoefficient_eq (P := C a) fun n => by simp]
  simp

/-- The linear coefficient is additive. -/
theorem linearCoefficient_add (hF : IsPolynomialSequence F) (hG : IsPolynomialSequence G) :
    linearCoefficient (fun n => F n + G n) = linearCoefficient F + linearCoefficient G := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨Q, hQ⟩ := hG
  rw [linearCoefficient_eq (P := P + Q) fun n => by rw [eval_add, hP, hQ],
    linearCoefficient_eq hP, linearCoefficient_eq hQ, coeff_add]

/-- The linear coefficient is homogeneous. -/
theorem linearCoefficient_const_mul (c : T) (hF : IsPolynomialSequence F) :
    linearCoefficient (fun n => c * F n) = c * linearCoefficient F := by
  obtain ⟨P, hP⟩ := hF
  rw [linearCoefficient_eq (P := C c * P) fun n => by rw [eval_mul, eval_C, hP],
    linearCoefficient_eq hP, coeff_C_mul]

/-- The linear coefficient of a finite sum. -/
theorem linearCoefficient_sum {ι : Type v} (s : Finset ι) {F : ι → ℕ → T}
    (hF : ∀ i ∈ s, IsPolynomialSequence (F i)) :
    linearCoefficient (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, linearCoefficient (F i) := by
  choose P hP using hF
  rw [linearCoefficient_eq (P := ∑ i ∈ s.attach, P i.1 i.2) fun n => by
    rw [eval_finsetSum, ← Finset.sum_attach (f := fun i => F i n)]
    exact Finset.sum_congr rfl fun i _ => hP i.1 i.2 n]
  rw [finsetSum_coeff, ← Finset.sum_attach (f := fun i => linearCoefficient (F i))]
  exact Finset.sum_congr rfl fun i _ => (linearCoefficient_eq (hP i.1 i.2)).symm

/-- **A product of two sequences vanishing at `0` has linear coefficient zero.** -/
theorem linearCoefficient_mul_eq_zero (hF : IsPolynomialSequence F) (hG : IsPolynomialSequence G)
    (hF₀ : F 0 = 0) (hG₀ : G 0 = 0) : linearCoefficient (fun n => F n * G n) = 0 := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨Q, hQ⟩ := hG
  have hP₀ : P.coeff 0 = 0 := by
    simpa [coeff_zero_eq_eval_zero, hF₀] using hP 0
  have hQ₀ : Q.coeff 0 = 0 := by
    simpa [coeff_zero_eq_eval_zero, hG₀] using hQ 0
  rw [linearCoefficient_eq (P := P * Q) fun n => by rw [eval_mul, hP, hQ], coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, hP₀, hQ₀]

/-- The linear coefficient commutes with maps of `ℚ`-algebras. -/
theorem map_linearCoefficient {T' : Type v} [CommRing T'] [Algebra ℚ T'] (φ : T →+* T')
    (hF : IsPolynomialSequence F) :
    φ (linearCoefficient F) = linearCoefficient fun n => φ (F n) := by
  obtain ⟨P, hP⟩ := hF
  rw [linearCoefficient_eq hP, linearCoefficient_eq (P := P.map φ) fun n => by
    rw [← map_natCast φ, eval_map_apply, hP], coeff_map]

end LinearCoefficient
