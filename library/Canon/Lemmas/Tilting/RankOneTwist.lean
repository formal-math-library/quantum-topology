/-
The twist of modules of quantum `sl₂`, given by the R-matrix, is a natural automorphism.
-/
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.QuantumGroup.RestrictedRankOneRMatrix
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumGroup.RestrictedAntipode
import Canon.Lemmas.Tilting.Representation

/-!
# The twist of modules of quantum `sl₂`

For the Cartan datum of type `A₁` and a unit `s` of a field, the restricted quantum group is
taken at `q = s ^ 2`.  The twist `RestrictedUq.twist`, the action of the inverse of the ribbon
element written with the R-matrix along the one-letter word, sends a vector `v` of weight `x` of
a finite-dimensional module of type 1 to

`∑ₜ aₜ(x) F^(t) E^(t) v`,
`aₜ(x) = q ^ (t (t + 1) / 2) (1 - q⁻²) ^ t [t]! s ^ ((x + 2 t) x) q ^ (x + 2 t)`

(`QuantumGroup.RestrictedUq.twist_typeA_one_apply`).  For every unit `s`, roots of unity
included:

* `QuantumGroup.RestrictedUq.isRepHom_twist_typeA_one`: the twist is a homomorphism of modules;
* `QuantumGroup.RestrictedUq.twist_typeA_one_naturality`: it commutes with every homomorphism of
  modules;
* `QuantumGroup.RestrictedUq.twist_typeA_one_apply_of_highestWeight`: it multiplies a vector of
  weight `x` that the divided powers `E^(t)`, `t ≠ 0`, kill by `s ^ (x (x + 2))`;
* `QuantumGroup.RestrictedUq.bijective_twist_typeA_one`: it is bijective.

That the twist commutes with the divided powers `E^(n)` and `F^(n)` comes down, by the
commutation formula `RestrictedUq.E_mul_F`, to one identity between the coefficients,

`∑ⱼ a_(m + j)(x) [x + n + m + j choose j] [n + m choose m + j] = aₘ(x + 2 n) [n + m choose m]`

(`QuantumGroup.Sl2RMatrix.sum_twistCoeff_mul`), which holds in every commutative ring: it is the
`q`-binomial theorem `∑ⱼ q ^ (j (1 - n)) [n choose j] ∏_(i ≤ j) (w q ^ (2 i) - 1) = w ^ n q ^ (2 n)`
(`QuantumGroup.sum_qBinomial_mul_prod`) at `w = q ^ (2 (x + n + m))`.
-/

namespace QuantumGroup

open Finset

section Scalar

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- A `q`-binomial theorem: for every element `w` of the ring,
`∑ⱼ v ^ (j (1 - n)) [n choose j] ∏_(i < j) (w v ^ (2 (i + 1)) - 1) = w ^ n v ^ (2 n)`, the sum
over `0 ≤ j ≤ n`.  At `v = 1` this is the binomial theorem for `(1 + (w - 1)) ^ n`. -/
theorem sum_qBinomial_mul_prod (n : ℕ) (w : R) :
    ∑ j ∈ range (n + 1), ((v ^ ((j : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) * qBinomial v n j *
        ∏ i ∈ range j, (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) =
      w ^ n * ((v ^ (2 * (n : ℤ)) : Rˣ) : R) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ j : ℕ,
        ((v ^ (((j + 1 : ℕ) : ℤ) * (1 - ((n + 1 : ℕ) : ℤ))) : Rˣ) : R) *
            qBinomial v (n + 1) (j + 1) *
          ∏ i ∈ range (j + 1), (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) =
        ((v ^ (((j + 1 : ℕ) : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) * qBinomial v n (j + 1) *
            ∏ i ∈ range (j + 1), (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) +
          ((v ^ (-(2 * (n : ℤ))) : Rˣ) : R) * (w * ((v ^ (2 : ℤ) : Rˣ) : R) - 1) *
            (((v ^ ((j : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) * qBinomial v n j *
              ∏ i ∈ range j,
                (w * ((v ^ (2 : ℤ) : Rˣ) : R) * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1)) := by
      intro j
      have e1 : ((v ^ (((j + 1 : ℕ) : ℤ) * (1 - ((n + 1 : ℕ) : ℤ))) : Rˣ) : R) *
          ((v ^ ((j : ℤ) + 1) : Rˣ) : R) =
          ((v ^ (((j + 1 : ℕ) : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) :=
        val_zpow_mul_val_zpow v (by push_cast; ring)
      have e2 : ((v ^ (((j + 1 : ℕ) : ℤ) * (1 - ((n + 1 : ℕ) : ℤ))) : Rˣ) : R) *
          ((v ^ (-((n : ℤ) - (j : ℤ))) : Rˣ) : R) =
          ((v ^ (-(2 * (n : ℤ))) : Rˣ) : R) * ((v ^ ((j : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) := by
        rw [val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl]
        exact val_zpow_congr v (by push_cast; ring)
      have e3 : ∏ i ∈ range (j + 1), (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) =
          (∏ i ∈ range j,
            (w * ((v ^ (2 : ℤ) : Rˣ) : R) * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1)) *
            (w * ((v ^ (2 : ℤ) : Rˣ) : R) - 1) := by
        rw [prod_range_succ']
        congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [mul_assoc, val_zpow_mul_val_zpow v (c := 2 * (((i + 1 : ℕ) : ℤ) + 1))
          (by push_cast; ring)]
      rw [qBinomial_succ_succ', mul_add, add_mul, ← mul_assoc, e1, ← mul_assoc, e2]
      nth_rewrite 2 [e3]
      ring
    rw [sum_range_succ', sum_congr rfl fun j _ => hstep j, sum_add_distrib, ← mul_sum,
      ih (w * ((v ^ (2 : ℤ) : Rˣ) : R)), add_assoc, add_comm _ (_ * _ * _ : R), ← add_assoc]
    have h0 : ((v ^ (((0 : ℕ) : ℤ) * (1 - ((n + 1 : ℕ) : ℤ))) : Rˣ) : R) *
          qBinomial v (n + 1) 0 *
        ∏ i ∈ range 0, (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) =
        ((v ^ (((0 : ℕ) : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) * qBinomial v n 0 *
          ∏ i ∈ range 0, (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) := by
      simp
    rw [h0, ← sum_range_succ' (fun j => ((v ^ ((j : ℤ) * (1 - (n : ℤ))) : Rˣ) : R) *
      qBinomial v n j * ∏ i ∈ range j, (w * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1)),
      sum_range_succ _ (n + 1), ih w, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self n)]
    have e4 : ((v ^ (2 : ℤ) : Rˣ) : R) ^ n = ((v ^ (2 * (n : ℤ)) : Rˣ) : R) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    have e5 : ((v ^ (-(2 * (n : ℤ))) : Rˣ) : R) * ((v ^ (2 * (n : ℤ)) : Rˣ) : R) = 1 := by
      rw [mul_comm]; exact val_zpow_mul_neg v _
    have e6 : ((v ^ (2 : ℤ) : Rˣ) : R) * ((v ^ (2 * (n : ℤ)) : Rˣ) : R) =
        ((v ^ (2 * ((n + 1 : ℕ) : ℤ)) : Rˣ) : R) :=
      val_zpow_mul_val_zpow v (by push_cast; ring)
    rw [mul_pow, e4]
    linear_combination (w ^ n * (w * ((v ^ (2 : ℤ) : Rˣ) : R) - 1) *
      ((v ^ (2 * (n : ℤ)) : Rˣ) : R)) * e5 + w ^ (n + 1) * e6

/-- Absorption, second form: `[k + 1] [N + 1 choose k + 1] = [N + 1] [N choose k]`. -/
theorem qInt_mul_qBinomial_succ_succ (N k : ℕ) :
    qInt v ((k : ℤ) + 1) * qBinomial v (N + 1) (k + 1) =
      qInt v ((N : ℤ) + 1) * qBinomial v N k := by
  have h1 := qInt_mul_qBinomial_succ v N k
  have h2 := qInt_add' v ((N : ℤ) - (k : ℤ)) ((k : ℤ) + 1)
  rw [show (N : ℤ) - (k : ℤ) + ((k : ℤ) + 1) = (N : ℤ) + 1 by ring] at h2
  rw [qBinomial_succ_succ, h2]
  linear_combination ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) * h1

/-- Absorption for an integer upper argument:
`[k + 1] [M + 1 choose k + 1] = [M + 1] [M choose k]`. -/
theorem qInt_mul_qBinomialInt_succ_succ (M : ℤ) (k : ℕ) :
    qInt v ((k : ℤ) + 1) * qBinomialInt v (M + 1) (k + 1) =
      qInt v (M + 1) * qBinomialInt v M k := by
  rcases M with N | p
  · rw [Int.ofNat_eq_natCast, show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; rfl,
      qBinomialInt_natCast, qBinomialInt_natCast]
    push_cast
    exact qInt_mul_qBinomial_succ_succ v N k
  · rw [Int.negSucc_eq]
    rcases p with _ | p
    · have e0 : (-(((0 : ℕ) : ℤ) + 1) + 1) = ((0 : ℕ) : ℤ) := by norm_num
      rw [e0, qBinomialInt_natCast, qBinomial_zero_succ, Nat.cast_zero, qInt_zero, mul_zero,
        zero_mul]
    · have e0 : (-(((p + 1 : ℕ) : ℤ) + 1) + 1) = -((p : ℤ) + 1) := by push_cast; ring
      have h := qInt_mul_qBinomial_succ v (p + (k + 1)) k
      have e1 : ((p + (k + 1) : ℕ) : ℤ) - (k : ℤ) = (p : ℤ) + 1 := by push_cast; ring
      have e2 : p + 1 + k = p + (k + 1) := by omega
      rw [e1] at h
      rw [e0, qBinomialInt_neg_succ, qBinomialInt_neg_succ, qInt_neg, e2, pow_succ]
      linear_combination (-(-1 : R) ^ k) * h

/-- `[m + j]! [n + m choose m + j] = [m]! [n + m choose m] [n choose j] [j]!`. -/
theorem qFactorial_add_mul_qBinomial (n m j : ℕ) :
    qFactorial v (m + j) * qBinomial v (n + m) (m + j) =
      qFactorial v m * qBinomial v (n + m) m * (qBinomial v n j * qFactorial v j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := qInt_mul_qBinomial_succ v (n + m) (m + j)
    have h2 := qInt_mul_qBinomial_succ v n j
    have e1 : ((n + m : ℕ) : ℤ) - ((m + j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by push_cast; ring
    rw [e1] at h1
    rw [← add_assoc, qFactorial_succ, qFactorial_succ]
    push_cast at h1 ⊢
    linear_combination (qFactorial v (m + j)) * h1 + (qInt v ((n : ℤ) - (j : ℤ))) * ih -
      (qFactorial v m * qBinomial v (n + m) m * qFactorial v j) * h2

/-- `[j]! [y + j choose j] = [y + 1] [y + 2] ⋯ [y + j]` for every integer `y`. -/
theorem qFactorial_mul_qBinomialInt (y : ℤ) (j : ℕ) :
    qFactorial v j * qBinomialInt v (y + j) j = ∏ i ∈ range j, qInt v (y + 1 + i) := by
  induction j with
  | zero => simp [qBinomialInt_zero_right]
  | succ j ih =>
    have h := qInt_mul_qBinomialInt_succ_succ v (y + j) j
    rw [prod_range_succ, ← ih, qFactorial_succ]
    rw [show y + ((j + 1 : ℕ) : ℤ) = y + (j : ℤ) + 1 by push_cast; ring,
      show y + 1 + (j : ℤ) = y + (j : ℤ) + 1 by ring]
    linear_combination (qFactorial v j) * h

/-- The product `(v^(2y+2) - 1) (v^(2y+4) - 1) ⋯ (v^(2y+2j) - 1)` in terms of quantum
integers. -/
theorem prod_zpow_sub_one (y : ℤ) (j : ℕ) :
    ∏ i ∈ range j, (((v ^ (2 * y) : Rˣ) : R) * ((v ^ (2 * ((i : ℤ) + 1)) : Rˣ) : R) - 1) =
      ((v ^ ((j : ℤ) * y + ((j * (j + 1) / 2 : ℕ) : ℤ)) : Rˣ) : R) *
        ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ j * ∏ i ∈ range j, qInt v (y + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := sub_inv_mul_qInt v (y + 1 + j)
    have e1 : ((v ^ (2 * y) : Rˣ) : R) * ((v ^ (2 * ((j : ℤ) + 1)) : Rˣ) : R) =
        ((v ^ (y + 1 + (j : ℤ)) : Rˣ) : R) * ((v ^ (y + 1 + (j : ℤ)) : Rˣ) : R) := by
      rw [val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl]
      exact val_zpow_congr v (by ring)
    have e2 : ((v ^ (y + 1 + (j : ℤ)) : Rˣ) : R) * ((v ^ (-(y + 1 + (j : ℤ))) : Rˣ) : R) = 1 :=
      val_zpow_mul_neg v _
    have e3 : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
      rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
    have e4 : ((v ^ ((j : ℤ) * y + ((j * (j + 1) / 2 : ℕ) : ℤ)) : Rˣ) : R) *
        ((v ^ (y + 1 + (j : ℤ)) : Rˣ) : R) =
        ((v ^ (((j + 1 : ℕ) : ℤ) * y + (((j + 1) * (j + 1 + 1) / 2 : ℕ) : ℤ)) : Rˣ) : R) :=
      val_zpow_mul_val_zpow v (by rw [e3]; push_cast; ring)
    rw [prod_range_succ, prod_range_succ, ih, e1, ← e4, pow_succ]
    linear_combination (((v ^ ((j : ℤ) * y + ((j * (j + 1) / 2 : ℕ) : ℤ)) : Rˣ) : R) *
      ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ j * (∏ i ∈ range j, qInt v (y + 1 + i))) * e2 -
      (((v ^ ((j : ℤ) * y + ((j * (j + 1) / 2 : ℕ) : ℤ)) : Rˣ) : R) *
      ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ j * (∏ i ∈ range j, qInt v (y + 1 + i)) *
      ((v ^ (y + 1 + (j : ℤ)) : Rˣ) : R)) * h

end Scalar

namespace Sl2RMatrix

variable {B : Type*} [CommRing B] (s : Bˣ)

/-- The coefficient of `F^(t) E^(t)` in the twist of quantum `sl₂` at `q = s ^ 2` on the vectors
of weight `x`: `q ^ (t (t + 1) / 2) (1 - q⁻²) ^ t [t]! s ^ ((x + 2 t) x) q ^ (x + 2 t)`, the
coefficient of `E^(t) ⊗ F^(t)` in the R-matrix times the value `q ^ ((x + 2 t) x / 2)` of its
diagonal factor and the value `q ^ (x + 2 t)` of `K` on the weight `x + 2 t`. -/
noncomputable def twistCoeff (t : ℕ) (x : ℤ) : B :=
  ((s ^ (2 : ℤ)) ^ (t * (t + 1) / 2) : Bˣ) * (1 - ((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ)) ^ t *
    qFactorial (s ^ (2 : ℤ)) t * ((s ^ ((x + 2 * t) * x) : Bˣ) : B) *
      (((s ^ (2 : ℤ)) ^ (x + 2 * t) : Bˣ) : B)

/-- The identity between the coefficients of the twist of quantum `sl₂` that makes the twist
commute with the divided powers: for every integer `x` and all natural numbers `n`, `m`,
`∑ⱼ a_(m + j)(x) [x + n + m + j choose j] [n + m choose m + j] = aₘ(x + 2 n) [n + m choose m]`,
the sum over `0 ≤ j ≤ n`, with `aₜ(x) = twistCoeff s t x` and the Gaussian binomial coefficients
at `q = s ^ 2`. -/
theorem sum_twistCoeff_mul (x : ℤ) (n m : ℕ) :
    ∑ j ∈ range (n + 1), twistCoeff s (m + j) x *
        qBinomialInt (s ^ (2 : ℤ)) (x + n + m + j) j * qBinomial (s ^ (2 : ℤ)) (n + m) (m + j) =
      twistCoeff s m (x + 2 * n) * qBinomial (s ^ (2 : ℤ)) (n + m) m := by
  have key : ∀ j : ℕ, twistCoeff s (m + j) x *
        qBinomialInt (s ^ (2 : ℤ)) (x + n + m + j) j * qBinomial (s ^ (2 : ℤ)) (n + m) (m + j) =
      (twistCoeff s m (x + 2 * n) * qBinomial (s ^ (2 : ℤ)) (n + m) m *
          (((s ^ (2 : ℤ)) ^ (-(2 * (n : ℤ) * (x + n + m + 1))) : Bˣ) : B)) *
        ((((s ^ (2 : ℤ)) ^ ((j : ℤ) * (1 - (n : ℤ))) : Bˣ) : B) * qBinomial (s ^ (2 : ℤ)) n j *
          ∏ i ∈ range j, ((((s ^ (2 : ℤ)) ^ (2 * (x + n + m)) : Bˣ) : B) *
            (((s ^ (2 : ℤ)) ^ (2 * ((i : ℤ) + 1)) : Bˣ) : B) - 1)) := by
    intro j
    have hA := qFactorial_add_mul_qBinomial (s ^ (2 : ℤ)) n m j
    have hC := qFactorial_mul_qBinomialInt (s ^ (2 : ℤ)) (x + n + m) j
    have hD : (1 : B) - (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B) =
        (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) *
          (((s ^ (2 : ℤ) : Bˣ) : B) - (((s ^ (2 : ℤ))⁻¹ : Bˣ) : B)) := by
      have e1 : (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) * ((s ^ (2 : ℤ) : Bˣ) : B) = 1 := by
        rw [← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
      have e2 : (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) * (((s ^ (2 : ℤ))⁻¹ : Bˣ) : B) =
          (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B) := by
        rw [← Units.val_mul, zpow_neg_one, ← mul_inv, ← zpow_two, ← zpow_neg]
      linear_combination e2 - e1
    have hDj := congrArg (· ^ j) hD
    simp only [mul_pow] at hDj
    have h3 : (m + j) * (m + j + 1) / 2 = m * (m + 1) / 2 + j * (j + 1) / 2 + m * j := by
      have hm : m * (m + 1) / 2 * 2 = m * (m + 1) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have hj : j * (j + 1) / 2 * 2 = j * (j + 1) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))
      have e : (m + j) * (m + j + 1) = m * (m + 1) + j * (j + 1) + m * j * 2 := by ring
      rw [e]
      omega
    rw [prod_zpow_sub_one, twistCoeff, twistCoeff, h3]
    generalize m * (m + 1) / 2 = Tm
    generalize j * (j + 1) / 2 = Tj
    have hU : (((s ^ (2 : ℤ)) ^ (Tm + Tj + m * j) : Bˣ) : B) *
        (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) ^ j *
          ((s ^ ((x + 2 * ((m + j : ℕ) : ℤ)) * x) : Bˣ) : B) *
            (((s ^ (2 : ℤ)) ^ (x + 2 * ((m + j : ℕ) : ℤ)) : Bˣ) : B) =
        (((s ^ (2 : ℤ)) ^ Tm : Bˣ) : B) *
          ((s ^ ((x + 2 * (n : ℤ) + 2 * (m : ℤ)) * (x + 2 * (n : ℤ))) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ (x + 2 * (n : ℤ) + 2 * (m : ℤ)) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ (-(2 * (n : ℤ) * (x + n + m + 1))) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ ((j : ℤ) * (1 - (n : ℤ))) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ ((j : ℤ) * (x + n + m) + (Tj : ℤ)) : Bˣ) : B) := by
      simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
        ← zpow_add]
      congr 2
      push_cast
      ring
    rw [pow_add ((1 : B) - (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B)) m j, hDj]
    set a := (((s ^ (2 : ℤ)) ^ (Tm + Tj + m * j) : Bˣ) : B)
    set D := (1 : B) - (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B)
    set w := (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B)
    set δ := ((s ^ (2 : ℤ) : Bˣ) : B) - (((s ^ (2 : ℤ))⁻¹ : Bˣ) : B)
    set b := ((s ^ ((x + 2 * ((m + j : ℕ) : ℤ)) * x) : Bˣ) : B)
    set c := (((s ^ (2 : ℤ)) ^ (x + 2 * ((m + j : ℕ) : ℤ)) : Bˣ) : B)
    set P := ∏ i ∈ range j, qInt (s ^ (2 : ℤ)) (x + n + m + 1 + i)
    linear_combination (a * D ^ m * w ^ j * δ ^ j * b * c *
        qBinomialInt (s ^ (2 : ℤ)) (x + n + m + j) j) * hA +
      (a * D ^ m * w ^ j * δ ^ j * b * c * qFactorial (s ^ (2 : ℤ)) m *
        qBinomial (s ^ (2 : ℤ)) (n + m) m * qBinomial (s ^ (2 : ℤ)) n j) * hC +
      (D ^ m * δ ^ j * qFactorial (s ^ (2 : ℤ)) m * qBinomial (s ^ (2 : ℤ)) (n + m) m *
        qBinomial (s ^ (2 : ℤ)) n j * P) * hU
  rw [sum_congr rfl fun j _ => key j, ← mul_sum, sum_qBinomial_mul_prod, mul_assoc]
  have e : (((s ^ (2 : ℤ)) ^ (-(2 * (n : ℤ) * (x + n + m + 1))) : Bˣ) : B) *
      ((((s ^ (2 : ℤ)) ^ (2 * (x + n + m)) : Bˣ) : B) ^ n *
        (((s ^ (2 : ℤ)) ^ (2 * (n : ℤ)) : Bˣ) : B)) = 1 := by
    have hz : ∀ a : ℤ, a = 0 → ((s ^ a : Bˣ) : B) = 1 := fun a ha => by
      rw [ha, zpow_zero, Units.val_one]
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add]
    exact hz _ (by ring)
  rw [e, mul_one]

end Sl2RMatrix

section Reindex

/-- A double sum over the pairs `j ≤ min n t`, `t < M`, summed first over `j` and then over
`m = t - j`. -/
theorem sum_range_sum_range_min {V : Type*} [AddCommMonoid V] (M n : ℕ) (g : ℕ → ℕ → V) :
    ∑ t ∈ range M, ∑ j ∈ range (min n t + 1), g t j =
      ∑ j ∈ range (n + 1), ∑ m ∈ range (M - j), g (j + m) j := by
  rw [sum_comm' (t' := range (n + 1)) (s' := fun j => Ico j M)]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_Ico_eq_sum_range]
  · intro t j
    simp only [mem_range, mem_Ico]
    omega

end Reindex


namespace RestrictedUq

open TensorProduct Finset Sl2RMatrix

variable {k : Type*} [Field k] (s : kˣ)
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k W}

/-- The twist of quantum `sl₂` at `q = s ^ 2` on a vector `v` of weight `x` of a
finite-dimensional module of type 1: `∑ₜ aₜ(x) F^(t) E^(t) v`, the sum over `t < N` when the
divided powers `E^(t)`, `t ≥ N`, vanish on the module. -/
theorem twist_typeA_one_apply [Module.Finite k V] (hρ : IsTypeOne ρ) {N : ℕ}
    (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
        1).index) 0 t) = 0) {x : Fin 1 → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) :
    twist (CartanDatum.typeA 1) s ρ [0] v =
      ∑ t ∈ range N, twistCoeff s t (x 0) • ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s
          ^ (CartanDatum.typeA 1).index) 0 t) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
          (s ^ (CartanDatum.typeA 1).index) 0 t) v) := by
  have hK : ∀ t : ℕ, ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) (CartanDatum.typeA 1).twoRho) (ρ (E (RootDatum.rootLattice
          (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 t) v) =
      (((s ^ (2 : ℤ)) ^ (x 0 + 2 * (t : ℤ)) : kˣ) : k) • ρ (E (RootDatum.rootLattice
          (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 t) v := by
    intro t
    rw [CartanDatum.twoRho_typeA_one, ← parameter_typeA_one k s]
    exact (E_apply_mem_weightSpace hv t 0).1
  refine (twist_singleton_apply (CartanDatum.typeA 1) s finite_support_weightProj
    hρ.isCompl_weightSpace (CartanDatum.isLongestWord_singleton _ 0) N hN hv _ hK).trans ?_
  have hq : qRoot (CartanDatum.typeA 1) s default = s ^ (2 : ℤ) := parameter_typeA_one k s
  refine sum_congr rfl fun t _ => ?_
  rw [CartanDatum.scaledWeightForm_typeA_one, twistCoeff, hq]
  rfl

/-- The twist of quantum `sl₂` preserves the weight spaces of a finite-dimensional module of
type 1. -/
theorem twist_typeA_one_apply_mem_weightSpace [Module.Finite k V] (hρ : IsTypeOne ρ)
    {x : Fin 1 → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) :
    twist (CartanDatum.typeA 1) s ρ [0] v ∈ weightSpace ρ x := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  rw [twist_typeA_one_apply s hρ (fun t ht => (hN t ht).1) hv]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  have h : ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
      t) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
      t) v) ∈ weightSpace ρ (fun _ => x 0 + 2 * (t : ℤ) - 2 * (t : ℤ)) :=
    F_apply_mem_weightSpace (E_apply_mem_weightSpace hv t) t
  have e : (fun _ : Fin 1 => x 0 + 2 * (t : ℤ) - 2 * (t : ℤ)) = x := by
    funext i
    rw [Subsingleton.elim i 0]
    ring
  rwa [e] at h

/-- On a weight vector of a finite-dimensional module of type 1 the twist of quantum `sl₂`
commutes with the divided powers `E^(n)`. -/
theorem twist_typeA_one_E_apply
    [Module.Finite k V] (hρ : IsTypeOne ρ) (n : ℕ) {x : Fin 1 → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) :
    twist (CartanDatum.typeA 1) s ρ [0] (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 n) v) =
      ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n)
          (twist (CartanDatum.typeA 1) s ρ [0] v) := by
  obtain ⟨N, hN₀⟩ := hρ.exists_forall_E_F_eq_zero
  have hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht => (hN₀ t ht).1
  have hN' : ∀ t, N + n ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht => hN t (by omega)
  have hE : ∀ r : ℕ, ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
      1).index) 0 r) v ∈ weightSpace ρ (fun _ => x 0 + 2 * (r : ℤ)) :=
    fun r => E_apply_mem_weightSpace hv r
  rw [twist_typeA_one_apply s hρ hN' (hE n),
    twist_typeA_one_apply s hρ hN' hv, map_sum]
  have hL : ∀ m : ℕ, twistCoeff s m (x 0 + 2 * (n : ℤ)) • ρ (F (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m) (ρ (E (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m) (ρ (E (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n) v)) =
      (twistCoeff s m (x 0 + 2 * (n : ℤ)) * qBinomial (s ^ (2 : ℤ)) (n + m) m) •
        ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 m)
            (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index)
            0 (n + m)) v) := by
    intro m
    rw [← Module.End.mul_apply (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 m)), ← map_mul, E_mul_E, parameter_typeA_one, map_smul,
      LinearMap.smul_apply, map_smul, smul_smul, add_comm m n]
  have hR : ∀ t : ℕ, ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
      1).index) 0 n) (twistCoeff s t (x 0) • ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s
      ^ (CartanDatum.typeA 1).index) 0 t) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) v)) =
      ∑ j ∈ range (min n t + 1),
        (twistCoeff s t (x 0) * qBinomialInt (s ^ (2 : ℤ)) (x 0 + n + t) j *
          qBinomial (s ^ (2 : ℤ)) (n - j + t) (n - j)) •
            ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
                (t - j)) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
                (CartanDatum.typeA 1).index) 0 (n - j + t)) v) := by
    intro t
    rw [map_smul, ← Module.End.mul_apply (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 n)), ← map_mul, E_mul_F, map_sum,
      LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := by have := mem_range.1 hj; omega
    have e : x 0 + 2 * ((n - j + t : ℕ) : ℤ) + (2 * (j : ℤ) - n - t) = x 0 + n + t := by
      rw [Nat.cast_add, Nat.cast_sub hjn]
      ring
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← Module.End.mul_apply (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
          (CartanDatum.typeA 1).index) 0 (n - j))), ← map_mul, E_mul_E, parameter_typeA_one,
          map_smul ρ,
      LinearMap.smul_apply, map_smul, map_smul,
      kBinomial_apply_of_mem_weightSpace (hE (n - j + t)) 0, parameter_typeA_one, e, map_smul,
      smul_smul, smul_smul]
    congr 1
    ring
  have hS : ∀ j ∈ range (n + 1), ∑ m ∈ range (N + n - j),
      (twistCoeff s (j + m) (x 0) * qBinomialInt (s ^ (2 : ℤ)) (x 0 + n + (j + m : ℕ)) j *
        qBinomial (s ^ (2 : ℤ)) (n - j + (j + m)) (n - j)) •
          ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
              (j + m - j)) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
              (CartanDatum.typeA 1).index) 0 (n - j + (j + m))) v) =
      ∑ m ∈ range (N + n),
        (twistCoeff s (m + j) (x 0) * qBinomialInt (s ^ (2 : ℤ)) (x 0 + n + m + j) j *
          qBinomial (s ^ (2 : ℤ)) (n + m) (m + j)) • ρ (F (RootDatum.rootLattice (CartanDatum.typeA
              1)) k (s ^ (CartanDatum.typeA 1).index) 0 m) (ρ (E (RootDatum.rootLattice
              (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n + m)) v) := by
    intro j hj
    have hjn : j ≤ n := by have := mem_range.1 hj; omega
    refine (sum_congr rfl fun m _ => ?_).trans
      (sum_subset (range_subset_range.2 (Nat.sub_le (N + n) j)) fun m _ hm => ?_)
    · have e1 : j + m - j = m := by omega
      have e2 : n - j + (j + m) = n + m := by omega
      have e3 : x 0 + (n : ℤ) + ((j + m : ℕ) : ℤ) = x 0 + n + m + j := by push_cast; ring
      have e4 : n - j = n + m - (m + j) := by omega
      rw [e1, e2, e3, add_comm j m, e4, qBinomial_symm _ (by omega)]
    · rw [hN (n + m) (by have := mt mem_range.2 hm; omega), LinearMap.zero_apply, map_zero,
        smul_zero]
  rw [sum_congr rfl fun m _ => hL m, sum_congr rfl fun t _ => hR t, sum_range_sum_range_min,
    sum_congr rfl hS, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_smul, sum_twistCoeff_mul]

/-- On a weight vector of a finite-dimensional module of type 1 the twist of quantum `sl₂`
commutes with the divided powers `F^(n)`. -/
theorem twist_typeA_one_F_apply
    [Module.Finite k V] (hρ : IsTypeOne ρ) (n : ℕ) {x : Fin 1 → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) :
    twist (CartanDatum.typeA 1) s ρ [0] (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 n) v) =
      ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n)
          (twist (CartanDatum.typeA 1) s ρ [0] v) := by
  obtain ⟨N, hN₀⟩ := hρ.exists_forall_E_F_eq_zero
  have hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht => (hN₀ t ht).1
  have hN' : ∀ t, N + n ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht => hN t (by omega)
  have hE : ∀ r : ℕ, ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
      1).index) 0 r) v ∈ weightSpace ρ (fun _ => x 0 + 2 * (r : ℤ)) :=
    fun r => E_apply_mem_weightSpace hv r
  have hF : ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
      n) v ∈ weightSpace ρ (fun _ => x 0 - 2 * (n : ℤ)) :=
    F_apply_mem_weightSpace hv n
  rw [twist_typeA_one_apply s hρ hN' hF,
    twist_typeA_one_apply s hρ hN' hv, map_sum]
  have hR : ∀ m : ℕ, ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
      1).index) 0 n) (twistCoeff s m (x 0) • ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s
      ^ (CartanDatum.typeA 1).index) 0 m) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 m) v)) =
      (twistCoeff s m (x 0 - 2 * (n : ℤ) + 2 * (n : ℤ)) * qBinomial (s ^ (2 : ℤ)) (n + m) m) •
        ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n
            + m)) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
            1).index) 0 m) v) := by
    intro m
    have e := qBinomial_symm (s ^ (2 : ℤ)) (Nat.le_add_left m n)
    rw [Nat.add_sub_cancel] at e
    rw [map_smul, ← Module.End.mul_apply (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 n)), ← map_mul, F_mul_F, parameter_typeA_one,
      map_smul, LinearMap.smul_apply, smul_smul, sub_add_cancel, e]
  have hL : ∀ t : ℕ, twistCoeff s t (x 0 - 2 * (n : ℤ)) • ρ (F (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 t) (ρ (E (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 t) (ρ (F (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 n) v)) =
      ∑ j ∈ range (min n t + 1),
        (twistCoeff s t (x 0 - 2 * (n : ℤ)) * qBinomialInt (s ^ (2 : ℤ)) (x 0 + t - n) j *
          qBinomial (s ^ (2 : ℤ)) (t + (n - j)) t) •
            ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
                (t + (n - j))) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
                (CartanDatum.typeA 1).index) 0 (t - j)) v) := by
    intro t
    rw [← Module.End.mul_apply (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
        (CartanDatum.typeA 1).index) 0 t)), ← map_mul, E_mul_F, min_comm, map_sum,
      LinearMap.sum_apply, map_sum, smul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjt : j ≤ t := by have := mem_range.1 hj; omega
    have e : x 0 + 2 * ((t - j : ℕ) : ℤ) + (2 * (j : ℤ) - t - n) = x 0 + t - n := by
      rw [Nat.cast_sub hjt]
      ring
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      kBinomial_apply_of_mem_weightSpace (hE (t - j)) 0, parameter_typeA_one, e, map_smul,
      map_smul, ← Module.End.mul_apply (ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
          (CartanDatum.typeA 1).index) 0 t)), ← map_mul, F_mul_F, parameter_typeA_one,
      map_smul ρ, LinearMap.smul_apply, smul_smul, smul_smul]
  have hS : ∀ j ∈ range (n + 1), ∑ m ∈ range (N + n - j),
      (twistCoeff s (j + m) (x 0 - 2 * (n : ℤ)) *
        qBinomialInt (s ^ (2 : ℤ)) (x 0 + (j + m : ℕ) - n) j *
          qBinomial (s ^ (2 : ℤ)) (j + m + (n - j)) (j + m)) •
            ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
                (j + m + (n - j))) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
                (CartanDatum.typeA 1).index) 0 (j + m - j)) v) =
      ∑ m ∈ range (N + n),
        (twistCoeff s (m + j) (x 0 - 2 * (n : ℤ)) *
          qBinomialInt (s ^ (2 : ℤ)) (x 0 - 2 * (n : ℤ) + n + m + j) j *
            qBinomial (s ^ (2 : ℤ)) (n + m) (m + j)) • ρ (F (RootDatum.rootLattice
                (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 (n + m)) (ρ (E
                (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
                m) v) := by
    intro j hj
    have hjn : j ≤ n := by have := mem_range.1 hj; omega
    refine (sum_congr rfl fun m _ => ?_).trans
      (sum_subset (range_subset_range.2 (Nat.sub_le (N + n) j)) fun m _ hm => ?_)
    · have e1 : j + m - j = m := by omega
      have e2 : j + m + (n - j) = n + m := by omega
      have e3 : x 0 + ((j + m : ℕ) : ℤ) - (n : ℤ) = x 0 - 2 * (n : ℤ) + n + m + j := by
        push_cast; ring
      rw [e1, e2, e3, add_comm j m]
    · rw [hN m (by have := mt mem_range.2 hm; omega), LinearMap.zero_apply, map_zero, smul_zero]
  rw [sum_congr rfl fun t _ => hL t, sum_congr rfl fun m _ => hR m, sum_range_sum_range_min,
    sum_congr rfl hS, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_smul, sum_twistCoeff_mul]

/-- The twist of quantum `sl₂` at `q = s ^ 2` is a homomorphism of modules, on every
finite-dimensional module of type 1 and for every unit `s`: it commutes with the divided powers
`E^(n)` and `F^(n)` and with the elements `K_μ`. -/
theorem isRepHom_twist_typeA_one [Module.Finite k V] (hρ : IsTypeOne ρ) :
    Hopf.IsRepHom ρ ρ (twist (CartanDatum.typeA 1) s ρ [0]) := by
  refine Hopf.isRepHom_of_adjoin_eq_top
    (adjoin_generators_of_unique (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)) ?_
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · obtain rfl := Subsingleton.elim 0 i
    exact hρ.ext fun x v hv => twist_typeA_one_E_apply s hρ r hv
  · obtain rfl := Subsingleton.elim 0 i
    exact hρ.ext fun x v hv => twist_typeA_one_F_apply s hρ r hv
  · rcases h with rfl | rfl
    · refine hρ.ext fun x v hv => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, (hv default).1, map_smul,
        (twist_typeA_one_apply_mem_weightSpace s hρ hv default).1]
    · refine hρ.ext fun x v hv => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        K_neg_root_apply_of_mem_weightSpace hv default, map_smul,
        K_neg_root_apply_of_mem_weightSpace (twist_typeA_one_apply_mem_weightSpace s hρ hv)
          default]

/-- The twist of quantum `sl₂` is natural: it commutes with every homomorphism between
finite-dimensional modules of type 1. -/
theorem twist_typeA_one_naturality [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f) :
    f ∘ₗ twist (CartanDatum.typeA 1) s ρ [0] = twist (CartanDatum.typeA 1) s σ [0] ∘ₗ f := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  obtain ⟨M, hM⟩ := hσ.exists_forall_E_F_eq_zero
  refine hρ.ext fun x v hv => ?_
  have hfv : f v ∈ weightSpace σ x := map_weightSpace_le hf x ⟨v, hv, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    twist_typeA_one_apply s hρ (N := N + M) (fun t ht => (hN t (by omega)).1) hv,
    twist_typeA_one_apply s hσ (N := N + M) (fun t ht => (hM t (by omega)).1) hfv, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, hf.apply, hf.apply]

/-- The twist of quantum `sl₂` at `q = s ^ 2` multiplies a vector `v` of weight `x` that the
divided powers `E^(t)`, `t ≠ 0`, kill by `q ^ (x (x + 2) / 2) = s ^ (x (x + 2))`. -/
theorem twist_typeA_one_apply_of_highestWeight [Module.Finite k V] (hρ : IsTypeOne ρ)
    {x : Fin 1 → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (hE : ∀ t, t ≠ 0 → ρ (E
        (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 t) v =
        0) :
    twist (CartanDatum.typeA 1) s ρ [0] v = ((s ^ (x 0 * (x 0 + 2)) : kˣ) : k) • v := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  rw [twist_typeA_one_apply s hρ (N := N + 1) (fun t ht => (hN t (by omega)).1) hv,
    sum_eq_single 0]
  · rw [E_zero, F_zero, map_one, Module.End.one_apply, Module.End.one_apply, twistCoeff]
    congr 1
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, Units.val_one, qFactorial_zero, mul_one,
      one_mul, Nat.cast_zero, mul_zero, add_zero, ← Units.val_mul, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  · intro t _ ht
    rw [hE t ht, map_zero, smul_zero]
  · intro h
    exact absurd (mem_range.2 (Nat.succ_pos N)) h

/-- A weight vector of a finite-dimensional module of type 1 that the twist of quantum `sl₂`
kills is zero. -/
theorem eq_zero_of_twist_typeA_one_apply_eq_zero [Module.Finite k V] (hρ : IsTypeOne ρ)
    {x : Fin 1 → ℤ} {u : V} (hu : u ∈ weightSpace ρ x)
    (h0 : twist (CartanDatum.typeA 1) s ρ [0] u = 0) : u = 0 := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  have key : ∀ K : ℕ, (∀ t, K ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
      (CartanDatum.typeA 1).index) 0 t) u = 0) → u = 0 := by
    intro K
    induction K with
    | zero =>
      intro hE
      have h := hE 0 le_rfl
      rwa [E_zero, map_one, Module.End.one_apply] at h
    | succ K ih =>
      intro hE
      refine ih fun t ht => ?_
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · have hu' : ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA
          1).index) 0 K) u ∈ weightSpace ρ (fun _ => x 0 + 2 * (K : ℤ)) :=
          E_apply_mem_weightSpace hu K
        have hE' : ∀ t, t ≠ 0 → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^
            (CartanDatum.typeA 1).index) 0 t) (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 K) u) = 0 := by
          intro t ht0
          rw [← Module.End.mul_apply, ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply,
            hE (t + K) (by omega), smul_zero]
        have h := twist_typeA_one_apply_of_highestWeight s hρ hu' hE'
        rw [twist_typeA_one_E_apply s hρ K hu, h0, map_zero] at h
        exact (smul_eq_zero.1 h.symm).resolve_left (Units.ne_zero _)
      · exact hE t hlt
  refine key N fun t ht => ?_
  have h : ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0
      t) = 0 := (hN t ht).1
  rw [h, LinearMap.zero_apply]

/-- The twist of quantum `sl₂` at `q = s ^ 2` is bijective on every finite-dimensional module of
type 1, for every unit `s`. -/
theorem bijective_twist_typeA_one [Module.Finite k V] (hρ : IsTypeOne ρ) :
    Function.Bijective (twist (CartanDatum.typeA 1) s ρ [0]) := by
  classical
  have hinj : Function.Injective (twist (CartanDatum.typeA 1) s ρ [0]) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hmem : w ∈ ⨆ x : Fin 1 → ℤ, weightSpace ρ x := by rw [hρ]; exact Submodule.mem_top
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hmem
    have hz : ∀ y ∈ c.support, twist (CartanDatum.typeA 1) s ρ [0] (c y) = 0 := by
      refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (iSupIndep_weightSpace ρ) c.support
        (fun y => twist (CartanDatum.typeA 1) s ρ [0] (c y))
        (fun y _ => twist_typeA_one_apply_mem_weightSpace s hρ (hc y)) ?_
      rw [← map_sum]
      change twist (CartanDatum.typeA 1) s ρ [0] (c.sum fun _ xi => xi) = 0
      rw [hsum, hw]
    rw [← hsum]
    exact Finset.sum_eq_zero fun y hy =>
      eq_zero_of_twist_typeA_one_apply_eq_zero s hρ (hc y) (hz y hy)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end RestrictedUq

end QuantumGroup
