/-
The free lowering module of the Yangian in its current realisation.
-/
import Canon.Lemmas.YangianWord.Residue
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The free module on lowering words

Fix a colour set `ι`, a matrix `B` and series `δ i = 1 + ∑ δ i r * t ^ (r + 1)`.  On the free
module on words in the letters `(j, s)` the lowering operators prepend a letter, the Cartan series
of colour `i` pass a letter by the transfer factor and act on the empty word by `δ i`, and the
raising operators are fixed by their commutators with the lowering ones.  All relations of the
Yangian among two operators other than two raising or two lowering ones hold on this module.

## Main declarations

* `YangianWord.cartanTerm h i n`: the coefficients of `1 + ∑ h i r t ^ (r + 1)`.
* `YangianWord.IsTriangular B e f h`: the relations between `e`, `f` and `h` except `ee` and `ff`.
* `YangianWord.lower`, `YangianWord.cartan`, `YangianWord.raise`: the operators on words.
* `YangianWord.cartan_lower_shift`, `YangianWord.cartan_raise_shift`, `YangianWord.raise_lower`:
  they satisfy these relations.
-/

noncomputable section

open PowerSeries (coeff)
open Finset (antidiagonal)

namespace YangianWord

variable {K : Type*} [CommRing K] {ι : Type*}

section Relations

variable {A : Type*} [Ring A] [Algebra K A]

/-- The coefficient of `t ^ n` of the Cartan series `1 + ∑ h i r t ^ (r + 1)`. -/
def cartanTerm (h : ι → ℕ → A) (i : ι) : ℕ → A
  | 0 => 1
  | n + 1 => h i n

@[simp] theorem cartanTerm_zero (h : ι → ℕ → A) (i : ι) : cartanTerm h i 0 = 1 := rfl

@[simp] theorem cartanTerm_succ (h : ι → ℕ → A) (i : ι) (n : ℕ) :
    cartanTerm h i (n + 1) = h i n := rfl

/-- The relations of the Yangian between raising operators `e`, lowering operators `f` and Cartan
operators `h`, apart from those between two `e` or two `f`; the case `n = 0` of the shift
relations gives the commutators with `h i 0`. -/
structure IsTriangular [DecidableEq ι] (B : ι → ι → K) (e f h : ι → ℕ → A) : Prop where
  /-- The Cartan operators commute. -/
  cartan_comm : ∀ i r j s, Commute (h i r) (h j s)
  /-- The shift relation between Cartan and raising operators. -/
  raise_shift : ∀ i j n s,
    cartanTerm h i (n + 1) * e j s - cartanTerm h i n * e j (s + 1)
        - B i j • (cartanTerm h i n * e j s)
      = e j s * cartanTerm h i (n + 1) - e j (s + 1) * cartanTerm h i n
        + B i j • (e j s * cartanTerm h i n)
  /-- The shift relation between Cartan and lowering operators. -/
  lower_shift : ∀ i j n s,
    cartanTerm h i (n + 1) * f j s - cartanTerm h i n * f j (s + 1)
        + B i j • (cartanTerm h i n * f j s)
      = f j s * cartanTerm h i (n + 1) - f j (s + 1) * cartanTerm h i n
        - B i j • (f j s * cartanTerm h i n)
  /-- The commutator of a raising and a lowering operator. -/
  raise_lower : ∀ i j r s, e i r * f j s = f j s * e i r + if i = j then h i (r + s) else 0

end Relations

variable (B : ι → ι → K) (δ : ι → ℕ → K)

variable (K ι) in
/-- The free module on words in the lowering letters. -/
abbrev Word : Type _ := List (ι × ℕ) →₀ K

/-- The series `1 + ∑ δ i r t ^ (r + 1)` of a highest weight. -/
def series (i : ι) : PowerSeries K :=
  PowerSeries.mk fun n => Nat.casesOn n 1 (δ i)

@[simp] theorem coeff_zero_series (i : ι) : coeff 0 (series δ i) = 1 := by simp [series]

@[simp] theorem coeff_succ_series (i : ι) (r : ℕ) : coeff (r + 1) (series δ i) = δ i r := by
  simp [series]

/-- A lowering operator: it prepends a letter. -/
def lower (a : ι × ℕ) : Module.End K (Word K ι) :=
  Finsupp.lmapDomain K K (List.cons a)

@[simp] theorem lower_single (a : ι × ℕ) (w : List (ι × ℕ)) (c : K) :
    lower a (Finsupp.single w c) = Finsupp.single (a :: w) c := by
  simp [lower]

/-- The lowering operator of a colour whose mode is a polynomial in the spectral variable. -/
def lowerPoly (j : ι) : Polynomial K →ₗ[K] Module.End K (Word K ι) :=
  (Polynomial.basisMonomials K).constr K fun a => lower (j, a)

/-- A power of the variable gives a lowering operator. -/
@[simp] theorem lowerPoly_X_pow (j : ι) (a : ℕ) :
    lowerPoly (K := K) j (Polynomial.X ^ a) = lower (j, a) := by
  have := (Polynomial.basisMonomials K).constr_basis K (fun a => lower (K := K) (j, a)) a
  simp only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow] at this
  exact this

/-- A monomial gives a multiple of a lowering operator. -/
theorem lowerPoly_monomial (j : ι) (a : ℕ) (c : K) :
    lowerPoly (K := K) j (Polynomial.monomial a c) = c • lower (j, a) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, lowerPoly_X_pow]

/-- The factor by which the Cartan series of colour `i` passes a letter of colour `j`, as a series
over polynomials in the spectral variable of the letter. -/
def passFactor (i j : ι) : PowerSeries (Polynomial K) :=
  transfer (Polynomial.C (B i j)) Polynomial.X

/-- A Cartan coefficient on a basis word. -/
def cartanWord (i : ι) : List (ι × ℕ) → ℕ → Word K ι
  | [], n => Finsupp.single [] (coeff n (series δ i))
  | (j, s) :: w, n =>
    ∑ p ∈ antidiagonal n,
      lowerPoly j (Polynomial.X ^ s * coeff p.1 (passFactor B i j)) (cartanWord i w p.2)

/-- The coefficient of `t ^ n` of the Cartan series of colour `i`. -/
def cartan (i : ι) (n : ℕ) : Module.End K (Word K ι) :=
  Finsupp.linearCombination K fun w => cartanWord B δ i w n

/-- A Cartan coefficient on a basis vector. -/
@[simp] theorem cartan_single (i : ι) (n : ℕ) (w : List (ι × ℕ)) :
    cartan B δ i n (Finsupp.single w 1) = cartanWord B δ i w n := by
  simp [cartan]

/-- The Cartan series passes a lowering operator by the transfer factor. -/
theorem cartan_lower (i j : ι) (n s : ℕ) (y : Word K ι) :
    cartan B δ i n (lower (j, s) y)
      = ∑ p ∈ antidiagonal n,
          lowerPoly j (Polynomial.X ^ s * coeff p.1 (passFactor B i j)) (cartan B δ i p.2 y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
  | single w c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, lower_single, cartan_single, cartanWord,
      Finset.smul_sum]
    simp only [map_smul, cartan_single]

/-- The Cartan series passes a polynomial lowering operator by the transfer factor. -/
theorem cartan_lowerPoly (i j : ι) (n : ℕ) (q : Polynomial K) (y : Word K ι) :
    cartan B δ i n (lowerPoly j q y)
      = ∑ p ∈ antidiagonal n,
          lowerPoly j (q * coeff p.1 (passFactor B i j)) (cartan B δ i p.2 y) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, add_mul, hp, hq, Finset.sum_add_distrib]
  | monomial a c =>
    rw [lowerPoly_monomial, LinearMap.smul_apply, map_smul, cartan_lower, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, smul_mul_assoc, map_smul, LinearMap.smul_apply]

/-- The constant coefficient of a Cartan series is the identity. -/
@[simp] theorem cartan_zero (i : ι) : cartan B δ i 0 = 1 := by
  have h : ∀ w, cartanWord B δ i w 0 = Finsupp.single w (1 : K) := by
    intro w
    induction w with
    | nil => simp [cartanWord]
    | cons a w ih => simp [cartanWord, ih, passFactor]
  ext w
  simp [h]

/-- The Cartan operators commute. -/
theorem cartan_commute (i j : ι) (m n : ℕ) : Commute (cartan B δ i m) (cartan B δ j n) := by
  have h : ∀ w m n, cartan B δ i m (cartan B δ j n (Finsupp.single w 1))
      = cartan B δ j n (cartan B δ i m (Finsupp.single w 1)) := by
    intro w
    induction w with
    | nil =>
      intro m n
      have hnil : ∀ k l (c : K), cartan B δ k l (Finsupp.single [] c)
          = Finsupp.single [] (c * coeff l (series δ k)) := by
        intro k l c
        rw [← Finsupp.smul_single_one [] c, map_smul, cartan_single, cartanWord,
          Finsupp.smul_single, smul_eq_mul]
      rw [hnil, hnil, hnil, hnil, one_mul, one_mul, mul_comm]
    | cons a w ih =>
      obtain ⟨l, s⟩ := a
      intro m n
      rw [← lower_single, cartan_lower, cartan_lower]
      simp only [map_sum, cartan_lowerPoly]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [ih, mul_right_comm]
  refine Finsupp.lhom_ext fun w c => ?_
  simp only [Module.End.mul_apply, ← Finsupp.smul_single_one w c, map_smul, h]

/-- The Cartan coefficient by which raising passes a polynomial lowering operator. -/
def cartanPoly (i : ι) (r : ℕ) : Polynomial K →ₗ[K] Module.End K (Word K ι) :=
  (Polynomial.basisMonomials K).constr K fun a => cartan B δ i (r + a + 1)

/-- The commutation coefficient of a monomial mode. -/
theorem cartanPoly_monomial (i : ι) (r a : ℕ) (c : K) :
    cartanPoly B δ i r (Polynomial.monomial a c) = c • cartan B δ i (r + a + 1) := by
  have := (Polynomial.basisMonomials K).constr_basis K
    (fun a => cartan B δ i (r + a + 1)) a
  simp only [Polynomial.coe_basisMonomials] at this
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, ← Polynomial.monomial_one_right_eq_X_pow]
  exact congrArg (c • ·) this

/-- Shifting the raising mode multiplies the polynomial mode by the variable. -/
theorem cartanPoly_succ (i : ι) (r : ℕ) (q : Polynomial K) :
    cartanPoly B δ i (r + 1) q = cartanPoly B δ i r (q * Polynomial.X) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq]
  | monomial a c =>
    rw [Polynomial.monomial_mul_X, cartanPoly_monomial, cartanPoly_monomial]
    congr 2; omega

/-- Multiplying the mode by `X ^ s` times a factor of the pass series, summed against operators,
telescopes by the recursion of the pass series. -/
theorem passFactor_telescope {M : Type*} [AddCommGroup M] [Module K M] (i j : ι) (n : ℕ)
    (q : Polynomial K) (Φ : Polynomial K →ₗ[K] M →ₗ[K] M) (x : ℕ → M) :
    ∑ p ∈ antidiagonal (n + 1), Φ (q * coeff p.1 (passFactor B i j)) (x p.2)
        - ∑ p ∈ antidiagonal n,
            Φ (q * (Polynomial.X - Polynomial.C (B i j)) * coeff p.1 (passFactor B i j)) (x p.2)
      = Φ q (x (n + 1)) + Φ (q * (-(Polynomial.X + Polynomial.C (B i j)))) (x n) := by
  rw [Finset.Nat.sum_antidiagonal_succ, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [passFactor, coeff_zero_transfer, mul_one]
  congr 1
  cases n with
  | zero =>
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [← LinearMap.sub_apply, ← map_sub, mul_assoc, ← mul_sub, coeff_succ_transfer]
    simp
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    rw [Finset.sum_eq_zero]
    · rw [add_zero, ← LinearMap.sub_apply, ← map_sub, mul_assoc, ← mul_sub, coeff_succ_transfer]
      simp
    · intro p _
      rw [← LinearMap.sub_apply, ← map_sub, mul_assoc, ← mul_sub, coeff_succ_transfer]
      simp

/-- The shift relation between Cartan and lowering operators on words. -/
theorem cartan_lower_shift (i j : ι) (n s : ℕ) (y : Word K ι) :
    cartan B δ i (n + 1) (lower (j, s) y) - cartan B δ i n (lower (j, s + 1) y)
        + B i j • cartan B δ i n (lower (j, s) y)
      = lower (j, s) (cartan B δ i (n + 1) y) - lower (j, s + 1) (cartan B δ i n y)
        - B i j • lower (j, s) (cartan B δ i n y) := by
  have h := passFactor_telescope B i j n (Polynomial.X ^ s) (lowerPoly j)
    (fun m => cartan B δ i m y)
  simp only [mul_sub, sub_mul, mul_neg, mul_add, ← pow_succ, map_sub, map_neg, map_add,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply, Finset.sum_sub_distrib,
    lowerPoly_X_pow, mul_comm _ (Polynomial.C (B i j)), ← Polynomial.smul_eq_C_mul, smul_mul_assoc,
    map_smul, LinearMap.smul_apply, ← Finset.smul_sum, ← cartan_lower] at h
  linear_combination (norm := module) h

section Raise

variable [DecidableEq ι]

/-- A raising operator on a basis word. -/
def raiseWord (i : ι) (r : ℕ) : List (ι × ℕ) → Word K ι
  | [] => 0
  | (j, s) :: w =>
    lower (j, s) (raiseWord i r w) + if i = j then cartanWord B δ i w (r + s + 1) else 0

/-- The raising operator of colour `i` and mode `r`. -/
def raise (i : ι) (r : ℕ) : Module.End K (Word K ι) :=
  Finsupp.linearCombination K (raiseWord B δ i r)

@[simp] theorem raise_single_nil (i : ι) (r : ℕ) (c : K) :
    raise B δ i r (Finsupp.single [] c) = 0 := by
  simp [raise, raiseWord]

/-- The commutator of a raising and a lowering operator. -/
theorem raise_lower (i j : ι) (r s : ℕ) (y : Word K ι) :
    raise B δ i r (lower (j, s) y)
      = lower (j, s) (raise B δ i r y) + if i = j then cartan B δ i (r + s + 1) y else 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> abel
  | single w c =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, lower_single]
    split_ifs with h <;> simp [raise, raiseWord, h]

/-- The commutator of a raising and a polynomial lowering operator. -/
theorem raise_lowerPoly (i j : ι) (r : ℕ) (q : Polynomial K) (y : Word K ι) :
    raise B δ i r (lowerPoly j q y)
      = lowerPoly j q (raise B δ i r y) + if i = j then cartanPoly B δ i r q y else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]; split_ifs <;> abel
  | monomial a c =>
    simp only [lowerPoly_monomial, LinearMap.smul_apply, map_smul, raise_lower, smul_add]
    split_ifs <;> simp [cartanPoly_monomial]

/-- The shift relation between Cartan and raising operators on words. -/
theorem cartan_raise_shift (i j : ι) (n s : ℕ) (y : Word K ι) :
    cartan B δ i (n + 1) (raise B δ j s y) - cartan B δ i n (raise B δ j (s + 1) y)
        - B i j • cartan B δ i n (raise B δ j s y)
      = raise B δ j s (cartan B δ i (n + 1) y) - raise B δ j (s + 1) (cartan B δ i n y)
        + B i j • raise B δ j s (cartan B δ i n y) := by
  rw [← sub_eq_zero]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have := congrArg₂ (· + ·) hx hy
    simp only [map_add, smul_add, add_zero] at this ⊢
    linear_combination (norm := module) this
  | single w c =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, smul_comm (B i j) c, ← smul_sub, ← smul_add]
    convert smul_zero c
    induction w generalizing n s with
    | nil =>
      have hnil : ∀ l t, raise B δ j t (cartanWord B δ i [] l) = 0 := fun l t => by
        simp [cartanWord]
      simp [hnil]
    | cons a w ih =>
      obtain ⟨k, β⟩ := a
      rw [← lower_single]
      set z : Word K ι := Finsupp.single w 1
      -- the difference of the two sides at mode `l`, applied to the tail
      let D : ℕ → Word K ι := fun l =>
        cartan B δ i (l + 1) (raise B δ j s z) - cartan B δ i l (raise B δ j (s + 1) z)
          - B i j • cartan B δ i l (raise B δ j s z)
          - (raise B δ j s (cartan B δ i (l + 1) z) - raise B δ j (s + 1) (cartan B δ i l z)
              + B i j • raise B δ j s (cartan B δ i l z))
      have hD : ∀ l, D l = 0 := fun l => ih l s
      have hsum : ∑ p ∈ antidiagonal n,
          lowerPoly k (Polynomial.X ^ β * coeff p.1 (passFactor B i k)) (D p.2) = 0 := by
        simp [hD]
      simp only [D, map_sub, map_add, map_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum] at hsum
      simp only [raise_lower, map_add, cartan_lower, map_sum, raise_lowerPoly,
        Finset.sum_add_distrib]
      rw [Finset.Nat.sum_antidiagonal_succ' (f := fun p => lowerPoly k
          (Polynomial.X ^ β * coeff p.1 (passFactor B i k)) (cartan B δ i p.2 (raise B δ j s z))),
        Finset.Nat.sum_antidiagonal_succ' (f := fun p => lowerPoly k
          (Polynomial.X ^ β * coeff p.1 (passFactor B i k)) (raise B δ j s (cartan B δ i p.2 z)))]
      simp only [cartan_zero, Module.End.one_apply]
      by_cases hk : j = k
      · subst hk
        simp only [↓reduceIte]
        have h := passFactor_telescope B i j n (Polynomial.X ^ β) (cartanPoly B δ j s)
          (fun m => cartan B δ i m z)
        simp only [mul_sub, sub_mul, mul_neg, mul_add, map_sub, map_neg, map_add,
          LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply, Finset.sum_sub_distrib,
          mul_comm _ (Polynomial.C (B i j)), ← Polynomial.smul_eq_C_mul, smul_mul_assoc,
          map_smul, LinearMap.smul_apply, ← Finset.smul_sum] at h
        have hs : ∀ q (y : Word K ι), cartanPoly B δ j (s + 1) q y
            = cartanPoly B δ j s (Polynomial.X * q) y := fun q y => by
          rw [cartanPoly_succ, mul_comm]
        have hβ : ∀ a, cartanPoly B δ j s (Polynomial.X ^ a) = cartan B δ j (s + a + 1) := by
          intro a
          rw [← Polynomial.monomial_one_right_eq_X_pow, cartanPoly_monomial, one_smul]
        have hc : ∀ l m, cartan B δ i l (cartan B δ j m z) = cartan B δ j m (cartan B δ i l z) :=
          fun l m => LinearMap.congr_fun (cartan_commute B δ i j l m).eq z
        simp only [hs, ← mul_assoc, ← pow_succ', ← pow_succ, hβ] at h ⊢
        simp only [hc, show s + 1 + β + 1 = s + (β + 1) + 1 by omega]
        linear_combination (norm := module) hsum - h
      · simp only [hk, ↓reduceIte, map_zero, add_zero, Finset.sum_const_zero]
        linear_combination (norm := module) hsum

end Raise

end YangianWord
