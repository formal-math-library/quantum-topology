/-
The coefficients of the exponential of a power series without constant term, defined by the
recursion expressing that its logarithmic derivative is the derivative of the exponent.
-/
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The coefficients of an exponential

For a sequence `g 1, g 2, …` in a `ℚ`-algebra, `expRec g m` is the coefficient of `X ^ m`
in the exponential of the power series `∑ j ≥ 1, g j * X ^ j`, defined by the recursion
`(k + 1) * b (k + 1) = ∑ j ≤ k, (j + 1) * g (j + 1) * b (k - j)`, `b 0 = 1`, which expresses
that the logarithmic derivative of the exponential is the derivative of the exponent.
-/

namespace WKnot

open Finset

variable {A B : Type*}

/-- The coefficients of the exponential of the series with coefficients `g j`, `j ≥ 1`. -/
noncomputable def expRec [Ring A] [Algebra ℚ A] (g : ℕ → A) : ℕ → A
  | 0 => 1
  | k + 1 => ((k + 1 : ℚ)⁻¹) •
      ∑ j : Fin (k + 1), ((j : ℕ) + 1 : ℚ) • (g (j + 1) * expRec g (k - j))

section Ring

variable [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

/-- The exponential has constant coefficient `1`. -/
theorem expRec_zero (g : ℕ → A) : expRec g 0 = 1 := by
  rw [expRec]

/-- The recursion satisfied by the coefficients of the exponential. -/
theorem succ_smul_expRec_succ (g : ℕ → A) (k : ℕ) :
    ((k : ℚ) + 1) • expRec g (k + 1) =
      ∑ j ∈ range (k + 1), ((j : ℚ) + 1) • (g (j + 1) * expRec g (k - j)) := by
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [expRec, smul_smul, mul_inv_cancel₀ hk, one_smul]
  exact Fin.sum_univ_eq_sum_range
    (fun j => ((j : ℚ) + 1) • (g (j + 1) * expRec g (k - j))) (k + 1)

/-- The recursion determines the sequence. -/
theorem eq_expRec {g b : ℕ → A} (h0 : b 0 = 1)
    (h : ∀ k : ℕ, ((k : ℚ) + 1) • b (k + 1) =
      ∑ j ∈ range (k + 1), ((j : ℚ) + 1) • (g (j + 1) * b (k - j))) (m : ℕ) :
    b m = expRec g m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [h0, expRec_zero]
    | succ k =>
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      refine MulAction.injective₀ hk ?_
      simp only
      rw [h k, succ_smul_expRec_succ]
      refine sum_congr rfl fun j _ => ?_
      rw [ih (k - j) (by omega)]

/-- An algebra homomorphism sends the coefficients of the exponential of a series to those
of the exponential of the image series. -/
theorem map_expRec (φ : A →ₐ[ℚ] B) (g : ℕ → A) (m : ℕ) :
    φ (expRec g m) = expRec (fun j => φ (g j)) m := by
  refine eq_expRec (b := fun m => φ (expRec g m)) (by simp [expRec_zero]) (fun k => ?_) m
  rw [← map_smul, succ_smul_expRec_succ, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_mul]

/-- The coefficient of `X ^ m` in the exponential depends only on the coefficients of the
exponent up to degree `m`. -/
theorem expRec_congr {g g' : ℕ → A} {m : ℕ} (h : ∀ j, 1 ≤ j → j ≤ m → g j = g' j) :
    expRec g m = expRec g' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [expRec_zero, expRec_zero]
    | succ k =>
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      refine MulAction.injective₀ hk ?_
      simp only
      rw [succ_smul_expRec_succ, succ_smul_expRec_succ]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [h (j + 1) (by omega) (by omega),
        ih (k - j) (by omega) fun i hi1 hi2 => h i hi1 (by omega)]

/-- The exponent is determined by the exponential. -/
theorem eq_of_expRec_eq {g g' : ℕ → A} (h : ∀ m, expRec g m = expRec g' m) {j : ℕ}
    (hj : 1 ≤ j) : g j = g' j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h1 := succ_smul_expRec_succ g k
    have h2 := succ_smul_expRec_succ g' k
    rw [sum_range_succ, Nat.sub_self, expRec_zero, mul_one] at h1 h2
    rw [h (k + 1), h2] at h1
    have hsum : ∑ x ∈ range k, ((x : ℚ) + 1) • (g (x + 1) * expRec g (k - x)) =
        ∑ x ∈ range k, ((x : ℚ) + 1) • (g' (x + 1) * expRec g' (k - x)) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.1 hx
      rw [ih (x + 1) (by omega) (by omega), h]
    rw [hsum] at h1
    exact MulAction.injective₀ hk (add_left_cancel h1).symm

/-- The exponential of the zero series is `1`. -/
theorem expRec_zero_fun (m : ℕ) : expRec (0 : ℕ → A) m = if m = 0 then 1 else 0 :=
  (eq_expRec (g := (0 : ℕ → A)) (b := fun m => if m = 0 then 1 else 0) (by simp)
    (fun k => by simp) m).symm

end Ring

section CommRing

variable [CommRing A] [Algebra ℚ A]

/-- The recursion defining `expRec`, read on generating series: a sequence `b` satisfies the
recursion with exponent `g` exactly when the derivative of its generating series is that
series times the derivative of the generating series of `g`. -/
theorem expRec_recursion_iff_derivative (g b : ℕ → A) :
    (∀ k : ℕ, ((k : ℚ) + 1) • b (k + 1) =
      ∑ j ∈ range (k + 1), ((j : ℚ) + 1) • (g (j + 1) * b (k - j))) ↔
    PowerSeries.derivative A (PowerSeries.mk b) =
      PowerSeries.derivative A (PowerSeries.mk g) * PowerSeries.mk b := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun k => ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  have e1 : ((k : ℚ) + 1) • b (k + 1) = b (k + 1) * ((k : A) + 1) := by
    rw [Algebra.smul_def, mul_comm]
    simp
  have e2 : ∀ j : ℕ, ((j : ℚ) + 1) • (g (j + 1) * b (k - j)) =
      g (j + 1) * ((j : A) + 1) * b (k - j) := by
    intro j
    rw [Algebra.smul_def, map_add, map_natCast, map_one]
    ring
  rw [e1]
  simp only [e2]

/-- The exponential of a sum is the product of the exponentials. -/
theorem expRec_add (g g' : ℕ → A) (m : ℕ) :
    expRec (g + g') m = ∑ p ∈ antidiagonal m, expRec g p.1 * expRec g' p.2 := by
  have hE := (expRec_recursion_iff_derivative g (expRec g)).1 (succ_smul_expRec_succ g)
  have hE' := (expRec_recursion_iff_derivative g' (expRec g')).1 (succ_smul_expRec_succ g')
  set E := PowerSeries.mk (expRec g) with hEdef
  set E' := PowerSeries.mk (expRec g') with hE'def
  have hmk : PowerSeries.mk (fun m => PowerSeries.coeff m (E * E')) = E * E' :=
    PowerSeries.ext fun n => PowerSeries.coeff_mk n _
  have hadd : PowerSeries.mk (g + g') = PowerSeries.mk g + PowerSeries.mk g' :=
    PowerSeries.ext fun n => by simp
  have key := eq_expRec (g := g + g') (b := fun m => PowerSeries.coeff m (E * E'))
    (by simp [hEdef, hE'def, PowerSeries.coeff_mul, expRec_zero])
    ((expRec_recursion_iff_derivative (g + g') _).2 (by
      rw [hmk, hadd, map_add, Derivation.leibniz, hE, hE', smul_eq_mul, smul_eq_mul]
      ring)) m
  rw [← key, PowerSeries.coeff_mul]
  simp only [hEdef, hE'def, PowerSeries.coeff_mk]

/-- A power series with constant term `1` is the exponential of its logarithm: if
`f * ℓ' = f'`, the coefficients of `f` are those of the exponential of `ℓ`. -/
theorem coeff_eq_expRec {f ℓ : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1)
    (hℓ : f * PowerSeries.derivative A ℓ = PowerSeries.derivative A f) (m : ℕ) :
    PowerSeries.coeff m f = expRec (fun j => PowerSeries.coeff j ℓ) m := by
  have hf' : PowerSeries.mk (fun m => PowerSeries.coeff m f) = f :=
    PowerSeries.ext fun n => PowerSeries.coeff_mk n _
  have hℓ' : PowerSeries.mk (fun m => PowerSeries.coeff m ℓ) = ℓ :=
    PowerSeries.ext fun n => PowerSeries.coeff_mk n _
  refine eq_expRec (b := fun m => PowerSeries.coeff m f) (by simpa using hf)
    ((expRec_recursion_iff_derivative (fun j => PowerSeries.coeff j ℓ)
      (fun m => PowerSeries.coeff m f)).2 ?_) m
  rw [hf', hℓ', ← hℓ, mul_comm]

/-- The exponential of minus the logarithm of a power series is its inverse. -/
theorem mk_expRec_neg_mul {f ℓ : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1)
    (hℓ : f * PowerSeries.derivative A ℓ = PowerSeries.derivative A f) :
    PowerSeries.mk (expRec fun j => -PowerSeries.coeff j ℓ) * f = 1 := by
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ← expRec_zero_fun (A := A) m]
  have h0 : (0 : ℕ → A) = (fun j => -PowerSeries.coeff j ℓ) + fun j => PowerSeries.coeff j ℓ := by
    funext j
    simp
  rw [h0, expRec_add]
  refine sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mk, coeff_eq_expRec hf hℓ]

/-- Two power series with constant term `1` and the same logarithmic derivative are
equal. -/
theorem eq_of_mul_derivative_eq {f f' ℓ : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1)
    (hf' : PowerSeries.constantCoeff f' = 1)
    (hℓ : f * PowerSeries.derivative A ℓ = PowerSeries.derivative A f)
    (hℓ' : f' * PowerSeries.derivative A ℓ = PowerSeries.derivative A f') : f = f' := by
  ext m
  rw [coeff_eq_expRec hf hℓ, coeff_eq_expRec hf' hℓ']

end CommRing

end WKnot
