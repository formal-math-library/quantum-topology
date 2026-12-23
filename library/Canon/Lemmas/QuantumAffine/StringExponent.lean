import Canon.Lemmas.QuantumAffine.MonomialSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Strings of variables

The exponent vector of `Y (i, a) Y (i, a r²) ⋯ Y (i, a r ^ (2 (k - 1)))` and its eigenvalue series,
which telescope to the series of one variable of degree `r ^ k`.
-/

namespace QuantumAffine

variable {K I : Type*} [Field K]

/-- The exponent vector of the string of `k` variables at node `i` that starts at `a` and has the
step `r ^ 2`. -/
noncomputable def stringExponent (r : Kˣ) (i : I) (k : ℕ) (a : Kˣ) : I × Kˣ →₀ ℤ :=
  ∑ t ∈ Finset.range k, Finsupp.single (i, a * r ^ (2 * t)) 1

/-- The empty string. -/
@[simp]
theorem stringExponent_zero (r : Kˣ) (i : I) (a : Kˣ) : stringExponent r i 0 a = 0 :=
  Finset.sum_range_zero _

/-- A string extended at its right end. -/
theorem stringExponent_succ (r : Kˣ) (i : I) (k : ℕ) (a : Kˣ) :
    stringExponent r i (k + 1) a =
      stringExponent r i k a + Finsupp.single (i, a * r ^ (2 * k)) 1 :=
  Finset.sum_range_succ _ k

/-- A string extended at its left end. -/
theorem stringExponent_succ' (r : Kˣ) (i : I) (k : ℕ) (a : Kˣ) :
    stringExponent r i (k + 1) a =
      Finsupp.single (i, a) 1 + stringExponent r i k (a * r ^ 2) := by
  rw [stringExponent, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc, ← pow_add]
    ring_nf

/-- The series of a string at a node. -/
theorem monomialSeries_stringExponent [DecidableEq I] (r : I → Kˣ) (j i : I) (k : ℕ) (a : Kˣ) :
    monomialSeries r j (stringExponent (r i) i k a) = Additive.ofMul
      (if i = j then variableSeries (r i ^ k) (a * r i ^ k * (r i)⁻¹) else 1) := by
  rw [stringExponent, map_sum, Finset.sum_congr rfl fun t _ =>
    (monomialSeries_single r j (i, a * r i ^ (2 * t)) 1).trans (one_smul ℤ _), ← ofMul_prod]
  congr 1
  split_ifs with h
  · refine Eq.trans (Finset.prod_congr rfl fun t _ => ?_)
      (prod_variableSeries_string (r i) (a * r i ^ k * (r i)⁻¹) k)
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg_one, mul_assoc, mul_assoc,
      ← zpow_add, ← zpow_add]
    push_cast
    ring_nf
  · exact Finset.prod_const_one

/-- Inverting the points of a string gives the string of the inverted step. -/
theorem invertPoints_stringExponent (r : Kˣ) (i : I) (k : ℕ) (a : Kˣ) :
    invertPoints (stringExponent r i k a) = stringExponent r⁻¹ i k a⁻¹ := by
  simp only [stringExponent, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [invertPoints, inv_pow, mul_comm]

/-- The series at infinity of a string at a node. -/
theorem monomialSeriesInfty_stringExponent [DecidableEq I] (r : I → Kˣ) (j i : I) (k : ℕ)
    (a : Kˣ) :
    monomialSeriesInfty r j (stringExponent (r i) i k a) = Additive.ofMul
      (if i = j then variableSeries ((r i ^ k)⁻¹) (a * r i ^ k * (r i)⁻¹)⁻¹ else 1) := by
  rw [monomialSeriesInfty, AddMonoidHom.comp_apply, invertPoints_stringExponent,
    monomialSeries_stringExponent, inv_pow, inv_inv]
  congr 2
  simp [mul_comm]

end QuantumAffine
