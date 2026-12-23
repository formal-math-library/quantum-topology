/-
Existence and properties of the inverse of the T-Cartan matrix.
-/
import Canon.Lemmas.QuantumGroup.TCartanInverse.Orbit
import Canon.QuantumGroup.TCartanInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inverse of the `T`-Cartan matrix: existence and properties

In finite type the recursion of the `T`-Cartan matrix has solutions with one unit source that are
periodic (`QuantumGroup.CartanDatum.IsFiniteType.exists_periodic_solution`).  One common period
of such a solution is a column of the inverse.

The matrix `c` of a `T`-Cartan inverse is determined by `l`: the `T`-Cartan matrix times
`T - T⁻¹` has a nonzero determinant over the domain of Laurent polynomials.  So `c` is symmetric
and is not changed by `T ↦ T⁻¹`.  Applying an additive map to the defining identity gives the
identity for functions on `ℤ` in which the exponents become shifts.

## Main results

* `QuantumGroup.CartanDatum.exists_isTCartanInverse`: the inverse exists in finite type.
* `QuantumGroup.CartanDatum.IsTCartanInverse.symm`,
  `QuantumGroup.CartanDatum.IsTCartanInverse.coeff_neg`
* `QuantumGroup.CartanDatum.IsTCartanInverse.sum_sub`
-/

noncomputable section

open LaurentPolynomial Matrix

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The matrix `T ^ b - T ^ (-b)` of the pairings `b`. -/
def tDifference : Matrix I I (LaurentPolynomial ℤ) :=
  Matrix.of fun j k => T (C.pairing j k) - T (-C.pairing j k)

variable {C}

omit [Fintype I] [DecidableEq I] in
theorem tDifference_transpose : C.tDifferenceᵀ = C.tDifference := by
  ext j k
  simp [tDifference, pairing, C.symm j k]

theorem T_sub_T_ne_zero {n : ℤ} (hn : n ≠ 0) : (T n - T (-n) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff n) h
  simp [show -n ≠ n by omega] at this

variable {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

theorem IsTCartanInverse.mul_eq (h : C.IsTCartanInverse l c) :
    Matrix.of c * C.tDifference =
      (T (l : ℤ) - T (-(l : ℤ)) : LaurentPolynomial ℤ) • (1 : Matrix I I (LaurentPolynomial ℤ)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, tDifference, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact h.2 i k

theorem IsTCartanInverse.det_ne_zero (h : C.IsTCartanInverse l c) : C.tDifference.det ≠ 0 := by
  intro h0
  have e := congrArg Matrix.det h.mul_eq
  rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at e
  exact pow_ne_zero _ (T_sub_T_ne_zero (by exact_mod_cast h.1.ne')) e.symm

/-- The matrix is determined by `l`. -/
theorem IsTCartanInverse.eq_of_mul_eq (h : C.IsTCartanInverse l c)
    {c' : Matrix I I (LaurentPolynomial ℤ)}
    (h' : c' * C.tDifference =
      (T (l : ℤ) - T (-(l : ℤ)) : LaurentPolynomial ℤ) • (1 : Matrix I I (LaurentPolynomial ℤ))) :
    c' = Matrix.of c := by
  have e := congrArg (· * C.tDifference.adjugate) (h'.trans h.mul_eq.symm)
  simp only [mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one] at e
  exact smul_right_injective (Matrix I I (LaurentPolynomial ℤ)) h.det_ne_zero e

/-- The inverse of the `T`-Cartan matrix is symmetric. -/
theorem IsTCartanInverse.symm (h : C.IsTCartanInverse l c) (i j : I) : c i j = c j i := by
  set N := C.tDifference
  set f : LaurentPolynomial ℤ := T (l : ℤ) - T (-(l : ℤ))
  have hright : N * Matrix.of c = f • 1 := by
    refine smul_right_injective (Matrix I I (LaurentPolynomial ℤ)) h.det_ne_zero ?_
    have e : N * Matrix.of c * (N * N.adjugate) = f • (N * N.adjugate) := by
      rw [← mul_assoc, mul_assoc N, h.mul_eq, Matrix.mul_smul, mul_one, Matrix.smul_mul]
    simpa [Matrix.mul_adjugate, smul_comm f] using e
  have ht : (Matrix.of c)ᵀ * N = f • 1 := by
    rw [show N = Nᵀ from tDifference_transpose.symm, ← transpose_mul, hright, transpose_smul,
      transpose_one]
  exact (congrFun₂ (h.eq_of_mul_eq ht) i j).symm

/-- The inverse of the `T`-Cartan matrix does not change under `T ↦ T⁻¹`. -/
theorem IsTCartanInverse.coeff_neg (h : C.IsTCartanInverse l c) (i j : I) (r : ℤ) :
    (c i j).coeff (-r) = (c i j).coeff r := by
  have ht : (Matrix.of fun a b => LaurentPolynomial.invert (c a b)) * C.tDifference =
      (T (l : ℤ) - T (-(l : ℤ)) : LaurentPolynomial ℤ) • (1 : Matrix I I (LaurentPolynomial ℤ)) := by
    refine Matrix.ext fun a k => ?_
    have e := congrArg (fun p : LaurentPolynomial ℤ => -LaurentPolynomial.invert p) (h.2 a k)
    simp only [map_sum, map_mul, map_sub, invert_T, neg_neg] at e
    simp only [Matrix.mul_apply, tDifference, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine Eq.trans ?_ (e.trans ?_)
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [← mul_neg, neg_sub]
    · split_ifs <;> simp [invert_T]
  have e := congrArg (fun p : LaurentPolynomial ℤ => p.coeff r)
    (congrFun₂ (h.eq_of_mul_eq ht) i j)
  simpa [invert_apply] using e

/-- The defining identity, applied to a function on the exponents. -/
theorem IsTCartanInverse.sum_sub (h : C.IsTCartanInverse l c) {M : Type*} [AddCommGroup M]
    (F : ℤ → M) (i k : I) :
    ∑ j, ∑ r ∈ (c i j).coeff.support,
      (c i j).coeff r • (F (r + C.pairing j k) - F (r - C.pairing j k)) =
        if i = k then F l - F (-(l : ℤ)) else 0 := by
  let Φ : LaurentPolynomial ℤ →+ M :=
    (Finsupp.liftAddHom fun n : ℤ => zmultiplesHom M (F n)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hΦ : ∀ p : LaurentPolynomial ℤ, Φ p = ∑ r ∈ p.coeff.support, p.coeff r • F r := fun p => by
    simp [Φ, Finsupp.sum]
  have hT : ∀ n : ℤ, Φ (T n) = F n := fun n => by
    rw [show (T n : LaurentPolynomial ℤ) = AddMonoidAlgebra.single n 1 from rfl]
    simp [Φ, AddMonoidAlgebra.coeff_single, -single_eq_C_mul_T]
  have hmul : ∀ (p : LaurentPolynomial ℤ) (m : ℤ),
      Φ (p * T m) = ∑ r ∈ p.coeff.support, p.coeff r • F (r + m) := fun p m => by
    have hp : p = ∑ r ∈ p.coeff.support, p.coeff r • T r := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (T r : LaurentPolynomial ℤ) = AddMonoidAlgebra.single r 1 from rfl,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hp, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc, ← T_add, map_zsmul, hT]
  have e := congrArg Φ (h.2 i k)
  simp only [map_sum, mul_sub, map_sub, hmul, apply_ite Φ, map_zero, hT] at e
  simpa only [smul_sub, Finset.sum_sub_distrib, ← sub_eq_add_neg] using e

/-- **The inverse of the `T`-Cartan matrix exists in finite type.** -/
theorem exists_isTCartanInverse (hC : C.IsFiniteType) :
    ∃ (l : ℕ) (c : I → I → LaurentPolynomial ℤ), C.IsTCartanInverse l c := by
  choose P y hP _ hlow hper hrec using hC.exists_periodic_solution
  set l : ℕ := ∏ j, P j with hl
  have hlpos : 0 < l := Finset.prod_pos fun j _ => hP j
  have hperiod : ∀ (j k : I) (s : ℤ), (C.d k : ℤ) ≤ s →
      y j k (s + (2 * l : ℕ)) = y j k s := by
    intro j k
    obtain ⟨q, hq⟩ : P j ∣ 2 * l :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left 2
    rw [hq]
    clear hq
    intro s hs
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, hper j k _ (by omega), ih]
  -- one period of a solution
  let z : I → I → LaurentPolynomial ℤ := fun j k =>
    ∑ s ∈ Finset.Ico (C.d k : ℤ) (C.d k + (2 * l : ℕ)), AddMonoidAlgebra.single s (y j k s)
  have hz : ∀ j k m, (z j k).coeff m = y j k m - y j k (m - (2 * l : ℕ)) := by
    intro j k m
    simp only [z, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Ico]
    split_ifs with h
    · rw [hlow j k (m - (2 * l : ℕ)) (by omega), sub_zero]
    · rcases lt_or_ge m (C.d k) with h' | h'
      · rw [hlow j k m h', hlow j k _ (by omega), sub_zero]
      · rw [← hperiod j k (m - (2 * l : ℕ)) (by omega), sub_add_cancel, sub_self]
  have hmul : ∀ (p : LaurentPolynomial ℤ) (b m : ℤ), (T b * p).coeff m = p.coeff (m - b) :=
    fun p b m => by
      rw [show (T b : LaurentPolynomial ℤ) = AddMonoidAlgebra.single b 1 from rfl,
        AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m - b) fun _ _ => by omega, one_mul]
  have hcol : ∀ j i, ∑ k, (T (C.pairing i k) - T (-C.pairing i k)) * z j k =
      if i = j then T ((2 * l : ℕ) - (C.d j : ℤ)) - T (-(C.d j : ℤ)) else 0 := by
    intro j i
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    have h₁ := hrec j i m
    have h₂ := hrec j i (m - (2 * l : ℕ))
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sub_mul,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hmul, hz, sub_neg_eq_add]
    have e : ∀ k, y j k (m - C.pairing i k) - y j k (m - C.pairing i k - (2 * l : ℕ)) -
          (y j k (m + C.pairing i k) - y j k (m + C.pairing i k - (2 * l : ℕ))) =
        (y j k (m - (2 * l : ℕ) + C.pairing i k) - y j k (m - (2 * l : ℕ) - C.pairing i k)) -
          (y j k (m + C.pairing i k) - y j k (m - C.pairing i k)) := fun k => by
      rw [sub_right_comm m, add_sub_right_comm m]
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, h₁, h₂]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl]
      simp only [true_and, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact congrArg₂ (· - ·) (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)
    · simp [hij]
  refine ⟨l, fun i k => T ((C.d i : ℤ) - l) * z i k, hlpos, fun i k => ?_⟩
  have h := congrArg (T ((C.d i : ℤ) - l) * ·) (hcol i k)
  simp only [Finset.mul_sum, mul_ite, mul_zero, mul_sub, ← T_add] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h.trans ?_)
  · rw [show C.pairing j k = C.pairing k j from C.symm j k]
    ring
  · rcases eq_or_ne i k with rfl | hik
    · rw [if_pos rfl, if_pos rfl]
      refine congrArg₂ (· - ·) (congrArg T ?_) (congrArg T ?_) <;> push_cast <;> ring
    · rw [if_neg hik, if_neg hik.symm]

end QuantumGroup.CartanDatum

end
