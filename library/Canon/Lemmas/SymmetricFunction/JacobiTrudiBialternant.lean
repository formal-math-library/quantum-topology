/-
Jacobi–Trudi determinants in finitely many variables as quotients of alternants.
-/
import Canon.Lemmas.SymmetricFunction.JacobiTrudiPieri
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The bialternant formula

For finitely many elements `x a` of a commutative ring, `JacobiTrudi.completeHom x k` is the
`k`-th complete homogeneous function of them.  For a sequence `b` of length `N` the Jacobi–Trudi
determinant of these values, times the alternant `det (x a ^ (N - 1 - i))`, is the alternant
`det (x a ^ (b i + N - 1 - i))`; and it is zero when `b` has more positive terms than there are
variables.

## Main results

* `JacobiTrudi.jtDet_completeHom_mul_alternant`: the bialternant formula.
* `JacobiTrudi.jtDet_completeHom_eq_zero`: the vanishing beyond the number of variables.
* `JacobiTrudi.map_completeHom`: naturality.
-/

namespace JacobiTrudi

open Finset Matrix

variable {C : Type*} [CommRing C] {N : ℕ}

/-- The geometric series `∑ d, z ^ d X ^ d`. -/
def geomSeries (z : C) : PowerSeries C :=
  PowerSeries.mk fun d => z ^ d

/-- The `k`-th complete homogeneous function of the elements `x a`. -/
noncomputable def completeHom (x : Fin N → C) (k : ℕ) : C :=
  PowerSeries.coeff k (∏ a, geomSeries (x a))

/-- The series `∏ a ∈ S, (1 - x a X)`, the generating series of the signed elementary
functions. -/
noncomputable def elemSeries (x : Fin N → C) (S : Finset (Fin N)) : PowerSeries C :=
  ∏ a ∈ S, (1 - PowerSeries.C (x a) * PowerSeries.X)

/-- The geometric series is the inverse of `1 - z X`. -/
theorem geomSeries_mul (z : C) :
    geomSeries z * (1 - PowerSeries.C z * PowerSeries.X) = 1 := by
  ext d
  rw [mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul]
  cases d with
  | zero => simp [geomSeries]
  | succ d => simp [geomSeries, PowerSeries.coeff_succ_mul_X, pow_succ']

/-- The series of the complete functions times `∏ a, (1 - x a X)` is `1`. -/
theorem prod_geomSeries_mul_elemSeries (x : Fin N → C) :
    (∏ a, geomSeries (x a)) * elemSeries x univ = 1 := by
  rw [elemSeries, ← prod_mul_distrib, prod_eq_one fun a _ => geomSeries_mul (x a)]

/-- The coefficients of `∏ a ∈ S, (1 - x a X)` vanish beyond the size of `S`. -/
theorem coeff_elemSeries_eq_zero (x : Fin N → C) (S : Finset (Fin N)) {r : ℕ}
    (hr : S.card < r) : PowerSeries.coeff r (elemSeries x S) = 0 := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    rw [elemSeries, prod_empty, PowerSeries.coeff_one, if_neg (by omega)]
  | insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hr
    obtain ⟨r, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rw [elemSeries, prod_insert ha, sub_mul, one_mul, map_sub, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ← elemSeries, ih (by omega),
      ih (by omega), mul_zero, sub_zero]

/-- The coefficient at `p` of the product of the complete functions with a series whose
coefficients vanish from `M` on, as a sum of `M` terms. -/
theorem coeff_prod_geomSeries_mul (x : Fin N → C) {P : PowerSeries C} {M : ℕ}
    (hP : ∀ r, M ≤ r → PowerSeries.coeff r P = 0) (p : ℕ) :
    PowerSeries.coeff p ((∏ a, geomSeries (x a)) * P) =
      ∑ r ∈ range M, PowerSeries.coeff r P * extend (completeHom x) ((p : ℤ) - r) := by
  have h : ∀ r, PowerSeries.coeff r P * extend (completeHom x) ((p : ℤ) - r) =
      if r ≤ p then PowerSeries.coeff (p - r) (∏ a, geomSeries (x a)) * PowerSeries.coeff r P
      else 0 := by
    intro r
    split_ifs with hr
    · rw [← Nat.cast_sub hr, extend_natCast, completeHom, mul_comm]
    · rw [extend_of_neg _ (by omega), mul_zero]
  rw [sum_congr rfl fun r _ => h r, PowerSeries.coeff_mul,
    ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_filter]
  refine (sum_subset (fun r hr => ?_) fun r hr hr' => ?_).symm
  · simp only [mem_filter, mem_range] at hr ⊢
    omega
  · simp only [mem_filter, mem_range, not_and] at hr hr'
    have hMr : M ≤ r := by
      by_contra hlt
      exact hr' (by omega) (by omega)
    simp [hP r hMr]

/-- A power of one of the elements through the complete functions: the signed elementary
functions of the other elements are the coefficients. -/
theorem pow_eq_sum_mul_completeHom (x : Fin N → C) (j : Fin N) (p : ℕ) :
    x j ^ p = ∑ r ∈ range N, PowerSeries.coeff r (elemSeries x (univ.erase j)) *
      extend (completeHom x) ((p : ℤ) - r) := by
  rw [← coeff_prod_geomSeries_mul x (fun r hr => coeff_elemSeries_eq_zero x _ (by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
      have := j.isLt
      omega)) p]
  have h : (∏ a, geomSeries (x a)) * elemSeries x (univ.erase j) = geomSeries (x j) := by
    rw [← mul_prod_erase univ _ (mem_univ j), mul_assoc, elemSeries, ← prod_mul_distrib,
      prod_eq_one (fun a _ => geomSeries_mul (x a)), mul_one]
  rw [h, geomSeries, PowerSeries.coeff_mk]

/-- The recursion of the complete functions: their signed sum with the elementary functions
vanishes in positive degree. -/
theorem sum_elem_mul_completeHom_eq_zero (x : Fin N → C) {p : ℤ} (hp : 0 < p) :
    ∑ r ∈ range (N + 1), PowerSeries.coeff r (elemSeries x univ) *
      extend (completeHom x) (p - r) = 0 := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  rw [← coeff_prod_geomSeries_mul x (fun r hr => coeff_elemSeries_eq_zero x _ (by
      rw [card_univ, Fintype.card_fin]; omega)) p, prod_geomSeries_mul_elemSeries,
    PowerSeries.coeff_one, if_neg (by omega)]

/-- The complete function of degree zero is `1`. -/
@[simp]
theorem completeHom_zero (x : Fin N → C) : completeHom x 0 = 1 := by
  rw [completeHom, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine prod_eq_one fun a _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [geomSeries]

/-- The Jacobi–Trudi determinant of the zero sequence is `1`, when `h 0 = 1`. -/
theorem jtDet_zero_seq (h : ℕ → C) (h0 : h 0 = 1) : jtDet h (fun _ : Fin N => 0) = 1 := by
  rw [jtDet, det_of_isUpperTriangular fun i j (hij : id j < id i) => ?_]
  · exact prod_eq_one fun i _ => by simp [extend, h0]
  · rw [of_apply, extend_of_neg]
    simp only [id_eq, Fin.lt_def] at hij
    omega

/-- The Jacobi–Trudi matrix of the complete functions carries the coefficients of
`pow_eq_sum_mul_completeHom` to the matrix of an alternant. -/
theorem jtMatrix_mul_eq (x : Fin N → C) (b : Fin N → ℕ) :
    (Matrix.of fun i k : Fin N => extend (completeHom x) ((b i : ℤ) - i + k)) *
        (Matrix.of fun k j : Fin N =>
          PowerSeries.coeff (N - 1 - (k : ℕ)) (elemSeries x (univ.erase j))) =
      Matrix.of fun i j : Fin N => x j ^ (b i + (N - 1 - (i : ℕ))) := by
  ext i j
  rw [mul_apply, of_apply, pow_eq_sum_mul_completeHom x j, ← Fin.sum_univ_eq_sum_range
    (fun r => PowerSeries.coeff r (elemSeries x (univ.erase j)) *
      extend (completeHom x) (((b i + (N - 1 - (i : ℕ)) : ℕ) : ℤ) - r)) N,
    ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun k _ => ?_
  rw [of_apply, of_apply, Fin.revPerm_apply, Fin.val_rev, mul_comm]
  have hi := i.isLt
  have hk := k.isLt
  congr 2
  · congr 1
    omega
  · omega

/-- **The bialternant formula.**  The Jacobi–Trudi determinant of the complete functions of
`x 0, …, x (N-1)` times the alternant of `(N - 1 - i)` is the alternant of `(b i + N - 1 - i)`. -/
theorem jtDet_completeHom_mul_alternant (x : Fin N → C) (b : Fin N → ℕ) :
    jtDet (completeHom x) b * det (Matrix.of fun i j : Fin N => x j ^ (N - 1 - (i : ℕ))) =
      det (Matrix.of fun i j : Fin N => x j ^ (b i + (N - 1 - (i : ℕ)))) := by
  have h0 := congrArg det (jtMatrix_mul_eq x fun _ => 0)
  rw [det_mul, ← jtDet, jtDet_zero_seq _ (completeHom_zero x), one_mul] at h0
  simp only [Nat.zero_add] at h0
  rw [← h0, ← jtMatrix_mul_eq x b, det_mul, jtDet]

/-- The Jacobi–Trudi determinant of the complete functions of `N` elements vanishes for a
sequence of more than `N` positive terms. -/
theorem jtDet_completeHom_eq_zero (x : Fin N → C) {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (hL : N < L) : jtDet (completeHom x) b = 0 := by
  obtain ⟨L, rfl⟩ : ∃ t, L = t + 1 := ⟨L - 1, by omega⟩
  set M : Matrix (Fin (L + 1)) (Fin (L + 1)) C :=
    Matrix.of fun i k => extend (completeHom x) ((b i : ℤ) - i + k) with hM
  let c : Fin (L + 1) → C := fun k =>
    if L ≤ (k : ℕ) + N then PowerSeries.coeff (L - (k : ℕ)) (elemSeries x univ) else 0
  have hc : M *ᵥ c = 0 := by
    funext i
    have hi := i.isLt
    have hp : (0 : ℤ) < (b i : ℤ) - i + L := by
      have := hb i
      omega
    rw [Pi.zero_apply, ← sum_elem_mul_completeHom_eq_zero x hp, mulVec, dotProduct,
      ← Equiv.sum_comp Fin.revPerm]
    have hsub : ∑ r ∈ range (N + 1), PowerSeries.coeff r (elemSeries x univ) *
          extend (completeHom x) ((b i : ℤ) - i + L - r) =
        ∑ r ∈ range (L + 1), if r ≤ N then PowerSeries.coeff r (elemSeries x univ) *
          extend (completeHom x) ((b i : ℤ) - i + L - r) else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, mem_range]
      omega
    rw [hsub, ← Fin.sum_univ_eq_sum_range
      (fun r => if r ≤ N then PowerSeries.coeff r (elemSeries x univ) *
        extend (completeHom x) ((b i : ℤ) - i + L - r) else 0) (L + 1)]
    refine sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    simp only [hM, c, of_apply, Fin.revPerm_apply, Fin.val_rev]
    by_cases hkN : (k : ℕ) ≤ N
    · rw [if_pos (by omega), if_pos hkN, mul_comm]
      congr 2
      · congr 1
        omega
      · omega
    · rw [if_neg (by omega), if_neg hkN, mul_zero]
  have hlast : c (Fin.last L) = 1 := by
    rw [show c (Fin.last L) = PowerSeries.coeff (L - (Fin.last L : ℕ)) (elemSeries x univ) from
      if_pos (by simp), Fin.val_last, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
      elemSeries, map_prod]
    exact prod_eq_one fun a _ => by simp
  have h1 := congrArg (fun v => v (Fin.last L)) (congrArg (M.adjugate *ᵥ ·) hc)
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero, Pi.smul_apply,
    Pi.zero_apply, hlast, smul_eq_mul, mul_one] at h1
  exact h1

/-- Ring homomorphisms carry complete functions to complete functions. -/
theorem map_completeHom {D : Type*} [CommRing D] (f : C →+* D) (x : Fin N → C) (k : ℕ) :
    f (completeHom x k) = completeHom (fun a => f (x a)) k := by
  rw [completeHom, completeHom, ← PowerSeries.coeff_map, map_prod]
  congr 2
  funext a
  ext d
  simp [geomSeries]

/-- Ring homomorphisms carry Jacobi–Trudi determinants to Jacobi–Trudi determinants. -/
theorem map_jtDet {D : Type*} [CommRing D] (f : C →+* D) (h : ℕ → C) {L : ℕ} (b : Fin L → ℕ) :
    f (jtDet h b) = jtDet (fun k => f (h k)) b := by
  rw [jtDet, jtDet, RingHom.map_det]
  congr 1
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, extend, apply_ite f, map_zero]

end JacobiTrudi
