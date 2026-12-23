/-
The matrices and the scalars of the clasp element of rank one, summed along the monomials.
-/
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.RootSystem.CartanDet
import Canon.QuantumGroup.UhCore

/-!
# Sums over the monomials of rank one

The monomials `e_h(n)` of the quantum group `U_√h` along a one-letter word are indexed by three
natural numbers.  In the vector representation of rank one only those with `n₁` and `n₃` at most `1`
are not zero, so that a sum over the monomials is a sum of four series in `n₂`, which are
exponential series.

## Main statements

* `Published3.DrinfeldJimbo.sum_cartan_mul_inv`, `Published3.DrinfeldJimbo.inv_cartan_eq`: the
  inverse of the Cartan matrix of a datum of finite type.
* `Published3.DrinfeldJimbo.X_sq_mul_shift`, `Published3.DrinfeldJimbo.coeff_two_q_zpow`: the powers
  of `v = e^{h/2}` modulo `h` and modulo `h ^ 2`.
* `Published3.DrinfeldJimbo.hasSum_exp`: the exponential series of `v ^ (± d)`.
-/

open PowerSeries QuantumGroup
open scoped Kronecker

namespace Published3.DrinfeldJimbo

section Cartan

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- In finite type `∑ l, a_jl (a⁻¹)_li` is `1` for `j = i` and `0` otherwise. -/
theorem sum_cartan_mul_inv (hC : C.IsFiniteType) (i j : I) :
    ∑ l, (C.cartan j l : ℚ) * (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ l i =
      if j = i then 1 else 0 := by
  have hdet : IsUnit (C.cartan.map (Int.cast : ℤ → ℚ)).det := by
    have h : (C.cartan.map (Int.cast : ℤ → ℚ)).det = ((C.cartan.det : ℤ) : ℚ) :=
      ((Int.castRingHom ℚ).map_det C.cartan).symm
    rw [h]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast hC.det_cartan_pos.ne')
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet) j) i
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- The inverse of the Cartan matrix `a` in terms of the inverse `c` of the matrix `(d_i a_ij)`:
`(a⁻¹)_ji = d_i c_ij`. -/
theorem inv_cartan_eq (i j : I) :
    (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ j i = C.d i * UhB.rMatrix.invPairing C i j := by
  have hd : ∀ l, (C.d l : ℚ) ≠ 0 := fun l => by exact_mod_cast (C.d_pos l).ne'
  have h : (Matrix.of fun i j => (C.pairing i j : ℚ)) =
      Matrix.diagonal (fun l => (C.d l : ℚ)) * C.cartan.map (Int.cast : ℤ → ℚ) := by
    ext x y
    simp [CartanDatum.pairing]
  rw [UhB.rMatrix.invPairing_symm, UhB.rMatrix.invPairing, h, Matrix.mul_inv_rev,
    Matrix.inv_diagonal, Matrix.mul_diagonal, mul_left_comm]
  have hu : IsUnit fun l => (C.d l : ℚ) :=
    IsUnit.of_mul_eq_one (fun l => (C.d l : ℚ)⁻¹) (funext fun l => mul_inv_cancel₀ (hd l))
  have h1 := congrFun (Ring.mul_inverse_cancel _ hu) i
  rw [Pi.mul_apply, Pi.one_apply] at h1
  rw [h1, mul_one]

end Cartan

section Lines

variable {I : Type*}

/-- The triple `n = (n₁, n₂, n₃)` with the entries `a`, `p` and `b`, for a one-letter word. -/
noncomputable abbrev triple (i : I) (a p b : ℕ) : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ) :=
  (fun _ => a, Finsupp.single i p, fun _ => b)

variable [Subsingleton I]

/-- For an index set with one element every triple is of the form `triple i a p b`. -/
theorem eq_triple (i : I) (n : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ)) :
    n = triple i (n.1 0) (n.2.1 i) (n.2.2 0) :=
  Prod.ext (funext fun r => congrArg n.1 (Subsingleton.elim r 0)) (Prod.ext
    (Finsupp.ext fun j => by rw [Subsingleton.elim j i, Finsupp.single_eq_same])
    (funext fun r => congrArg n.2.2 (Subsingleton.elim r 0)))

end Lines

section Scalars

variable (k : Type*) [CommRing k]

/-- A multiple of `X ^ m` is the product of `X ^ m` and of the series whose coefficients are those
of the multiple, moved by `m`. -/
theorem X_pow_mul_shift {f : k⟦X⟧} {m : ℕ} (h : X ^ m ∣ f) :
    X ^ m * (PowerSeries.mk fun p => coeff (p + m) f) = f := by
  obtain ⟨g, rfl⟩ := h
  congr 1
  ext p
  rw [coeff_mk, coeff_X_pow_mul]

variable [Algebra ℚ k]

/-- At the parameter of `U_√h` the powers of `v = e^{h/2}` are `1` modulo `h = X ^ 2`, so that
`1 - v ^ m` is divisible by `h`. -/
theorem X_sq_mul_shift (m : ℤ) :
    (X : k⟦X⟧) ^ 2 * (PowerSeries.mk fun p => coeff (p + 2)
        (1 - ((UhB.q k (UhSqrt.parameter k) ^ m : k⟦X⟧ˣ) : k⟦X⟧))) =
      1 - ((UhB.q k (UhSqrt.parameter k) ^ m : k⟦X⟧ˣ) : k⟦X⟧) := by
  refine X_pow_mul_shift k (X_pow_dvd_iff.2 fun n hn => ?_)
  have h0 : constantCoeff (UhSqrt.parameter k) = 0 := by simp [UhSqrt.parameter]
  interval_cases n
  · rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, UhB.constantCoeff_q_zpow, sub_self]
  · rw [map_sub, UhB.coeff_one_q_zpow, h0, mul_zero, sub_zero, coeff_one]
    simp

/-- The quadratic coefficient of `v ^ m = e^{m X² / 2}` is `m / 2`. -/
theorem coeff_two_q_zpow (m : ℤ) :
    coeff 2 ((UhB.q k (UhSqrt.parameter k) ^ m : k⟦X⟧ˣ) : k⟦X⟧) = algebraMap ℚ k (m / 2) := by
  have e : PowerSeries.C (m : k) * (X * UhSqrt.parameter k) =
      X ^ 2 * PowerSeries.C (algebraMap ℚ k (m / 2)) := by
    have h : algebraMap ℚ k (m / 2) = (m : k) * algebraMap ℚ k 2⁻¹ := by
      rw [div_eq_mul_inv, map_mul, map_intCast]
    rw [UhSqrt.parameter, h, map_mul, Algebra.smul_def, PowerSeries.algebraMap_apply]
    ring
  rw [UhB.q_zpow_val, UhB.coeff_two_exp_subst k ⟨_, e⟩, e, coeff_X_pow_mul']
  simp

/-- The exponential series with the exponents `- d X² / 2` and `d X² / 2` have the sums `v ^ (-d)`
and `v ^ d`, for `v = e^{X² / 2}`. -/
theorem hasSum_exp (d : ℕ) :
    Hadic.HasSum k (fun p : ℕ => PowerSeries.C (algebraMap ℚ k (1 / p.factorial)) *
        (-(PowerSeries.C (algebraMap ℚ k (d / 2)) * X ^ 2)) ^ p)
      (((UhB.q k (UhSqrt.parameter k) ^ d)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ∧
    Hadic.HasSum k (fun p : ℕ => PowerSeries.C (algebraMap ℚ k (1 / p.factorial)) *
        (PowerSeries.C (algebraMap ℚ k (d / 2)) * X ^ 2) ^ p)
      ((UhB.q k (UhSqrt.parameter k) ^ d : k⟦X⟧ˣ) : k⟦X⟧) := by
  have e : (X : k⟦X⟧) * (d • UhSqrt.parameter k) =
      PowerSeries.C (algebraMap ℚ k (d / 2)) * X ^ 2 := by
    have h : algebraMap ℚ k (d / 2) = (d : k) * algebraMap ℚ k 2⁻¹ := by
      rw [div_eq_mul_inv, map_mul, map_natCast]
    rw [UhSqrt.parameter, h, map_mul, Algebra.smul_def, PowerSeries.algebraMap_apply, map_natCast,
      nsmul_eq_mul]
    ring
  rw [UhB.q_pow_inv_val, UhB.q_pow_val, e]
  constructor
  · convert Hadic.hasSum_subst k (exp k) (b := -(PowerSeries.C (algebraMap ℚ k (d / 2)) * X ^ 2))
      (by simp) using 2 with p
    rw [coeff_exp, smul_eq_mul]
  · convert Hadic.hasSum_subst k (exp k) (b := PowerSeries.C (algebraMap ℚ k (d / 2)) * X ^ 2)
      (by simp) using 2 with p
    rw [coeff_exp, smul_eq_mul]

/-- The coefficient of `X ^ 3` in `v ^ d = e^{d X² / 2}` is `0`. -/
theorem coeff_three_q_pow (d : ℕ) :
    coeff 3 ((UhB.q k (UhSqrt.parameter k) ^ d : k⟦X⟧ˣ) : k⟦X⟧) = 0 := by
  obtain ⟨F, hF⟩ := (hasSum_exp k d).2 4
  obtain ⟨y, hy⟩ := hF F subset_rfl
  rw [sub_eq_iff_eq_add.1 hy, map_add, map_sum, smul_eq_mul, coeff_X_pow_mul',
    if_neg (by norm_num), zero_add]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mul_pow, ← pow_mul, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
    if_neg (by omega), mul_zero]

end Scalars

section Monomials

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The element `K_γ` for `γ = 0` is `1`. -/
theorem rootK_zero : UhB.rootK k C t (0 : I →₀ ℤ) = 1 := by
  ext
  have h0 : UhB.preRootH k C (0 : I →₀ ℤ) = 0 := by simp [UhB.preRootH]
  have h1 : (Polynomial.aeval (0 : FreeAlgebra k (I ⊕ I ⊕ I))).toRingHom =
      (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I))).comp (Polynomial.evalRingHom 0) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  change UhB.mk k C t (PowerSeries.map (Polynomial.aeval
    (UhB.preRootH k C (0 : I →₀ ℤ))).toRingHom ((exp (Polynomial k)).subst (UhB.cartanArg k t))) = 1
  rw [h0, h1, PowerSeries.map_comp, RingHom.comp_apply, UhB.map_eval_exp_subst_cartanArg, map_zero,
    zero_mul, UhB.exp_subst_zero, map_one, map_one]

/-- The monomials `e_h(n)` with `n₁ = n₂ = 0`. -/
theorem pbwElement_zero_zero [DecidableEq I] (w : List I) (n : Fin w.length → ℕ) :
    UhB.pbwElement k C t w (0, 0, n) =
      pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n := by
  have hF : pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
      (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w 0 = 1 := by
    simp [pbwDividedF, dividedPower_zero, List.ofFn_const]
  have hH : UhB.cartanMonomial k C t 0 = 1 := by simp [UhB.cartanMonomial]
  simp only [UhB.pbwElement, hF, hH, Pi.zero_apply, zero_smul, Finset.sum_const_zero, rootK_zero,
    Units.val_one, mul_one, one_mul]

/-- The monomial `e_h(0)` is `1`. -/
theorem pbwElement_zero [DecidableEq I] (w : List I) :
    UhB.pbwElement k C t w (0, 0, 0) = 1 := by
  rw [pbwElement_zero_zero]
  simp [pbwDividedE, dividedPower_zero, List.ofFn_const]

end Monomials

section Matrices

variable {R : Type*} [CommRing R]

/-- The product of a diagonal matrix and the matrix of `E`. -/
theorem diagonal_mul_E (x y : R) :
    (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 0, 0] = x • !![0, 1; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The product of the matrix of `F` and a diagonal matrix. -/
theorem F_mul_diagonal (x y : R) :
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![x, 0; 0, y] = x • !![0, 0; 1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The product of the matrices of `F` and `E`. -/
theorem F_mul_E :
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 0, 0] = !![0, 0; 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The Kronecker product of the matrices of the Cartan monomials `H_α ^ p` and `H̆ ^ p`, with the
scalar of the clasp element. -/
theorem cartan_kronecker {u D c y : R} (h : u * D = -1) (e : R) (p : ℕ) :
    (e * (u * y) ^ p) • (!![D ^ p, 0; 0, (-D) ^ p] ⊗ₖ !![c ^ p, 0; 0, (-c) ^ p]) =
      (e * (-(c * y)) ^ p) • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![1, 0; 0, 0] +
          !![0, 0; 0, 1] ⊗ₖ !![0, 0; 0, 1]) +
        (e * (c * y) ^ p) • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![0, 0; 0, 1] +
          !![0, 0; 0, 1] ⊗ₖ !![1, 0; 0, 0]) := by
  have h1 : (u * y) ^ p * (D ^ p * c ^ p) = (-(c * y)) ^ p := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    linear_combination (c * y) * h
  have h2 : (u * y) ^ p * (D ^ p * (-c) ^ p) = (c * y) ^ p := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    linear_combination -(c * y) * h
  have h3 : (u * y) ^ p * ((-D) ^ p * c ^ p) = (c * y) ^ p := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    linear_combination -(c * y) * h
  have h4 : (u * y) ^ p * ((-D) ^ p * (-c) ^ p) = (-(c * y)) ^ p := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    linear_combination (c * y) * h
  ext ⟨x, y⟩ ⟨z, w⟩ : 1
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    simp [mul_assoc, h1, h2, h3, h4]

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Subsingleton I] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The divided powers of `E` and `F` in the vector representation of rank one. -/
theorem rankOneRep_dividedPower (i : I) (a : ℕ) :
    (UhB.rankOneRep k C t (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) a) =
      if a = 0 then 1 else if a = 1 then !![0, 1; 0, 0] else 0) ∧
    UhB.rankOneRep k C t (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) a) =
      if a = 0 then 1 else if a = 1 then !![0, 0; 1, 0] else 0 := by
  rcases a with _ | _ | a
  · simp [dividedPower_zero]
  · simp [dividedPower_one, UhB.rankOneRep_E, UhB.rankOneRep_F]
  · have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
      ext x y : 1
      fin_cases x <;> fin_cases y <;> simp [pow_two]
    have hF : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
      ext x y : 1
      fin_cases x <;> fin_cases y <;> simp [pow_two]
    have h2 : ∀ M : Matrix (Fin 2) (Fin 2) k⟦X⟧, M ^ 2 = 0 → M ^ (a + 1 + 1) = 0 := fun M h => by
      rw [add_assoc, one_add_one_eq_two, pow_add, h, mul_zero]
    simp [dividedPowerB, UhB.rankOneRep_E, UhB.rankOneRep_F, h2 _ hE, h2 _ hF]

/-- The product of a power of `K_i` and a diagonal matrix in the vector representation of rank one.
-/
theorem rankOneRep_K_pow_mul (i : I) (a : ℕ) (x y : k⟦X⟧) :
    UhB.rankOneRep k C t ((UhB.K k C t i ^ a : (UhB k C t)ˣ) : UhB k C t) *
        Matrix.diagonal ![x, y] =
      !![((UhB.q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) ^ a * x, 0;
        0, (((UhB.q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ a * y] := by
  have e : (!![((UhB.q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0;
      0, (((UhB.q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)] : Matrix (Fin 2) (Fin 2) k⟦X⟧) =
        Matrix.diagonal ![((UhB.q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧),
          (((UhB.q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)] := by
    ext x y : 1
    fin_cases x <;> fin_cases y <;> simp
  rw [Units.val_pow_eq_pow_val, map_pow, UhB.rankOneRep_K, e, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal]
  ext x y : 1
  fin_cases x <;> fin_cases y <;> simp

end Matrices

end Published3.DrinfeldJimbo
