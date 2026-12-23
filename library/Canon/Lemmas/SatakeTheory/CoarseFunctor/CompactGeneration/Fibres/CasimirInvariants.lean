import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Casimir
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Polynomials in the entries of a matrix and its inverse that `gl_n` kills

Such a polynomial is constant on the straight line, over power series, from the identity to an
invertible matrix.  Its denominator is a power of the determinant, so it has the same value at both
ends of the line.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.derivation_entryEval`: the chain rule.
* `SatakeTheory.CoarseFunctor.Fibres.entryEval_eq_algebraMap`
-/

universe u

open MvPolynomial

namespace SatakeTheory.CoarseFunctor.Fibres

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entryField_X_inl (i j k l : n) :
    entryField i j (X (.inl (k, l))) = if l = j then X (.inl (k, i)) else 0 := by
  rw [entryField_apply, Finset.sum_eq_single k]
  · simp [pderiv_X, Pi.single_apply]
  · intro b _ hb
    simp [pderiv_X, hb.symm]
  · exact fun h => absurd (Finset.mem_univ k) h

theorem entryField_X_inr (i j k l : n) :
    entryField i j (X (.inr (k, l))) = if k = i then -X (.inr (j, l)) else 0 := by
  rw [entryField_apply, Finset.sum_eq_single l]
  · simp only [pderiv_X, Pi.single_apply]
    split_ifs <;> simp_all
  · intro b _ hb
    simp [pderiv_X, hb.symm]
  · exact fun h => absurd (Finset.mem_univ l) h

variable {B : Type u} [CommRing B] [Algebra ℚ B]

/-- The value of a polynomial in the entries of a matrix and of its inverse. -/
noncomputable def entryEval (M : (Matrix n n B)ˣ) : EntryPolynomial n →ₐ[ℚ] B :=
  aeval (Sum.elim (fun s => M.1 s.1 s.2) fun s => (M⁻¹).1 s.1 s.2)

@[simp]
theorem entryEval_inl (M : (Matrix n n B)ˣ) (s : n × n) :
    entryEval M (X (.inl s)) = M.1 s.1 s.2 := by
  rw [entryEval, aeval_X, Sum.elim_inl]

@[simp]
theorem entryEval_inr (M : (Matrix n n B)ˣ) (s : n × n) :
    entryEval M (X (.inr s)) = (M⁻¹).1 s.1 s.2 := by
  rw [entryEval, aeval_X, Sum.elim_inr]

section Operator

variable (M : (Matrix n n B)ˣ) {T : Type*} [AddCommGroup T] [Module B T] {D : T →+ T}
  {N : Matrix n n B} (hD : ∀ k l t, D (M.1 k l • t) = M.1 k l • D t + (M.1 * N) k l • t)

include hD

omit [Algebra ℚ B] in
/-- An operator which multiplies a matrix from the right with `N` multiplies its inverse from the
left with `-N`. -/
theorem apply_inv_smul (k l : n) (t : T) :
    D ((M⁻¹).1 k l • t) = (M⁻¹).1 k l • D t - (N * (M⁻¹).1) k l • t := by
  have h₁ (a : n) : ∑ b, M.1 a b • D ((M⁻¹).1 b l • t) =
      (1 : Matrix n n B) a l • D t - (M.1 * (N * (M⁻¹).1)) a l • t := by
    have h : ∑ b, M.1 a b • (M⁻¹).1 b l • t = (1 : Matrix n n B) a l • t := by
      simp only [smul_smul, ← Finset.sum_smul]
      rw [← Matrix.mul_apply, M.mul_inv]
    have h' := (map_sum D _ _).symm.trans (congrArg D h)
    have h'' : ∑ b, (M.1 * N) a b • (M⁻¹).1 b l • t = (M.1 * (N * (M⁻¹).1)) a l • t := by
      simp only [smul_smul, ← Finset.sum_smul]
      rw [← Matrix.mul_apply, Matrix.mul_assoc]
    simp only [hD, Finset.sum_add_distrib, h''] at h'
    rw [eq_sub_iff_add_eq, h', Matrix.one_apply]
    split_ifs
    · rw [one_smul, one_smul]
    · rw [zero_smul, zero_smul, map_zero]
  have h₂ : D ((M⁻¹).1 k l • t) = ∑ a, (M⁻¹).1 k a • ∑ b, M.1 a b • D ((M⁻¹).1 b l • t) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, M.inv_mul, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h₂]
  simp only [h₁, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul,
    ← Matrix.mul_apply, Matrix.mul_one]
  rw [← Matrix.mul_assoc, M.inv_mul, Matrix.one_mul]

/-- **The chain rule**: an operator which multiplies a matrix from the right with `N` acts on the
polynomials in its entries by the combination of the fields of `gl_n` with the entries of `N`. -/
theorem apply_entryEval_smul (p : EntryPolynomial n) (t : T) : D (entryEval M p • t) =
    entryEval M p • D t + (∑ i, ∑ j, N i j * entryEval M (entryField i j p)) • t := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C a =>
    let _ : Module ℚ T := Module.compHom T (algebraMap ℚ B)
    rw [← algebraMap_eq, AlgHom.commutes]
    refine (map_rat_smul D a t).trans ?_
    simp
  | add p q hp hq =>
    simp only [map_add, add_smul, hp, hq, mul_add, Finset.sum_add_distrib]
    abel
  | mul_X p s hp =>
    have hX (t : T) : D (entryEval M (X s) • t) = entryEval M (X s) • D t +
        (∑ i, ∑ j, N i j * entryEval M (entryField i j (X s))) • t := by
      rcases s with ⟨k, l⟩ | ⟨k, l⟩
      · rw [entryEval_inl, hD, Matrix.mul_apply]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single l]
        · rw [entryField_X_inl, if_pos rfl, entryEval_inl, mul_comm]
        · intro j _ hj
          rw [entryField_X_inl, if_neg hj.symm, map_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ l) h
      · rw [entryEval_inr, apply_inv_smul M hD, Finset.sum_eq_single k, Matrix.mul_apply,
          sub_eq_add_neg, ← neg_smul, ← Finset.sum_neg_distrib]
        · congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [entryField_X_inr, if_pos rfl, map_neg, entryEval_inr, mul_neg]
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [entryField_X_inr, if_neg hi.symm, map_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ k) h
    have h : ∑ i, ∑ j, N i j * entryEval M (entryField i j (p * X s)) =
        entryEval M p * ∑ i, ∑ j, N i j * entryEval M (entryField i j (X s)) +
          entryEval M (X s) * ∑ i, ∑ j, N i j * entryEval M (entryField i j p) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [h, map_mul, mul_smul, hp, hX, smul_add, add_smul, mul_smul, mul_smul,
      mul_comm (entryEval M (X s)), mul_smul, add_assoc]

end Operator

/-- The chain rule for a derivation. -/
theorem derivation_entryEval (M : (Matrix n n B)ˣ) (D : Derivation ℚ B B) {N : Matrix n n B}
    (h : ∀ k l, D (M.1 k l) = (M.1 * N) k l) (p : EntryPolynomial n) :
    D (entryEval M p) = ∑ i, ∑ j, N i j * entryEval M (entryField i j p) := by
  have := apply_entryEval_smul M (D := D.toLinearMap.toAddMonoidHom) (N := N) (fun k l t => by
    refine (D.leibniz _ _).trans ?_
    rw [h, smul_eq_mul t, mul_comm t]
    rfl) p 1
  simpa using this

theorem map_entryEval {B' : Type*} [CommRing B'] [Algebra ℚ B'] (f : B →+* B')
    (M : (Matrix n n B)ˣ) (p : EntryPolynomial n) :
    f (entryEval M p) = entryEval (Units.map f.mapMatrix.toMonoidHom M) p := by
  suffices h : f.toRatAlgHom.comp (entryEval M) =
      entryEval (Units.map f.mapMatrix.toMonoidHom M) from DFunLike.congr_fun h p
  refine MvPolynomial.algHom_ext fun s => ?_
  rcases s with s | s
  · rw [AlgHom.comp_apply, entryEval_inl, entryEval_inl]
    rfl
  · rw [AlgHom.comp_apply, entryEval_inr, entryEval_inr, ← map_inv]
    rfl

/-- The straight line from the identity to a matrix. -/
noncomputable def matrixLine (M : Matrix n n B) : Matrix n n (Polynomial B) :=
  .of fun i j => Polynomial.C ((1 : Matrix n n B) i j) + Polynomial.X * Polynomial.C ((M - 1) i j)

omit [Fintype n] [Algebra ℚ B] in
theorem eval_matrixLine (M : Matrix n n B) (b : B) (i j : n) :
    (matrixLine M i j).eval b = (1 : Matrix n n B) i j + b * (M - 1) i j := by
  rw [matrixLine, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C]

omit [Algebra ℚ B] in
theorem inv_apply_mul_det (U : (Matrix n n B)ˣ) (k l : n) :
    (U⁻¹).1 k l * U.1.det = U.1.adjugate k l := by
  have h : U.1.adjugate = U.1.det • (U⁻¹).1 := by
    rw [← Matrix.mul_one U.1.adjugate, ← U.mul_inv, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul]
  rw [h, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The denominator of a polynomial in the entries of a matrix and its inverse is a power of the
determinant. -/
theorem exists_mul_det_pow {R : Type u} [CommRing R] [Algebra ℚ R] (L : Matrix n n R)
    (q : EntryPolynomial n) : ∃ (m : ℕ) (r : R), ∀ {B : Type u} [CommRing B] [Algebra ℚ B]
      (f : R →+* B) (U : (Matrix n n B)ˣ), f.mapMatrix L = U.1 →
        entryEval U q * U.1.det ^ m = f r := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, algebraMap ℚ R a, fun f U _ => by
      rw [pow_zero, mul_one, ← algebraMap_eq, AlgHom.commutes, RingHom.map_rat_algebraMap]⟩
  | add p q hp hq =>
    obtain ⟨m, r, h⟩ := hp
    obtain ⟨m', r', h'⟩ := hq
    refine ⟨m + m', r * L.det ^ m' + r' * L.det ^ m, fun f U hU => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, RingHom.map_det, hU, ← h f U hU,
      ← h' f U hU]
    ring
  | mul_X p s hp =>
    obtain ⟨m, r, h⟩ := hp
    rcases s with ⟨k, l⟩ | ⟨k, l⟩
    · refine ⟨m, r * L k l, fun f U hU => ?_⟩
      rw [map_mul, map_mul, ← h f U hU, entryEval_inl, ← hU, mul_right_comm]
      rfl
    · refine ⟨m + 1, r * L.adjugate k l, fun f U hU => ?_⟩
      have hk : f (L.adjugate k l) = U.1.adjugate k l :=
        congrFun (congrFun ((f.map_adjugate L).trans (congrArg _ hU)) k) l
      rw [map_mul, map_mul, ← h f U hU, entryEval_inr, hk, ← inv_apply_mul_det U k l, pow_succ]
      ring

/-- **A polynomial in the entries of a matrix and its inverse that the fields of `gl_n` kill is
constant** on invertible matrices. -/
theorem entryEval_eq_algebraMap {p : EntryPolynomial n} (hp : ∀ i j, entryField i j p = 0)
    (M : (Matrix n n B)ˣ) :
    entryEval M p = algebraMap ℚ B (entryEval (1 : (Matrix n n ℚ)ˣ) p) := by
  let c : Polynomial B →+* PowerSeries B := Polynomial.coeToPowerSeries.ringHom
  have hc (P : Polynomial B) : PowerSeries.constantCoeff (c P) = P.eval 0 := by
    simp [c, Polynomial.coeff_zero_eq_eval_zero]
  have hQ₀ : PowerSeries.constantCoeff.mapMatrix (c.mapMatrix (matrixLine M.1)) = 1 := by
    ext i j
    exact (hc _).trans ((eval_matrixLine _ _ _ _).trans (by rw [zero_mul, add_zero]))
  have hd : IsUnit (c.mapMatrix (matrixLine M.1)).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, hQ₀, Matrix.det_one]
    exact isUnit_one
  let Q : (Matrix n n (PowerSeries B))ˣ := Matrix.nonsingInvUnit _ hd
  have hM : (Polynomial.evalRingHom 1).mapMatrix (matrixLine M.1) = M.1 := by
    ext i j
    refine (eval_matrixLine _ _ _ _).trans ?_
    rw [one_mul, Matrix.sub_apply, add_sub_cancel]
  set κ := entryEval (1 : (Matrix n n ℚ)ˣ) p
  have h₁ : entryEval Q p = algebraMap ℚ _ κ := by
    have : IsAddTorsionFree B := .of_module_rat B
    let D := (PowerSeries.derivative B).restrictScalars ℚ
    refine PowerSeries.derivative.ext (R := B) ?_ ?_
    · have h := derivation_entryEval Q D (N := (Q⁻¹).1 * Q.1.map D)
        (fun k l => by rw [← Matrix.mul_assoc, Q.mul_inv, Matrix.one_mul, Matrix.map_apply]) p
      simp only [hp, map_zero, mul_zero, Finset.sum_const_zero] at h
      exact h.trans (D.map_algebraMap κ).symm
    · rw [map_entryEval, RingHom.map_rat_algebraMap, ← (algebraMap ℚ B).map_rat_algebraMap]
      have h₂ := map_entryEval (algebraMap ℚ B) (1 : (Matrix n n ℚ)ˣ) p
      rw [map_one] at h₂
      rw [show Units.map (PowerSeries.constantCoeff (R := B)).mapMatrix.toMonoidHom Q = 1 from
        Units.ext hQ₀]
      exact h₂.symm
  obtain ⟨m, P, h₂⟩ := exists_mul_det_pow (matrixLine M.1) p
  have h₃ := h₂ c Q rfl
  have hinj : Function.Injective c := Polynomial.coe_injective B
  have h₄ : algebraMap ℚ _ κ * (matrixLine M.1).det ^ m = P := hinj (by
    rw [← h₃, h₁, map_mul, map_pow, RingHom.map_det, RingHom.map_rat_algebraMap]
    rfl)
  have h₅ := h₂ (Polynomial.evalRingHom 1) M hM
  rw [← h₄, map_mul, map_pow, RingHom.map_det, hM, RingHom.map_rat_algebraMap] at h₅
  exact (((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).pow m).mul_right_cancel h₅

end SatakeTheory.CoarseFunctor.Fibres
