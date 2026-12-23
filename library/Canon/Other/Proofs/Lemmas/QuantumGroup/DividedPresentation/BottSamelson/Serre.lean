import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.GroupLaw
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping

/-!
# The higher Serre relations on Bott–Samelson coordinates

Over `ℚ` the bracket `(ad e_i) ^ (1 - a i j) e_j` commutes with the derivative in the first
coordinate and vanishes where that coordinate is zero, so it vanishes. Hence the divided powers
satisfy the higher Serre relations over `ℚ`, so over `ℤ`, so over every ring.

## Main results

* `Canon.BottSamelson.isDividedFamily_dividedE`.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon

namespace BottSamelson

open ExpAdjoint

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I] (l : I → ℤ) {n : ℕ}

/-- The operator of the coroot `h i`: `pairing C w l i m` on the monomial `m`. -/
def corootOp {R : Type*} [CommRing R] (w : Fin n → I) (i : I) :
    Module.End R (MvPolynomial (Fin n) R) :=
  l i • 1 - ∑ k, C.a i (w k) • LinearMap.mulLeft R (X k) ∘ₗ (pderiv k).toLinearMap

omit [DecidableEq I] in
lemma corootOp_apply_of_isWeightedHomogeneous {R : Type*} [CommRing R] (w : Fin n → I) (i : I)
    {ν : I →₀ ℕ} {P : MvPolynomial (Fin n) R} (hP : IsWeightedHomogeneous (letterWeight w) P ν) :
    corootOp C l w i P = DividedPresentation.stringWeight C l i ν • P := by
  rw [← sum_smul_X_mul_pderiv C w l i hP]
  simp [corootOp]

/-- The commutator of the first derivative with `e_j`. -/
lemma adjoint_pderiv_dividedE (w : Fin (n + 1) → I) (j : I) :
    adjoint ℚ ((pderiv 0).toLinearMap : Module.End ℚ (MvPolynomial (Fin (n + 1)) ℚ))
        (dividedE C w l j 1) = if w 0 = j then corootOp C l w j else 0 := by
  refine (MvPolynomial.basisMonomials (Fin (n + 1)) ℚ).ext fun m => ?_
  have hm := isWeightedHomogeneous_monomial (letterWeight w) m (1 : ℚ) rfl
  simp only [coe_basisMonomials, adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Derivation.coeFn_coe]
  split_ifs with h
  · subst h
    rw [corootOp_apply_of_isWeightedHomogeneous C l w _ hm, ← neg_sub,
      dividedE_one_pderiv_self C l hm, neg_smul, neg_neg]
  · rw [dividedE_one_pderiv_of_ne C l (Ne.symm h), sub_self, LinearMap.zero_apply]

/-- The coroot operator reads off the weight of `e_j`. -/
lemma adjoint_corootOp_dividedE (w : Fin n → I) (i j : I) :
    adjoint ℚ (corootOp (R := ℚ) C l w i) (dividedE C w l j 1) =
      (-C.a i j) • dividedE C w l j 1 := by
  refine (MvPolynomial.basisMonomials (Fin n) ℚ).ext fun m => ?_
  have hm := isWeightedHomogeneous_monomial (letterWeight w) m (1 : ℚ) rfl
  simp only [coe_basisMonomials, adjoint_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply]
  rw [corootOp_apply_of_isWeightedHomogeneous C l w _ hm,
    corootOp_apply_of_isWeightedHomogeneous C l w _ (isWeightedHomogeneous_dividedE C l hm),
    map_zsmul, ← sub_smul]
  congr 1
  rw [DividedPresentation.stringWeight, DividedPresentation.stringWeight,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
  push_cast
  ring

/-- A bracket that commutes with the first derivative and vanishes at zero vanishes. -/
lemma eq_zero_of_commute_pderiv {Y : Module.End ℚ (MvPolynomial (Fin (n + 1)) ℚ)}
    (hd : adjoint ℚ ((pderiv 0).toLinearMap : Module.End ℚ (MvPolynomial (Fin (n + 1)) ℚ)) Y = 0)
    (h0 : ∀ P, dropFirst (Y P) = 0) : Y = 0 := by
  refine LinearMap.ext fun P => coeffFirst_ext fun k => ?_
  induction k generalizing P with
  | zero => simpa [← dropFirst_eq_coeffFirst] using h0 P
  | succ k ih =>
    refine MvPolynomial.ext _ _ fun m => ?_
    have h := congrArg (coeff m) (ih (pderiv 0 P))
    have hc : Y (pderiv 0 P) = pderiv 0 (Y P) := (sub_eq_zero.1 (LinearMap.congr_fun hd P)).symm
    rw [hc, coeff_coeffFirst, coeff_pderiv] at h
    have hcons : Finsupp.cons k m + Finsupp.single (0 : Fin (n + 1)) 1 =
        Finsupp.cons (k + 1) m := by
      ext p
      cases p using Fin.cases with
      | zero => simp
      | succ p => simp
    rw [hcons] at h
    simp only [LinearMap.zero_apply, map_zero, coeff_zero, Finsupp.cons_zero, mul_eq_zero] at h ⊢
    rw [coeff_coeffFirst]
    exact h.resolve_right (Nat.cast_add_one_ne_zero k)

lemma adjoint_jacobi {A : Type*} [Ring A] [Algebra ℚ A] (d x z : A) :
    adjoint ℚ d (adjoint ℚ x z) =
      adjoint ℚ (adjoint ℚ d x) z + adjoint ℚ x (adjoint ℚ d z) := by
  simp only [adjoint_apply]
  noncomm_ring

/-- The Serre relations of the first-order operators. -/
theorem serre_dividedE : ∀ {n : ℕ} (w : Fin n → I) {i j : I}, i ≠ j →
    C.serre (fun k => dividedE (R := ℚ) C w l k 1) i j = 0
  | 0, w, i, j, _ => by
    simp [GeneralizedCartanMatrix.serre_eq_adjoint_pow, dividedE_of_length_zero]
  | n + 1, w, i, j, hij => by
    rw [GeneralizedCartanMatrix.serre_eq_adjoint_pow]
    obtain ⟨b, hb⟩ : ∃ b : ℕ, C.a i j = -(b : ℤ) :=
      ⟨(-C.a i j).toNat, by have := C.a_nonpos hij; omega⟩
    rw [show (1 - C.a i j).toNat = b + 1 by omega]
    have ih := serre_dividedE (Fin.tail w) hij
    rw [GeneralizedCartanMatrix.serre_eq_adjoint_pow,
      show (1 - C.a i j).toNat = b + 1 by omega] at ih
    set x := dividedE (R := ℚ) C w l i 1 with hx
    set y := dividedE (R := ℚ) C w l j 1 with hy
    set d : Module.End ℚ (MvPolynomial (Fin (n + 1)) ℚ) := (pderiv 0).toLinearMap with hd
    refine eq_zero_of_commute_pderiv ?_ fun P => ?_
    · have hdx : adjoint ℚ d x = if w 0 = i then corootOp C l w i else 0 :=
        adjoint_pderiv_dividedE C l w i
      have hdy : adjoint ℚ d y = if w 0 = j then corootOp C l w j else 0 :=
        adjoint_pderiv_dividedE C l w j
      by_cases hi : w 0 = i
      · rw [if_pos hi] at hdx
        rw [if_neg (hi ▸ hij)] at hdy
        set h := corootOp (R := ℚ) C l w i
        have hhx : adjoint ℚ h x = (-2 : ℤ) • x := by
          simpa [C.a_self] using adjoint_corootOp_dividedE C l w i i
        have hhy : adjoint ℚ h y = (b : ℤ) • y := by
          simpa [hb] using adjoint_corootOp_dividedE C l w i j
        have hh : ∀ M : ℕ, adjoint ℚ h ((adjoint ℚ x ^ M) y) =
            ((b : ℤ) - 2 * M) • (adjoint ℚ x ^ M) y := fun M => by
          induction M with
          | zero => simpa using hhy
          | succ M ihM =>
            rw [pow_succ', Module.End.mul_apply, adjoint_jacobi, hhx, ihM, map_zsmul,
              show adjoint ℚ ((-2 : ℤ) • x) = (-2 : ℤ) • adjoint ℚ x by
                refine LinearMap.ext fun a => ?_
                simp only [adjoint_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
                  smul_sub],
              LinearMap.smul_apply, ← add_smul]
            congr 1
            push_cast
            ring
        have key : ∀ M : ℕ, adjoint ℚ d ((adjoint ℚ x ^ (M + 1)) y) =
            ((M + 1 : ℤ) * (b - M)) • (adjoint ℚ x ^ M) y := fun M => by
          induction M with
          | zero =>
            rw [pow_one, adjoint_jacobi, hdx, hdy, map_zero, add_zero, hhy]
            simp
          | succ M ihM =>
            rw [pow_succ', Module.End.mul_apply, adjoint_jacobi, hdx, hh, ihM, map_zsmul,
              ← Module.End.mul_apply (adjoint ℚ x), ← pow_succ', ← add_smul]
            congr 1
            push_cast
            ring
        simpa using key b
      · rw [if_neg hi] at hdx
        have hc : ∀ (M : ℕ) (z : Module.End ℚ (MvPolynomial (Fin (n + 1)) ℚ)),
            adjoint ℚ d ((adjoint ℚ x ^ M) z) = (adjoint ℚ x ^ M) (adjoint ℚ d z) := fun M z => by
          induction M with
          | zero => rfl
          | succ M ihM =>
            rw [pow_succ', Module.End.mul_apply, adjoint_jacobi, hdx, ihM]
            simp [adjoint]
        rw [hc, hdy]
        split_ifs with hj
        · have hxh : adjoint ℚ x (corootOp C l w j) = C.a j i • x := by
            rw [← neg_neg (C.a j i), neg_smul, ← adjoint_corootOp_dividedE C l w j i]
            simp [hx]
          rw [pow_succ, Module.End.mul_apply, hxh]
          rcases b with _ | b
          · simp [(C.a_eq_zero_iff i j).1 (by simpa using hb)]
          · rw [pow_succ, Module.End.mul_apply, map_zsmul]
            simp
        · simp
    · have hdrop : ∀ (k : I) (P : MvPolynomial (Fin (n + 1)) ℚ),
          dropFirst (dividedE C w l k 1 P) = dividedE C (Fin.tail w) l k 1 (dropFirst P) :=
        fun k P => by
          have := dropFirst_dividedE C (Fin.tail w) l (w 0) k 1 P
          rwa [Fin.cons_self_tail] at this
      have : ∀ (M : ℕ) (P : MvPolynomial (Fin (n + 1)) ℚ),
          dropFirst ((adjoint ℚ x ^ M) y P) =
            (adjoint ℚ (dividedE (R := ℚ) C (Fin.tail w) l i 1) ^ M)
              (dividedE C (Fin.tail w) l j 1) (dropFirst P) := fun M => by
        induction M with
        | zero => exact hdrop j
        | succ M ihM =>
          intro P
          simp only [hx] at ihM ⊢
          simp only [pow_succ', Module.End.mul_apply, adjoint_apply, LinearMap.sub_apply,
            map_sub, hdrop, ihM]
      rw [this, ih, LinearMap.zero_apply]

lemma dividedE_eq_smul_pow (w : Fin n → I) (j : I) (p : ℕ) :
    dividedE (R := ℚ) C w l j p = ((p.factorial : ℕ) : ℚ)⁻¹ • dividedE C w l j 1 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h : dividedE (R := ℚ) C w l j 1 * dividedE C w l j p =
        (p + 1) • dividedE C w l j (p + 1) := by
      rw [dividedE_mul_dividedE, add_comm 1 p, Nat.choose_one_right]
    rw [ih, mul_smul_comm, ← pow_succ', ← Nat.cast_smul_eq_nsmul ℚ] at h
    rw [eq_comm, ← smul_right_injective _
      (Nat.cast_ne_zero.2 p.succ_ne_zero : ((p + 1 : ℕ) : ℚ) ≠ 0) |>.eq_iff, ← h, smul_smul,
      Nat.factorial_succ]
    congr 1
    push_cast
    field_simp

lemma isDividedFamily_dividedE_rat (w : Fin n → I) :
    C.IsDividedFamily (fun j p => dividedE (R := ℚ) C w l j p) := by
  let φ := PositiveEnvelopingAlgebra.lift (C := C) (fun k => dividedE (R := ℚ) C w l k 1)
    fun _ _ h => serre_dividedE C l w h
  have h : (fun j p => dividedE (R := ℚ) C w l j p) =
      fun j p => φ (PositiveEnvelopingAlgebra.dividedPower j p) := by
    funext j p
    rw [PositiveEnvelopingAlgebra.dividedPower, map_smul, map_pow,
      PositiveEnvelopingAlgebra.lift_e, dividedE_eq_smul_pow]
  rw [h]
  exact PositiveEnvelopingAlgebra.isDividedFamily_dividedPower.map φ.toRingHom

lemma higherSerre_dividedE_apply {R : Type*} [CommRing R] (w : Fin n → I) (i j : I) (a m : ℕ)
    (P : MvPolynomial (Fin n) R) :
    GeneralizedCartanMatrix.higherSerre (fun k p => dividedE (R := R) C w l k p) i j a m P =
      ∑ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 •
        dividedE C w l i p.1 (dividedE C w l j a (dividedE C w l i p.2 P)) := by
  simp only [GeneralizedCartanMatrix.higherSerre, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply]

lemma map_higherSerre_dividedE {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin n → I) (i j : I) (a m : ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ
        (GeneralizedCartanMatrix.higherSerre (fun k p => dividedE (R := R) C w l k p) i j a m P) =
      GeneralizedCartanMatrix.higherSerre (fun k p => dividedE (R := S) C w l k p) i j a m
        (MvPolynomial.map φ P) := by
  simp only [higherSerre_dividedE_apply, map_sum, map_zsmul, map_dividedE]

/-- The divided powers on Bott–Samelson coordinates satisfy the product rule and the higher Serre
relations, over every ring. -/
theorem isDividedFamily_dividedE {R : Type*} [CommRing R] (w : Fin n → I) :
    C.IsDividedFamily (fun j p => dividedE (R := R) C w l j p) where
  zero j := dividedE_zero C w l j
  mul := dividedE_mul_dividedE C w l
  serre i j hij a m ha hm := by
    refine linearMap_ext_int fun e => ?_
    have h : GeneralizedCartanMatrix.higherSerre (fun k p => dividedE (R := ℤ) C w l k p)
        i j a m (monomial e 1) = 0 := by
      apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [map_higherSerre_dividedE, (isDividedFamily_dividedE_rat C l w).serre hij a m ha hm,
        LinearMap.zero_apply, map_zero]
    rw [← map_higherSerre_dividedE, h, map_zero, LinearMap.zero_apply]

end BottSamelson

end Canon

end
