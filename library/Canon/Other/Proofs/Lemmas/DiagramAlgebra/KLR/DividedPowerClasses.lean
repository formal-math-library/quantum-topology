import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeDecomposition
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Indecomposable
import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Powers of one colour and divided powers

Over a field the projective of `i^(n) i` is the sum of `n + 1` shifts of the projective of
`i^(n + 1)`, so that `[P_(i^n)] = [n]! [P_(i^(n))]` in `K₀(R)`.

## Main statements

* `Canon.KLR.indProduct_dividedPower_single`: `[P_(i^(n))] * [P_i] = [n + 1] [P_(i^(n+1))]`.
* `Canon.KLR.of_seqModule_replicate`: `[P_(i^n)] = [n]! [P_(i^(n))]`.
-/

noncomputable section

namespace Canon.KLR

open scoped TensorProduct

open GradedProjective (ofIdempotent)

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section placement

variable [CommRing k] (P : KLRParameters D k) (i : I)

lemma concatUnit_single_single (m n : ℕ) :
    weightCast P (Finsupp.single_add i m n).symm
      (concatUnit P (Finsupp.single i m) (Finsupp.single i n)) = 1 := by
  rw [← juxtapose_one, ← e_const P (i := i) (m := m), ← e_const P (i := i) (m := n), juxtapose_e,
    weightCast_e, Seq.eq_const ⟨_, _⟩, e_const]

/-- A diagram on the first `m` of `m + n` strands of one colour. -/
def firstStrands (m n : ℕ) :
    KLRAlgebra P (Finsupp.single i m) →ₐ[k] KLRAlgebra P (Finsupp.single i (m + n)) :=
  AlgHom.ofLinearMap
    { toFun := fun a => weightCast P (Finsupp.single_add i m n).symm
        (juxtapose P (Finsupp.single i m) (Finsupp.single i n) (a ⊗ₜ 1))
      map_add' := fun a b => by simp only [TensorProduct.add_tmul, map_add]
      map_smul' := fun c a => by
        simp only [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] }
    (by
      show weightCast P _ (juxtapose P _ _ (1 ⊗ₜ 1)) = 1
      rw [juxtapose_one, concatUnit_single_single])
    fun a b => by
      show weightCast P _ (juxtapose P _ _ ((a * b) ⊗ₜ 1)) =
        weightCast P _ (juxtapose P _ _ (a ⊗ₜ 1)) * weightCast P _ (juxtapose P _ _ (b ⊗ₜ 1))
      rw [← map_mul, ← juxtapose_mul_mul, one_mul]

variable {m n : ℕ}

lemma firstStrands_x {a : ℕ} (ha : a < m) :
    firstStrands P i m n (x P _ a) = x P _ a := by
  show weightCast P _ (juxtapose P _ _ (x P _ a ⊗ₜ 1)) = _
  rw [juxtapose_x_one P (by rwa [size_single]), map_mul, weightCast_x, concatUnit_single_single,
    mul_one]

lemma firstStrands_tau {a : ℕ} (ha : a + 1 < m) :
    firstStrands P i m n (tau P _ a) = tau P _ a := by
  show weightCast P _ (juxtapose P _ _ (tau P _ a ⊗ₜ 1)) = _
  rw [juxtapose_tau_one P (by rwa [size_single]), map_mul, weightCast_tau,
    concatUnit_single_single, mul_one]

lemma firstStrands_longestWord : ∀ j ≤ m,
    firstStrands P i m n (longestWord (tau P (Finsupp.single i m)) j) =
      longestWord (tau P (Finsupp.single i (m + n))) j
  | 0, _ => map_one _
  | j + 1, hj => by
    have hd : ∀ l ≤ j, firstStrands P i m n (descendingWord (tau P (Finsupp.single i m)) l) =
        descendingWord (tau P (Finsupp.single i (m + n))) l := by
      intro l hl
      induction l with
      | zero => exact map_one _
      | succ l ih =>
        rw [descendingWord, descendingWord, map_mul, ih (by omega), firstStrands_tau P i (by omega)]
    rw [longestWord, longestWord, map_mul, firstStrands_longestWord j (by omega), hd j le_rfl]

lemma firstStrands_staircase : ∀ j ≤ m,
    firstStrands P i m n (staircase (x P (Finsupp.single i m)) j) =
      staircase (x P (Finsupp.single i (m + n))) j
  | 0, _ => map_one _
  | j + 1, hj => by
    have hd : ∀ l ≤ j, firstStrands P i m n (initialProduct (x P (Finsupp.single i m)) l) =
        initialProduct (x P (Finsupp.single i (m + n))) l := by
      intro l hl
      induction l with
      | zero => exact map_one _
      | succ l ih =>
        rw [initialProduct, initialProduct, map_mul, ih (by omega), firstStrands_x P i (by omega)]
    rw [staircase, staircase, map_mul, firstStrands_staircase j (by omega), hd j le_rfl]

lemma firstStrands_dividedPowerIdempotent :
    firstStrands P i m n (dividedPowerIdempotent P i m) =
      nilHeckeIdempotent (tau P (Finsupp.single i (m + n))) (x P (Finsupp.single i (m + n))) m := by
  rw [dividedPowerIdempotent, map_mul, firstStrands_longestWord P i m le_rfl,
    firstStrands_staircase P i m le_rfl, nilHeckeIdempotent]

variable (m) in
/-- The module of the divided power `θ_i^(m)`: the image of the divided power idempotent, shifted
by `-(m choose 2) (i · i) / 2`. -/
def shiftedDividedPowerModule : Proj P (Finsupp.single i m) :=
  ofIdempotent (-(D.d i * m.choose 2 : ℤ)) (dividedPowerIdempotent P i m)
    (dividedPowerIdempotent_mem_degreePiece P i m) (dividedPowerIdempotent_mul_self P i m)

lemma of_seqModule_single (m : ℕ) :
    K0.of P (seqModule P [(i, m)]) = K0.of P (shiftedDividedPowerModule P i m) := by
  refine K0.of_eq_of_presentation P (add_zero _) _ _ (Equiv.refl Unit) (fun _ => ?_) fun _ _ => ?_
  · show -(D.d i * m.choose 2 : ℤ) = -((D.d i * m.choose 2 : ℤ) + 0)
    rw [add_zero]
  · exact (juxtapose_one_right P _ _).symm

lemma dividedPowerIdempotent_one : dividedPowerIdempotent P i 1 = 1 := by
  simp [dividedPowerIdempotent, longestWord, descendingWord, staircase, initialProduct]

lemma elementaryWord_mem_degreePiece : ∀ (j s : ℕ),
    elementaryWord (x P (Finsupp.single i m)) j s ∈ degreePiece P _ (D.dot i i * s)
  | j, 0 => by
    rw [Nat.cast_zero, mul_zero]
    cases j <;> exact SetLike.GradedOne.one_mem (A := degreePiece P _)
  | 0, _ + 1 => zero_mem _
  | j + 1, s + 1 => by
    refine add_mem ?_ (elementaryWord_mem_degreePiece j (s + 1))
    rw [show D.dot i i * ((s + 1 : ℕ) : ℤ) = D.dot i i + D.dot i i * (s : ℤ) by push_cast; ring]
    exact SetLike.GradedMul.mul_mem (x_mem_degreePiece_single P j)
      (elementaryWord_mem_degreePiece j s)

lemma nilHeckeIdempotent_mem_degreePiece (j : ℕ) :
    nilHeckeIdempotent (tau P (Finsupp.single i m)) (x P (Finsupp.single i m)) j ∈
      degreePiece P _ 0 := by
  have h := SetLike.GradedMul.mul_mem (longestWord_mem_degreePiece P (i := i) (m := m) j)
    (staircase_mem_degreePiece P j)
  rwa [← add_mul, neg_add_cancel, zero_mul] at h

lemma splitLeft_mem_degreePiece (j r : ℕ) :
    splitLeft (tau P (Finsupp.single i m)) (x P (Finsupp.single i m)) j r ∈
      degreePiece P _ (D.dot i i * r) := by
  have hp : (-x P (Finsupp.single i m) j) ^ r ∈ degreePiece P _ (D.dot i i * r) := by
    induction r with
    | zero => simpa using SetLike.GradedOne.one_mem (A := degreePiece P _)
    | succ r ih =>
      rw [pow_succ, show D.dot i i * ((r + 1 : ℕ) : ℤ) = D.dot i i * (r : ℤ) + D.dot i i by
        push_cast; ring]
      exact SetLike.GradedMul.mul_mem ih (neg_mem (x_mem_degreePiece_single P j))
  have h := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
    (nilHeckeIdempotent_mem_degreePiece P i j) hp) (nilHeckeIdempotent_mem_degreePiece P i (j + 1))
  rwa [zero_add, add_zero] at h

lemma splitRight_mem_degreePiece (j r : ℕ) (hr : r ≤ j) :
    splitRight (tau P (Finsupp.single i m)) (x P (Finsupp.single i m)) j r ∈
      degreePiece P _ (-(D.dot i i * r)) := by
  have h := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
    (longestWord_mem_degreePiece P (i := i) (m := m) (j + 1))
    (elementaryWord_mem_degreePiece P i j (j - r))) (staircase_mem_degreePiece P j))
    (nilHeckeIdempotent_mem_degreePiece P i j)
  refine (?_ : _ = -(D.dot i i * (r : ℤ))) ▸ h
  rw [Finset.sum_range_succ, Nat.cast_sub hr]
  ring

end placement

section field

variable [Field k] (P : KLRParameters D k) (i : I)

open CategoryTheory in
/-- `[P_(i^(n))] * [P_i]` is the sum of the shifts of `[P_(i^(n+1))]` by
`n, n - 2, …, -n` times `d i`. -/
theorem indProduct_dividedPower_single (n : ℕ) :
    indProduct P (K0.of P (seqModule P [(i, n)])) (K0.of P (seqModule P [(i, 1)])) =
      (∑ r ∈ Finset.range (n + 1),
          (LaurentPolynomial.T (D.d i * ((n : ℤ) - 2 * r)) : LaurentPolynomial ℤ)) •
        K0.of P (seqModule P [(i, n + 1)]) := by
  classical
  let ν := Finsupp.single i (n + 1)
  let hN := nilHeckeRelations P (i := i) (m := n + 1)
  let τ := tau P ν
  let y := x P ν
  let X : Proj P ν := ofIdempotent (-(D.d i * n.choose 2 : ℤ)) (nilHeckeIdempotent τ y n)
    (nilHeckeIdempotent_mem_degreePiece P i n) ((hN.mono n.le_succ).isIdempotentElem)
  let Y (r : ℕ) : Proj P ν := ofIdempotent (-(D.d i * n.choose 2 : ℤ) - D.dot i i * r)
    (nilHeckeIdempotent τ y (n + 1)) (nilHeckeIdempotent_mem_degreePiece P i (n + 1))
    hN.isIdempotentElem
  rw [of_seqModule_single, of_seqModule_single, of_seqModule_single, indProduct_of]
  have hX : K0.of P (indObj P (shiftedDividedPowerModule P i n) (shiftedDividedPowerModule P i 1)) =
      K0.of P X := by
    refine K0.of_eq_of_presentation P (Finsupp.single_add i n 1).symm _ _ (Equiv.punitProd _)
      (fun _ => ?_) fun _ _ => ?_
    · show -(D.d i * n.choose 2 : ℤ) = -(D.d i * n.choose 2 : ℤ) + -(D.d i * (1 : ℕ).choose 2 : ℤ)
      simp
    · show nilHeckeIdempotent τ y n = weightCast P _ (juxtapose P _ _
        (dividedPowerIdempotent P i n ⊗ₜ dividedPowerIdempotent P i 1))
      rw [dividedPowerIdempotent_one]
      exact (firstStrands_dividedPowerIdempotent P i).symm
  rw [hX, Finset.sum_smul]
  let u (r : ℕ) : X ⟶ Y r := GradedProjective.homMk (Matrix.of fun _ _ => splitLeft τ y n r)
    (fun _ _ => by
      show _ ∈ degreePiece P ν (-(D.d i * n.choose 2 : ℤ) -
        (-(D.d i * n.choose 2 : ℤ) - D.dot i i * r))
      rw [sub_sub_cancel]
      exact splitLeft_mem_degreePiece P i n r)
    (Matrix.ext fun a b => by
      show ∑ _l : Unit, nilHeckeIdempotent τ y n * splitLeft τ y n r = splitLeft τ y n r
      simp [τ, y, ν, hN.nilHeckeIdempotent_mul_splitLeft])
    (Matrix.ext fun a b => by
      show ∑ _l : Unit, splitLeft τ y n r * nilHeckeIdempotent τ y (n + 1) = splitLeft τ y n r
      simp [τ, y, ν, hN.splitLeft_mul_nilHeckeIdempotent])
  let w (r : ℕ) : Y r ⟶ X :=
    if hr : r ≤ n then GradedProjective.homMk (Matrix.of fun _ _ => splitRight τ y n r)
      (fun _ _ => by
        show _ ∈ degreePiece P ν (-(D.d i * n.choose 2 : ℤ) - D.dot i i * r -
          -(D.d i * n.choose 2 : ℤ))
        rw [show -(D.d i * n.choose 2 : ℤ) - D.dot i i * r - -(D.d i * n.choose 2 : ℤ) =
          -(D.dot i i * r) by ring]
        exact splitRight_mem_degreePiece P i n r hr)
      (Matrix.ext fun a b => by
        show ∑ _l : Unit, nilHeckeIdempotent τ y (n + 1) * splitRight τ y n r = splitRight τ y n r
        simp [τ, y, ν, hN.nilHeckeIdempotent_mul_splitRight])
      (Matrix.ext fun a b => by
        show ∑ _l : Unit, splitRight τ y n r * nilHeckeIdempotent τ y n = splitRight τ y n r
        simp [τ, y, ν, hN.splitRight_mul_nilHeckeIdempotent])
    else 0
  have hsplit : GradedProjective.K0.of X =
      ∑ r ∈ Finset.range (n + 1), GradedProjective.K0.of (Y r) := by
    refine SplitK0.of_eq_sum (Finset.range (n + 1)) u w ?_ ?_ ?_
    · refine GradedProjective.hom_ext (Matrix.ext fun a b => ?_)
      have hs : GradedProjective.matrix (∑ r ∈ Finset.range (n + 1), u r ≫ w r) =
          ∑ r ∈ Finset.range (n + 1), GradedProjective.matrix (u r ≫ w r) :=
        map_sum (AddMonoidHom.mk' (GradedProjective.matrix (X := X) (Y := X))
          GradedProjective.matrix_add) _ _
      rw [hs, Matrix.sum_apply]
      refine (Finset.sum_congr rfl fun r hr => ?_).trans hN.sum_splitLeft_mul_splitRight
      rw [Finset.mem_range] at hr
      simp only [w, dif_pos (show r ≤ n by omega)]
      show ∑ _l : Unit, splitLeft τ y n r * splitRight τ y n r = _
      simp [τ, y, ν]
    · intro r hr
      rw [Finset.mem_range] at hr
      refine GradedProjective.hom_ext (Matrix.ext fun a b => ?_)
      simp only [w, dif_pos (show r ≤ n by omega)]
      show ∑ _l : Unit, splitRight τ y n r * splitLeft τ y n r = nilHeckeIdempotent τ y (n + 1)
      simp [τ, y, ν, hN.splitRight_mul_splitLeft (show r ≤ n by omega) (show r ≤ n by omega)]
    · intro r hr r' hr' hne
      rw [Finset.mem_range] at hr hr'
      refine GradedProjective.hom_ext (Matrix.ext fun a b => ?_)
      simp only [w, dif_pos (show r ≤ n by omega)]
      show ∑ _l : Unit, splitRight τ y n r * splitLeft τ y n r' = 0
      simp [τ, y, ν, hN.splitRight_mul_splitLeft (show r ≤ n by omega) (show r' ≤ n by omega),
        hne]
  rw [K0.of, hsplit, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [K0.of, ← map_smul, GradedProjective.K0.T_smul_of]
  refine congrArg _ (GradedProjective.K0.of_eq_of_iso (GradedProjective.isoOfEquiv
    (X := Y r) (Y := (GradedProjective.shift _).obj (shiftedDividedPowerModule P i (n + 1)))
    (Equiv.refl Unit) (fun _ => ?_) rfl))
  show -(D.d i * (n + 1).choose 2 : ℤ) + D.d i * ((n : ℤ) - 2 * r) =
    -(D.d i * n.choose 2 : ℤ) - D.dot i i * r
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, CartanDatum.dot_self]
  push_cast
  ring

/-- The variable `q ^ d i` as a unit of the Laurent polynomials. -/
def qUnit (d : ℤ) : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T d
  inv := LaurentPolynomial.T (-d)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

lemma qUnit_zpow (d z : ℤ) : ((qUnit d ^ z : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T (d * z) := by
  induction z using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ z ih =>
    rw [zpow_add_one, Units.val_mul, ih, mul_add, mul_one, LaurentPolynomial.T_add]
    rfl
  | pred z ih =>
    rw [zpow_sub_one, Units.val_mul, ih, mul_sub, mul_one, sub_eq_add_neg,
      LaurentPolynomial.T_add]
    rfl

lemma qInt_qUnit (d : ℤ) (n : ℕ) : qInt (qUnit d) ((n + 1 : ℕ) : ℤ) =
    ∑ r ∈ Finset.range (n + 1), (LaurentPolynomial.T (d * ((n : ℤ) - 2 * r))) := by
  rw [qInt_natCast, qNat]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [qUnit_zpow]
  congr 2
  push_cast
  ring

/-- The projective of `n` strands of one colour is `[n]!` times the one of the divided power. -/
theorem of_seqModule_replicate (n : ℕ) :
    K0.of P (seqModule P (List.replicate n (i, 1))) =
      qFactorial (qUnit (D.d i)) n • K0.of P (seqModule P [(i, n)]) := by
  induction n with
  | zero =>
    rw [qFactorial, Finset.range_zero, Finset.prod_empty, one_smul, List.replicate_zero]
    rw [of_seqModule_single]
    refine K0.of_eq_of_presentation P (Finsupp.single_zero i).symm _ _ (Equiv.refl Unit)
      (fun _ => ?_) fun _ _ => ?_
    · show -(D.d i * (0 : ℕ).choose 2 : ℤ) = -0
      simp
    · show dividedPowerIdempotent P i 0 = weightCast P _ 1
      simp [dividedPowerIdempotent, longestWord, staircase]
  | succ n ih =>
    rw [List.replicate_succ', of_seqModule_append, ih, map_smul, LinearMap.smul_apply,
      indProduct_dividedPower_single, smul_smul, qFactorial, qFactorial, Finset.prod_range_succ,
      qInt_qUnit]

end field

end Canon.KLR
