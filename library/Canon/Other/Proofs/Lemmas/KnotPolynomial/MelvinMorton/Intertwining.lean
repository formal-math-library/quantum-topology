import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Braiding

/-!
# The braiding intertwines the lowering operators

When the commutator of the raising and the lowering operator is the difference of the two powers
of the weight operator, divided by `A² - A⁻²`, the R-matrix carries the lowering operator of a
tensor product to that of the opposite product. Hence the matrix of a crossing of two equally
coloured strands commutes with the lowering operator of the square, and so does a transposed one.

## Main results

* `Canon.QHolonomicity.WeightModule.hasCommutatorRelation_irreducible`
* `Canon.QHolonomicity.WeightModule.commute_crossingMatrix_lower`
-/

open Matrix
open scoped Kronecker

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] {A : Kˣ}

/-- When `A` is not a root of unity, `A ^ 2 - A ^ (-2)` is nonzero. -/
theorem sq_sub_inv_sq_ne_zero (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) :
    (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0 := by
  intro h
  refine hA 4 (by omega) ?_
  rw [sub_eq_zero] at h
  calc (A : K) ^ 4 = (A : K) ^ 2 * (A : K) ^ 2 := by ring
    _ = (A : K) ^ 2 * ((A⁻¹ : Kˣ) : K) ^ 2 := by rw [← h]
    _ = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]

/-- The ratio of two braiding coefficients in a row. -/
theorem braidingCoeff_succ_mul_sum (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (k : ℕ) :
    braidingCoeff A (k + 1) * ∑ i ∈ Finset.range (k + 1), (((A⁻¹ : Kˣ) : K) ^ 4) ^ i =
      ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * braidingCoeff A k := by
  refine mul_left_cancel₀ (sub_ne_zero.2 (inv_pow_ne_one hA (by omega : 4 ≠ 0)).symm) ?_
  calc (1 - ((A⁻¹ : Kˣ) : K) ^ 4) * (braidingCoeff A (k + 1) *
        ∑ i ∈ Finset.range (k + 1), (((A⁻¹ : Kˣ) : K) ^ 4) ^ i)
      = braidingCoeff A (k + 1) * (1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1)) := by
        rw [← mul_neg_geom_sum (((A⁻¹ : Kˣ) : K) ^ 4) (k + 1), mul_left_comm]
    _ = ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2 * braidingCoeff A k := by
        rw [mul_comm, braidingCoeff_succ hA]
    _ = _ := by
        rw [Units.val_inv_eq_inv_val]
        field_simp [A.ne_zero]

namespace WeightModule

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (A) in
/-- The relation `[E, F] = [wt]` of quantum `sl₂`, cleared of its denominator. -/
def HasCommutatorRelation (M : WeightModule K ι) : Prop :=
  ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) • (M.raise * M.lower - M.lower * M.raise) =
    M.weightPow A 2 - M.weightPow A (-2)

/-- The dual module satisfies the commutator relation at `A⁻¹`. -/
theorem HasCommutatorRelation.dual {M : WeightModule K ι} (h : M.HasCommutatorRelation A) :
    M.dual.HasCommutatorRelation A⁻¹ := by
  have hw : ∀ k : ℤ, M.dual.weightPow A⁻¹ k = M.weightPow A k := fun k => by
    simp [weightPow, WeightModule.dual]
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, weightPow,
    diagonal_transpose] at ht
  rw [HasCommutatorRelation, hw, hw, weightPow, weightPow, ← ht]
  simp only [WeightModule.dual, inv_inv]
  module

/-- The irreducible modules satisfy the commutator relation. -/
theorem hasCommutatorRelation_irreducible (A : Kˣ) (n : ℕ) :
    (irreducible A n).HasCommutatorRelation A := by
  have key : ∀ a b : ℕ, ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) *
      (qNat (A ^ 2) (a + 1) * qNat (A ^ 2) b - qNat (A ^ 2) a * qNat (A ^ 2) (b + 1)) =
      (((A ^ 2) ^ ((b : ℤ) - a) : Kˣ) : K) - (((A ^ 2) ^ ((a : ℤ) - b) : Kˣ) : K) := by
    intro a b
    have hq : (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 =
        ((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) := by
      rw [← inv_pow]; push_cast; ring
    have e : ∀ x y : ℤ, (((A ^ 2) ^ (x + y) : Kˣ) : K) =
        (((A ^ 2) ^ x : Kˣ) : K) * (((A ^ 2) ^ y : Kˣ) : K) := fun x y => by
      rw [zpow_add, Units.val_mul]
    have ha := sub_inv_mul_qNat (A ^ 2) a
    have hb := sub_inv_mul_qNat (A ^ 2) b
    rw [qNat_add, qNat_add, qNat_one, hq, sub_eq_add_neg (b : ℤ), sub_eq_add_neg (a : ℤ), e, e]
    simp only [Nat.cast_one, zpow_one, mul_one]
    linear_combination (((A ^ 2) ^ (-(a : ℤ)) : Kˣ) : K) * hb -
      (((A ^ 2) ^ (-(b : ℤ)) : Kˣ) : K) * ha
  rw [HasCommutatorRelation]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.sub_apply, weightPow, weightPow]
  have h1 : ((irreducible A n).raise * (irreducible A n).lower) i j =
      if i = j then qNat (A ^ 2) (j + 1) * qNat (A ^ 2) (n - (j + 1)) else 0 := by
    rw [Matrix.mul_apply]
    simp only [irreducible, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : (j : ℕ) + 1 < n
    · rw [Finset.sum_eq_single (⟨j + 1, hj⟩ : Fin n)]
      · by_cases hij : i = j
        · simp [hij]
        · simp [hij, Fin.val_ne_iff.2 hij]
      · exact fun x _ hx => if_neg fun h => hx (Fin.ext h)
      · simp
    · rw [Finset.sum_eq_zero fun x _ => if_neg (by omega), show n - (j + 1) = 0 by omega]
      simp [qNat_zero]
  have h2 : ((irreducible A n).lower * (irreducible A n).raise) i j =
      if i = j then qNat (A ^ 2) j * qNat (A ^ 2) (n - j) else 0 := by
    rw [Matrix.mul_apply]
    simp only [irreducible, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases hj : 0 < (j : ℕ)
    · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
      · by_cases hij : i = j
        · rw [if_pos hij, if_pos, if_pos] <;> first | omega | (subst hij; simp; omega)
        · rw [if_neg hij, if_neg]
          have := Fin.val_ne_iff.2 hij
          simp only
          omega
      · intro x _ hx
        have := Fin.val_ne_iff.2 hx
        simp only at this
        split_ifs <;> first | rfl | omega
      · simp
    · rw [Finset.sum_eq_zero fun x _ => by rw [if_neg (show ¬(x : ℕ) + 1 = j by omega)]; simp,
        show (j : ℕ) = 0 by omega]
      simp [qNat_zero]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, show n - i = n - (i + 1) + 1 by omega, key,
      diagonal_apply_eq, diagonal_apply_eq, ← zpow_natCast A 2, ← zpow_mul, ← zpow_mul]
    simp only [irreducible]
    push_cast [Nat.cast_sub (show (i : ℕ) + 1 ≤ n by omega)]
    ring_nf
  · simp [hij]

/-- The commutator of a power of the raising operator with the lowering operator. -/
theorem commutator_raise_pow {M : WeightModule K ι} (h : M.HasCommutatorRelation A) :
    ∀ k : ℕ, ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) •
        (M.raise ^ (k + 1) * M.lower - M.lower * M.raise ^ (k + 1)) =
      (∑ i ∈ Finset.range (k + 1), (((A⁻¹ : Kˣ) : K) ^ 4) ^ i) •
        (M.weightPow A 2 * M.raise ^ k - M.raise ^ k * M.weightPow A (-2))
  | 0 => by simpa [HasCommutatorRelation] using h
  | k + 1 => by
    set x := ((A⁻¹ : Kˣ) : K) ^ 4 with hx
    have hX : M.weightPow A (-2) * M.raise = x • (M.raise * M.weightPow A (-2)) := by
      rw [weightPow_mul_raise, hx, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast,
        ← zpow_neg]
      norm_num
    have hY : M.raise * M.weightPow A 2 = x • (M.weightPow A 2 * M.raise) := by
      rw [weightPow_mul_raise, smul_smul, hx, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_pow,
        ← zpow_natCast, ← zpow_neg, ← zpow_add]
      norm_num
    have hYk : ∀ m : ℕ, M.raise ^ m * M.weightPow A 2 =
        x ^ m • (M.weightPow A 2 * M.raise ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hY, smul_mul_assoc, smul_smul,
          mul_assoc, pow_succ x]
    have hsplit : M.raise ^ (k + 2) * M.lower - M.lower * M.raise ^ (k + 2) =
        M.raise ^ (k + 1) * (M.raise * M.lower - M.lower * M.raise) +
          (M.raise ^ (k + 1) * M.lower - M.lower * M.raise ^ (k + 1)) * M.raise := by
      rw [mul_sub, sub_mul, pow_succ _ (k + 1)]
      noncomm_ring
    rw [hsplit, smul_add, ← mul_smul_comm, ← smul_mul_assoc, show ((A : K) ^ 2 - _) •
      (M.raise * M.lower - M.lower * M.raise) = _ from h, commutator_raise_pow h k, mul_sub, hYk,
      smul_mul_assoc, sub_mul, mul_assoc (M.weightPow A 2), ← pow_succ,
      mul_assoc (M.raise ^ k), hX, mul_smul_comm, ← mul_assoc, ← pow_succ, smul_sub, smul_smul,
      smul_sub]
    have e1 : ∑ i ∈ Finset.range (k + 2), x ^ i =
        x ^ (k + 1) + ∑ i ∈ Finset.range (k + 1), x ^ i := by
      rw [Finset.sum_range_succ, add_comm]
    have e2 : ∑ i ∈ Finset.range (k + 2), x ^ i =
        1 + (∑ i ∈ Finset.range (k + 1), x ^ i) * x := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => pow_succ x i)
    nth_rw 1 [e1]
    rw [e2, add_smul, add_smul, one_smul]
    abel

variable (A) in
/-- The R-matrix as a matrix from the incoming to the outgoing pair, upper strand first. -/
def rMatrixMap (M : WeightModule K ι) (N : WeightModule K κ) : Matrix (ι × κ) (ι × κ) K :=
  of fun x y => rMatrix A M N y.1 y.2 x.1 x.2

/-- The R-matrix keeps the total weight. -/
theorem wt_eq_of_rMatrix_ne_zero {M : WeightModule K ι} {N : WeightModule K κ} {u u' : ι}
    {l l' : κ} (h : rMatrix A M N u l u' l' ≠ 0) : M.wt u' + N.wt l' = M.wt u + N.wt l := by
  rw [rMatrix] at h
  have h1 := M.wt_raise_pow _ _ _
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  have h2 := N.wt_lower_pow _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  omega

/-- The R-matrix carries the coproduct of the lowering operator to the opposite one. -/
theorem rMatrixMap_mul_lower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι}
    (hM : M.HasCommutatorRelation A) (N : WeightModule K κ) :
    rMatrixMap A M N * (M.tensor A N).lower =
      (N.tensor A M).lower.submatrix Prod.swap Prod.swap * rMatrixMap A M N := by
  refine Matrix.ext fun ⟨u', l'⟩ ⟨u, l⟩ => ?_
  set k := ((N.wt l - N.wt l') / 2).toNat with hk
  set j := ((N.wt l - 2 - N.wt l') / 2).toNat with hj
  set d := ((A ^ (M.wt u * N.wt l) : Kˣ) : K)
  have h1 : ∑ x, rMatrix A M N x l u' l' * (M.lower x u * ((A ^ (2 * N.wt l) : Kˣ) : K)) =
      braidingCoeff A k * (N.lower ^ k) l' l * d * (M.raise ^ k * M.lower) u' u := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : M.lower x u = 0
    · simp [hx]
    rw [rMatrix_eq_lower A M N x u' l l' hk, M.wt_lower x u hx, show (M.wt u - 2) * N.wt l =
      M.wt u * N.wt l + -(2 * N.wt l) by ring, zpow_add, zpow_neg, Units.val_mul]
    rw [Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    simp only [d]
  have h2 : ∑ y, rMatrix A M N u y u' l' * N.lower y l =
      braidingCoeff A j * (N.lower ^ (j + 1)) l' l * d *
        ((M.raise ^ j) u' u * ((A ^ (-2 * M.wt u) : Kˣ) : K)) := by
    rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : N.lower y l = 0
    · simp [hy]
    rw [rMatrix_eq_lower A M N u u' y l' (k := j) (by rw [N.wt_lower y l hy]), N.wt_lower y l hy,
      show M.wt u * (N.wt l - 2) = M.wt u * N.wt l + -2 * M.wt u by ring, zpow_add, Units.val_mul]
    ring
  have h3 : ∑ x, M.lower u' x * rMatrix A M N u l x l' =
      braidingCoeff A k * (N.lower ^ k) l' l * d * (M.lower * M.raise ^ k) u' u := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rMatrix_eq_lower A M N u x l l' hk]
    ring
  have h4 : ∑ y, ((A ^ (2 * M.wt u') : Kˣ) : K) * N.lower l' y * rMatrix A M N u l u' y =
      braidingCoeff A j * (N.lower ^ (j + 1)) l' l * d *
        (((A ^ (2 * M.wt u') : Kˣ) : K) * (M.raise ^ j) u' u) := by
    rw [pow_succ', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : N.lower l' y = 0
    · simp [hy]
    rw [rMatrix_eq_lower A M N u u' l y (k := j) (by rw [hj, N.wt_lower l' y hy]; congr 2; ring)]
    ring
  have hl : (rMatrixMap A M N * (M.tensor A N).lower) (u', l') (u, l) =
      ∑ x, rMatrix A M N x l u' l' * (M.lower x u * ((A ^ (2 * N.wt l) : Kˣ) : K)) +
        ∑ y, rMatrix A M N u y u' l' * N.lower y l := by
    simp only [Matrix.mul_apply, rMatrixMap, tensor, weightPow, Matrix.of_apply, Matrix.add_apply,
      kroneckerMap_apply, diagonal_apply, one_apply, Fintype.sum_prod_type, mul_add,
      Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, one_mul]
    congr 1
    · simp
    · rw [Finset.sum_comm]; simp
  have hr : ((N.tensor A M).lower.submatrix Prod.swap Prod.swap * rMatrixMap A M N) (u', l')
      (u, l) =
      ∑ x, M.lower u' x * rMatrix A M N u l x l' +
        ∑ y, ((A ^ (2 * M.wt u') : Kˣ) : K) * N.lower l' y * rMatrix A M N u l u' y := by
    simp only [Matrix.mul_apply, rMatrixMap, tensor, weightPow, Matrix.of_apply, Matrix.add_apply,
      Matrix.submatrix_apply, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap,
      kroneckerMap_apply, diagonal_apply, one_apply, Fintype.sum_prod_type, add_mul,
      Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, one_mul]
    rw [add_comm]
    congr 1
    · simp
    · rw [Finset.sum_comm]; simp [mul_comm (N.lower _ _)]
  rw [hl, hr, h1, h2, h3, h4]
  by_cases hlw : (N.lower ^ (j + 1)) l' l = 0
  · simp only [hlw, mul_zero, zero_mul, add_zero]
    by_cases hkw : (N.lower ^ k) l' l = 0
    · simp [hkw]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    rw [show k = j + 1 by omega] at hkw
    exact absurd hlw hkw
  have := N.wt_lower_pow (j + 1) l' l hlw
  rw [show k = j + 1 by omega]
  have hc : braidingCoeff A (j + 1) •
      (M.raise ^ (j + 1) * M.lower - M.lower * M.raise ^ (j + 1)) =
      braidingCoeff A j • (M.weightPow A 2 * M.raise ^ j - M.raise ^ j * M.weightPow A (-2)) := by
    refine smul_right_injective _ (sq_sub_inv_sq_ne_zero hA) ?_
    simp only
    rw [smul_comm, commutator_raise_pow hM, smul_smul, braidingCoeff_succ_mul_sum hA, ← smul_smul]
  have he := congrFun₂ hc u' u
  simp only [Matrix.smul_apply, Matrix.sub_apply, weightPow, diagonal_mul, mul_diagonal,
    smul_eq_mul] at he
  linear_combination (N.lower ^ (j + 1)) l' l * d * he

variable (A) in
/-- The tensor square on pairs of positions: the second position is the left factor. -/
def pairModule (M : WeightModule K ι) : WeightModule K (ι × ι) :=
  (M.tensor A M).reindex (Equiv.prodComm ι ι)

variable (A) in
/-- The matrix of a crossing of two equally coloured strands, from the incoming pair to the
outgoing one, the right strand first. The upper strand comes from the left exactly at a positive
crossing. -/
def crossingMatrix (pos : Bool) (M : WeightModule K ι) : Matrix (ι × ι) (ι × ι) K :=
  of fun x y =>
    if pos then braiding A pos M M y.2 y.1 x.1 x.2 else braiding A pos M M y.1 y.2 x.2 x.1

/-- A negative crossing is the transpose of a positive one on the dual modules at `A⁻¹`. -/
theorem crossingMatrix_false (A : Kˣ) (M : WeightModule K ι) :
    crossingMatrix A false M = (crossingMatrix A⁻¹ true M.dual)ᵀ := by
  ext x y
  simp [crossingMatrix, braiding]

/-- A crossing keeps the weight of the tensor square. -/
theorem wt_eq_of_crossingMatrix_ne_zero {pos : Bool} {M : WeightModule K ι} {x y : ι × ι}
    (h : crossingMatrix A pos M x y ≠ 0) : (M.pairModule A).wt x = (M.pairModule A).wt y := by
  cases pos <;>
    simp only [crossingMatrix, braiding, Matrix.of_apply, if_true, Bool.false_eq_true, if_false]
      at h <;>
    have := wt_eq_of_rMatrix_ne_zero h <;>
    simp only [pairModule, reindex, tensor, WeightModule.dual, Function.comp_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at this ⊢ <;>
    omega

/-- A positive crossing commutes with the lowering operator of the tensor square. -/
theorem commute_crossingMatrix_true (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) :
    Commute (crossingMatrix A true M) (M.pairModule A).lower := by
  refine Matrix.ext fun x y => ?_
  have h := congrFun₂ (rMatrixMap_mul_lower hA hM M) x y.swap
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [pairModule, reindex, rMatrixMap, crossingMatrix, braiding, if_true, Matrix.of_apply,
    Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap] at h ⊢
  exact (Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun z => by simp).trans h

/-- The crossing matrices commute with the lowering operator of the tensor square. -/
theorem commute_crossingMatrix_lower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) :
    Commute (crossingMatrix A pos M) (M.pairModule A).lower := by
  cases pos
  · have h := (commute_crossingMatrix_true (forall_inv_pow_ne_one hA) hM.dual).eq
    rw [pairModule, ← dual_tensor] at h
    rw [Commute, SemiconjBy, crossingMatrix_false]
    have h' := congrArg Matrix.transpose h
    simp only [pairModule, reindex, WeightModule.dual, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_submatrix] at h' ⊢
    exact h'.symm
  · exact commute_crossingMatrix_true hA hM

end WeightModule

end Canon.QHolonomicity
