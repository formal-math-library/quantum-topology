import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TensorPower
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspTrace

/-!
# A clasp is a map of modules

A clasp is a turn between two strands, two crossings and a turn again. The turns are maps between
the square and the fourth power of a module and the crossings commute with both operators, so the
clasp commutes with the raising and the lowering operator of the tensor square.

## Main results

* `Canon.WhiteheadDouble.commute_claspMatrix_raise`
* `Canon.WhiteheadDouble.commute_claspMatrix_lower`
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : WeightModule K ι} {c d : Matrix ι ι K}

variable (A M) in
/-- The positive crossing on pairs with the left strand first. -/
def squareCrossing : Matrix (ι × ι) (ι × ι) K :=
  (crossingMatrix A true M).submatrix Prod.swap Prod.swap

/-- The inner turn from two points to four. -/
def innerTurnUp (c : Matrix ι ι K) : Matrix ((ι × ι) × (ι × ι)) (ι × ι) K :=
  of fun w y => if w.1.1 = y.1 ∧ w.2.2 = y.2 then c w.1.2 w.2.1 else 0

/-- The inner turn from four points to two. -/
def innerTurnDown (d : Matrix ι ι K) : Matrix (ι × ι) ((ι × ι) × (ι × ι)) K :=
  of fun x w => if x.1 = w.1.1 ∧ x.2 = w.2.2 then d w.1.2 w.2.1 else 0

/-- The crossing on pairs keeps the weight. -/
theorem preservesWeight_squareCrossing : PreservesWeight (M.tensor A M).wt (squareCrossing A M) :=
  fun {x y} h => by
    rw [squareCrossing, submatrix_apply] at h
    simpa [pairModule, WeightModule.reindex] using wt_eq_of_crossingMatrix_ne_zero h

/-- The crossing on pairs commutes with the lowering operator. -/
theorem commute_squareCrossing_lower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) :
    Commute (squareCrossing A M) (M.tensor A M).lower := by
  have h := congrArg (fun Z : Matrix (ι × ι) (ι × ι) K => Z.submatrix (Equiv.prodComm ι ι)
    (Equiv.prodComm ι ι)) (commute_crossingMatrix_true hA hM).eq
  simp only [← submatrix_mul_equiv _ _ _ (Equiv.prodComm ι ι) _, pairModule, WeightModule.reindex,
    submatrix_submatrix] at h
  simp [Function.comp_def] at h
  exact h

/-- The crossing on pairs commutes with the raising operator. -/
theorem commute_squareCrossing_raise (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) :
    Commute (squareCrossing A M) (M.tensor A M).raise := by
  have h := congrArg (fun Z : Matrix (ι × ι) (ι × ι) K => Z.submatrix (Equiv.prodComm ι ι)
    (Equiv.prodComm ι ι)) (commute_crossingMatrix_raise hA hM).eq
  simp only [← submatrix_mul_equiv _ _ _ (Equiv.prodComm ι ι) _, pairModule, WeightModule.reindex,
    submatrix_submatrix] at h
  simp [Function.comp_def] at h
  exact h

/-- The clasp as inner turns round two crossings. -/
theorem claspMatrix_eq : claspMatrix A true M c d =
    innerTurnDown d * (squareCrossing A M ⊗ₖ squareCrossing A M) * innerTurnUp c := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [claspMatrix, of_apply, Matrix.mul_apply, innerTurnDown, innerTurnUp, squareCrossing,
    kroneckerMap_apply, submatrix_apply, Prod.swap_prod_mk, Fintype.sum_prod_type, ite_mul,
    zero_mul, mul_ite, mul_zero, ite_and]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun p' _ =>
    sum_congr rfl fun q' _ => ?_
  ring

/-- The turns are inverse in the other order too. -/
theorem IsTurnPair.mul_eq_one' (h : IsTurnPair A M c d) : d * c = 1 :=
  mul_eq_one_comm.1 h.mul_eq_one

/-- The raising operator carried round the turn above. -/
theorem IsTurnPair.mul_raise_transpose (h : IsTurnPair A M c d) :
    c * M.raiseᵀ = -(M.weightPow A 2 * M.raise * c) := by
  rw [← Matrix.mul_one (c * M.raiseᵀ), ← h.mul_eq_one', ← Matrix.mul_assoc, h.raise_turn,
    Matrix.neg_mul]

/-- The lowering operator carried round the turn above. -/
theorem IsTurnPair.mul_lower_transpose (h : IsTurnPair A M c d) :
    c * M.lowerᵀ = -(M.lower * M.weightPow A (-2) * c) := by
  rw [← Matrix.mul_one (c * M.lowerᵀ), ← h.mul_eq_one', ← Matrix.mul_assoc, h.lower_turn,
    Matrix.neg_mul]

/-- The raising operator carried round the turn below. -/
theorem IsTurnPair.raise_transpose_mul (h : IsTurnPair A M c d) :
    M.raiseᵀ * d = -(d * (M.weightPow A 2 * M.raise)) := by
  rw [← Matrix.mul_neg, ← h.raise_turn]
  simp only [← Matrix.mul_assoc, h.mul_eq_one', Matrix.one_mul]

/-- The lowering operator carried round the turn below. -/
theorem IsTurnPair.lower_transpose_mul (h : IsTurnPair A M c d) :
    M.lowerᵀ * d = -(d * (M.lower * M.weightPow A (-2))) := by
  rw [← Matrix.mul_neg, ← h.lower_turn]
  simp only [← Matrix.mul_assoc, h.mul_eq_one', Matrix.one_mul]

/-- The inner turn above carries the raising operator. -/
theorem raise_mul_innerTurnUp (h : IsTurnPair A M c d) :
    ((M.tensor A M).tensor A (M.tensor A M)).raise * innerTurnUp c =
      innerTurnUp c * (M.tensor A M).raise := by
  ext ⟨⟨x₁, p⟩, q, x₂⟩ ⟨y₁, y₂⟩
  have e := congrFun₂ h.mul_raise_transpose p q
  simp only [Matrix.neg_apply, weightPow, Matrix.mul_assoc, diagonal_mul] at e
  simp only [Matrix.mul_apply, transpose_apply] at e
  rw [sum_congr rfl fun j _ => mul_comm (c p j) (M.raise q j)] at e
  have hab : ((A ^ (-2 * M.wt x₁ + -2 * M.wt p) : Kˣ) : K) * ((A ^ (2 * M.wt p) : Kˣ) : K) =
      ((A ^ (-2 * M.wt x₁) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  have hlast : ((A ^ (-2 * M.wt x₁ + -2 * M.wt p) : Kˣ) : K) * ((A ^ (-2 * M.wt q) : Kˣ) : K) *
      c p q = ((A ^ (-2 * M.wt x₁) : Kˣ) : K) * c p q := by
    by_cases h0 : c p q = 0
    · simp [h0]
    · rw [← Units.val_mul, ← zpow_add, show -2 * M.wt x₁ + -2 * M.wt p + -2 * M.wt q =
        -2 * M.wt x₁ by linarith [h.wt_above p q h0]]
  simp only [tensor, weightPow, innerTurnUp, Matrix.mul_apply, Matrix.add_apply, of_apply,
    kroneckerMap_apply, diagonal_apply, one_apply, Fintype.sum_prod_type, add_mul, mul_add,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Prod.mk.injEq, ite_and,
    sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
  simp only [mul_assoc, ← mul_sum, e]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂
  · subst h₁ h₂
    simp only [if_true]
    linear_combination (-(∑ j, M.raise p j * c j q)) * hab + M.raise x₂ x₂ * hlast
  · subst h₁
    simp only [h₂, if_true, if_false]
    linear_combination M.raise x₂ y₂ * hlast
  · simp only [h₁, h₂, if_true, if_false]
    ring
  · simp [h₁, h₂]

/-- The inner turn above carries the lowering operator. -/
theorem lower_mul_innerTurnUp (h : IsTurnPair A M c d) :
    ((M.tensor A M).tensor A (M.tensor A M)).lower * innerTurnUp c =
      innerTurnUp c * (M.tensor A M).lower := by
  ext ⟨⟨x₁, p⟩, q, x₂⟩ ⟨y₁, y₂⟩
  have e := congrFun₂ h.mul_lower_transpose p q
  rw [weightPow, Matrix.mul_assoc, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [diagonal_mul, transpose_apply] at e
  rw [sum_congr rfl fun j _ => mul_comm (c p j) (M.lower q j)] at e
  have hcommon : ∑ j, M.lower p j * (((A ^ (-2 * M.wt j) : Kˣ) : K) * c j q) =
      ((A ^ (2 * M.wt q) : Kˣ) : K) * ∑ j, M.lower p j * c j q := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h0 : c j q = 0
    · simp [h0]
    · rw [show -2 * M.wt j = 2 * M.wt q by linarith [h.wt_above j q h0]]
      ring
  rw [hcommon] at e
  have hab : ((A ^ (2 * (M.wt q + M.wt x₂)) : Kˣ) : K) =
      ((A ^ (2 * M.wt q) : Kˣ) : K) * ((A ^ (2 * M.wt x₂) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add, mul_add]
  have hlast : ((A ^ (2 * M.wt p) : Kˣ) : K) * ((A ^ (2 * M.wt q) : Kˣ) : K) * c p q = c p q := by
    by_cases h0 : c p q = 0
    · simp [h0]
    · rw [← Units.val_mul, ← zpow_add, ← mul_add, h.wt_above p q h0]
      simp
  simp only [tensor, weightPow, innerTurnUp, Matrix.mul_apply, Matrix.add_apply, of_apply,
    kroneckerMap_apply, diagonal_apply, one_apply, Fintype.sum_prod_type, add_mul, mul_add,
    ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Prod.mk.injEq, ite_and,
    sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
  simp only [mul_add] at hab
  simp only [hab, mul_assoc]
  have hsum : ∀ (a : K) (f g : ι → K), ∑ x, f x * (a * g x) = a * ∑ x, f x * g x := fun a f g => by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  simp only [hsum, e]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp only [h₁, h₂, if_true, if_false]
  · linear_combination ((A ^ (2 * M.wt y₂) : Kˣ) : K) * M.lower y₁ y₁ * hlast
  · ring
  · linear_combination ((A ^ (2 * M.wt y₂) : Kˣ) : K) * M.lower x₁ y₁ * hlast
  · ring

/-- The inner turn below carries the raising operator. -/
theorem innerTurnDown_mul_raise (h : IsTurnPair A M c d) :
    innerTurnDown d * ((M.tensor A M).tensor A (M.tensor A M)).raise =
      (M.tensor A M).raise * innerTurnDown d := by
  ext ⟨x₁, x₂⟩ ⟨⟨y₁, p⟩, q, y₂⟩
  have e := congrFun₂ h.raise_transpose_mul p q
  rw [weightPow, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [diagonal_mul, transpose_apply] at e
  simp only [tensor, weightPow, innerTurnDown, Matrix.mul_apply, Matrix.add_apply, of_apply,
    kroneckerMap_apply, diagonal_apply, one_apply, Fintype.sum_prod_type, add_mul, mul_add,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, ite_and,
    sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
  have hlast : ((A ^ (-2 * M.wt y₁ + -2 * M.wt p) : Kˣ) : K) * ((A ^ (-2 * M.wt q) : Kˣ) : K) *
      d p q = ((A ^ (-2 * M.wt y₁) : Kˣ) : K) * d p q := by
    by_cases h0 : d p q = 0
    · simp [h0]
    · rw [← Units.val_mul, ← zpow_add, show -2 * M.wt y₁ + -2 * M.wt p + -2 * M.wt q =
        -2 * M.wt y₁ by linarith [h.wt_below p q h0]]
  have h2 : ∑ x, d x q * (((A ^ (-2 * M.wt y₁) : Kˣ) : K) * M.raise x p) =
      ((A ^ (-2 * M.wt y₁) : Kˣ) : K) * ∑ x, M.raise x p * d x q := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h3 : ∑ x, d p x * (((A ^ (-2 * M.wt y₁ + -2 * M.wt p) : Kˣ) : K) * M.raise x q) =
      ((A ^ (-2 * M.wt y₁) : Kˣ) : K) *
        ∑ x, d p x * (((A ^ (2 * M.wt x) : Kˣ) : K) * M.raise x q) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h0 : d p x = 0
    · simp [h0]
    · rw [show -2 * M.wt y₁ + -2 * M.wt p = -2 * M.wt y₁ + 2 * M.wt x by
        linarith [h.wt_below p x h0], zpow_add, Units.val_mul]
      ring
  rw [h2, h3, e]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp only [h₁, h₂, if_true, if_false]
  · linear_combination M.raise y₂ y₂ * hlast
  · linear_combination M.raise x₂ y₂ * hlast
  · ring
  · ring

/-- The inner turn below carries the lowering operator. -/
theorem innerTurnDown_mul_lower (h : IsTurnPair A M c d) :
    innerTurnDown d * ((M.tensor A M).tensor A (M.tensor A M)).lower =
      (M.tensor A M).lower * innerTurnDown d := by
  ext ⟨x₁, x₂⟩ ⟨⟨y₁, p⟩, q, y₂⟩
  have e := congrFun₂ h.lower_transpose_mul p q
  rw [weightPow, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [mul_diagonal, transpose_apply] at e
  simp only [tensor, weightPow, innerTurnDown, Matrix.mul_apply, Matrix.add_apply, of_apply,
    kroneckerMap_apply, diagonal_apply, one_apply, Fintype.sum_prod_type, add_mul, mul_add,
    ite_mul, zero_mul, one_mul, mul_ite, mul_zero, ite_and,
    sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
  have hlast : ((A ^ (2 * M.wt p) : Kˣ) : K) * ((A ^ (2 * M.wt q + 2 * M.wt y₂) : Kˣ) : K) *
      d p q = ((A ^ (2 * M.wt y₂) : Kˣ) : K) * d p q := by
    by_cases h0 : d p q = 0
    · simp [h0]
    · rw [← Units.val_mul, ← zpow_add, show 2 * M.wt p + (2 * M.wt q + 2 * M.wt y₂) =
        2 * M.wt y₂ by linarith [h.wt_below p q h0]]
  have h2 : ∑ x, d x q * (M.lower x p * ((A ^ (2 * M.wt q + 2 * M.wt y₂) : Kˣ) : K)) =
      ((A ^ (2 * M.wt q + 2 * M.wt y₂) : Kˣ) : K) * ∑ x, M.lower x p * d x q := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h3 : ∑ x, d p x * (M.lower x q * ((A ^ (2 * M.wt y₂) : Kˣ) : K)) =
      ((A ^ (2 * M.wt q + 2 * M.wt y₂) : Kˣ) : K) *
        ∑ x, d p x * (M.lower x q * ((A ^ (-2 * M.wt q) : Kˣ) : K)) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show 2 * M.wt y₂ = (2 * M.wt q + 2 * M.wt y₂) + -2 * M.wt q by ring, zpow_add,
      Units.val_mul]
    ring_nf
  rw [h2, h3, e]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp only [h₁, h₂, if_true, if_false]
  · linear_combination M.lower y₁ y₁ * hlast
  · ring
  · linear_combination M.lower x₁ y₁ * hlast
  · ring

/-- A clasp keeps the weight of the tensor square. -/
theorem preservesWeight_claspMatrix (h : IsTurnPair A M c d) :
    PreservesWeight (M.tensor A M).wt (claspMatrix A true M c d) := by
  intro x y hxy
  simp only [claspMatrix, of_apply] at hxy
  obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨p', -, hp'⟩ := exists_ne_zero_of_sum_ne_zero hq
  obtain ⟨q', -, hne⟩ := exists_ne_zero_of_sum_ne_zero hp'
  have h1 := h.wt_above p q (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have h2 := h.wt_below p' q' (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have h3 := wt_eq_of_crossingMatrix_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
  have h4 := wt_eq_of_crossingMatrix_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
  simp [pairModule, WeightModule.reindex, tensor] at h3 h4 ⊢
  linarith

/-- A clasp commutes with the raising operator of the tensor square. -/
theorem commute_claspMatrix_raise (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) (h : IsTurnPair A M c d) :
    Commute (claspMatrix A true M c d) (M.tensor A M).raise := by
  have hX : Commute (squareCrossing A M ⊗ₖ squareCrossing A M)
      ((M.tensor A M).tensor A (M.tensor A M)).raise := by
    change _ * ((M.tensor A M).raise ⊗ₖ 1 + (M.tensor A M).weightPow A (-2) ⊗ₖ
        (M.tensor A M).raise) = ((M.tensor A M).raise ⊗ₖ 1 + (M.tensor A M).weightPow A (-2) ⊗ₖ
        (M.tensor A M).raise) * _
    simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul,
      (commute_squareCrossing_raise hA hM).eq,
      (commute_weightPow preservesWeight_squareCrossing _).eq]
  rw [Commute, SemiconjBy, claspMatrix_eq, Matrix.mul_assoc, ← raise_mul_innerTurnUp h,
      ← Matrix.mul_assoc,
    Matrix.mul_assoc (innerTurnDown d), hX.eq, ← Matrix.mul_assoc, innerTurnDown_mul_raise h]
  simp only [Matrix.mul_assoc]

/-- A clasp commutes with the lowering operator of the tensor square. -/
theorem commute_claspMatrix_lower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) (h : IsTurnPair A M c d) :
    Commute (claspMatrix A true M c d) (M.tensor A M).lower := by
  have hX : Commute (squareCrossing A M ⊗ₖ squareCrossing A M)
      ((M.tensor A M).tensor A (M.tensor A M)).lower := by
    change _ * ((M.tensor A M).lower ⊗ₖ (M.tensor A M).weightPow A 2 + 1 ⊗ₖ
        (M.tensor A M).lower) = ((M.tensor A M).lower ⊗ₖ (M.tensor A M).weightPow A 2 + 1 ⊗ₖ
        (M.tensor A M).lower) * _
    simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul,
      (commute_squareCrossing_lower hA hM).eq,
      (commute_weightPow preservesWeight_squareCrossing _).eq]
  rw [Commute, SemiconjBy, claspMatrix_eq, Matrix.mul_assoc, ← lower_mul_innerTurnUp h,
      ← Matrix.mul_assoc,
    Matrix.mul_assoc (innerTurnDown d), hX.eq, ← Matrix.mul_assoc, innerTurnDown_mul_lower h]
  simp only [Matrix.mul_assoc]

end Canon.WhiteheadDouble

end
