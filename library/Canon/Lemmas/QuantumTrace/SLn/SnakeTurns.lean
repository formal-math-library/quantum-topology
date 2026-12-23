/-
Relations between the snake matrices of the turns in one triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerMatrix
import Canon.Lemmas.QuantumTrace.SLn.SnakeCorner

/-!
# The turns in one triangle

Let `L a` and `R a` be the steps that enter a triangle through the side `a` and turn left or
right, and let `U` be the alternating antidiagonal matrix of a U-turn.  At `q = 1` the identities
of the transport matrices say that a step, a U-turn and the step back cancel, and that two steps
joined by a U-turn are the third step.

## Main results

* `Skein.SnakePaths.left_mul_uTurn_mul_right`, `Skein.SnakePaths.right_mul_uTurn_mul_left`:
  a step, a U-turn and the step back are a U-turn.
* `Skein.SnakePaths.left_mul_uTurn_mul_left`, `Skein.SnakePaths.right_mul_uTurn_mul_right`:
  two steps joined by a U-turn are the third step.
-/

open Finset Surface SLnTriangle SLnSkein

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The matrix of a U-turn: antidiagonal, with alternating signs starting from `1` in the first
row. -/
def uTurn (n : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r c : Fin n => if c = r.rev then (-1 : A) ^ (r : ℕ) else 0

/-- The entries of two matrices joined by a U-turn. -/
theorem mul_uTurn_mul_apply (M N : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    (M * (uTurn n : Matrix (Fin n) (Fin n) A) * N) i j = ∑ r : Fin n, (-1 : A) ^ (r : ℕ) * (M i r * N r.rev j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, sum_eq_single r.rev]
  · simp only [uTurn, Matrix.of_apply, if_pos]
    ring
  · intro b _ hb
    simp [uTurn, hb]
  · simp

/-- The sign of a reversed index. -/
theorem neg_one_pow_rev (r : Fin n) :
    (-1 : A) ^ (r.rev : ℕ) = (-1) ^ (n - 1) * (-1) ^ (r : ℕ) := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n - 1 + r)]
  congr 1
  have := r.2
  simp only [Fin.val_rev]
  omega

/-- The square of a U-turn is the sign `(-1) ^ (n - 1)`. -/
theorem uTurn_mul_uTurn : (uTurn n : Matrix (Fin n) (Fin n) A) * uTurn n = (-1 : A) ^ (n - 1) • 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single i.rev]
  · simp only [uTurn, Matrix.of_apply, Fin.rev_rev, if_pos, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [mul_ite, mul_zero, mul_ite, mul_one, mul_zero, neg_one_pow_rev]
    have h : ((-1 : A) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    refine if_congr eq_comm ?_ rfl
    rw [mul_left_comm, h, mul_one]
  · intro b _ hb
    simp [uTurn, hb]
  · simp

/-- The monomials in the roots `y` as a family on exponents. -/
def monomialFamily (y : SmallVertex n → Aˣ) (E : SmallVertex n → ℤ) : A :=
  (monomialAt y E : A)

/-- The monomial family is a quiver family at `q = 1`. -/
theorem isQuiverFamily_monomialFamily (y : SmallVertex n → Aˣ) :
    IsQuiverFamily n (1 : ℤˣ) (monomialFamily y) where
  map_zero := by simp [monomialFamily, monomialAt]
  map_mul E E' := by
    simp [monomialFamily, monomialAt, zpow_add, prod_mul_distrib]

/-- The constant at the wall at `q = 1` is the sign of the reversed index. -/
theorem intCast_wallConst (i : Fin n) :
    ((wallConst ((1 : ℤˣ) ^ n) i : ℤ) : A) = (-1) ^ (i.rev : ℕ) := by
  simp [wallConst, qParam, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1]

/-- The constants at the wall at `q = 1` are their own inverses. -/
theorem intCast_wallConst_inv (i : Fin n) :
    (((wallConst ((1 : ℤˣ) ^ n) i)⁻¹ : ℤˣ) : ℤ) = (wallConst ((1 : ℤˣ) ^ n) i : ℤ) := by
  rw [Int.units_inv_eq_self]

/-- The step that turns left is a top matrix with the states numbered backwards. -/
theorem left_apply_eq_topMatrix (y : SmallVertex n → Aˣ) (a : Fin 3) (r c : Fin n) :
    stepMatrix y a true r c =
      topMatrix n (cornerFamily (monomialFamily y) a) r.rev c.rev := by
  rw [topMatrix_cornerFamily_apply, ← Fin.rev_rev r, ← Fin.rev_rev c, leftStep_apply,
    Fin.rev_rev, Fin.rev_rev]
  rfl

/-- The step that turns right is a bottom matrix with the states numbered backwards. -/
theorem right_apply_eq_bottomMatrix (y : SmallVertex n → Aˣ) (a : Fin 3) (r c : Fin n) :
    stepMatrix y a false r c =
      bottomMatrix n (cornerFamily (monomialFamily y) (a + 2)) r.rev c.rev := by
  have ha : a + 1 + 2 = a ∧ a + 1 + 1 = a + 2 := by revert a; decide
  rw [← ha.2, bottomMatrix_cornerFamily_apply]
  conv_lhs => rw [← ha.1, ← Fin.rev_rev r, ← Fin.rev_rev c, rightStep_apply]
  rfl

/-- A left step, a U-turn and the right step back are a U-turn. -/
theorem left_mul_uTurn_mul_right (y : SmallVertex n → Aˣ) (a : Fin 3) :
    stepMatrix y a true * uTurn n * stepMatrix y (a + 2) false = uTurn n := by
  have ha : a + 2 + 2 = a + 1 := by revert a; decide
  ext i j
  have hn : 0 < n := i.pos
  have h := sum_top_mul_bottom ((isQuiverFamily_monomialFamily y).isMonomialFamily a) hn i.rev j
  rw [cornerFamily_comp_rotate] at h
  rw [mul_uTurn_mul_apply, ← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.rev_rev, left_apply_eq_topMatrix, right_apply_eq_bottomMatrix,
    ha]
  simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul, intCast_wallConst_inv,
    intCast_wallConst] at h
  have hs : (-1 : A) ^ (j.rev : ℕ) * (-1) ^ (j.rev : ℕ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc _ = (-1 : A) ^ (j.rev : ℕ) * ∑ r : Fin n, (-1 : A) ^ (j.rev : ℕ) * (-1) ^ (r.rev : ℕ) *
          (topMatrix n (cornerFamily (monomialFamily y) a) i.rev r *
            bottomMatrix n (cornerFamily (monomialFamily y) (a + 1)) r.rev j.rev) := by
        simp only [mul_sum, ← mul_assoc, hs, one_mul]
    _ = _ := by
        rw [h]
        simp only [uTurn, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        refine (ite_congr (propext eq_comm) ?_ fun _ => rfl)
        intro e
        rw [e, Fin.rev_rev]

/-- A right step, a U-turn and the left step back are a U-turn. -/
theorem right_mul_uTurn_mul_left (y : SmallVertex n → Aˣ) (a : Fin 3) :
    stepMatrix y a false * uTurn n * stepMatrix y (a + 1) true = uTurn n := by
  have ha : a + 1 + 1 = a + 2 := by revert a; decide
  ext i j
  have hn : 0 < n := i.pos
  have h := sum_bottom_mul_top ((isQuiverFamily_monomialFamily y).isMonomialFamily (a + 1)) hn i
    j.rev
  rw [cornerFamily_comp_rotate] at h
  rw [mul_uTurn_mul_apply]
  simp only [left_apply_eq_topMatrix, right_apply_eq_bottomMatrix, Fin.rev_rev]
  simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul, intCast_wallConst_inv,
    intCast_wallConst, neg_one_pow_rev, ha] at h
  have hs : ∀ k : ℕ, (-1 : A) ^ k * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc _ = (-1 : A) ^ (i : ℕ) * ∑ r : Fin n, (-1 : A) ^ (n - 1) * (-1) ^ (r : ℕ) *
          ((-1) ^ (n - 1) * (-1) ^ (i : ℕ)) *
          (bottomMatrix n (cornerFamily (monomialFamily y) (a + 2)) i.rev r.rev *
            topMatrix n (cornerFamily (monomialFamily y) (a + 1)) r j.rev) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        linear_combination (-(-1 : A) ^ (r : ℕ) *
          (bottomMatrix n (cornerFamily (monomialFamily y) (a + 2)) i.rev r.rev *
            topMatrix n (cornerFamily (monomialFamily y) (a + 1)) r j.rev)) *
          ((-1) ^ (n - 1) * (-1) ^ (n - 1) * hs (i : ℕ) + hs (n - 1))
    _ = _ := by
        rw [h]
        simp only [uTurn, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro rfl
          simp
        · rintro rfl
          simp

/-- Two left steps joined by a U-turn are, up to a sign, a right step. -/
theorem left_mul_uTurn_mul_left (y : SmallVertex n → Aˣ) (a : Fin 3) :
    stepMatrix y a true * uTurn n * stepMatrix y (a + 2) true =
      (-1 : A) ^ (n - 1) • stepMatrix y a false := by
  have ha : a + 2 + 1 = a := by revert a; decide
  ext i j
  have hn : 0 < n := i.pos
  have h := bottomMatrix_eq_sum ((isQuiverFamily_monomialFamily y).isMonomialFamily (a + 2)) hn
    i.rev j.rev
  rw [cornerFamily_comp_rotate] at h
  rw [mul_uTurn_mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [left_apply_eq_topMatrix, right_apply_eq_bottomMatrix, Fin.rev_rev]
  simp only [zsmul_eq_mul, intCast_wallConst, neg_one_pow_rev, ha] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hs : (-1 : A) ^ (n - 1) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-(-1 : A) ^ (r : ℕ) *
    (topMatrix n (cornerFamily (monomialFamily y) a) i.rev r.rev *
      topMatrix n (cornerFamily (monomialFamily y) (a + 2)) r j.rev)) * hs

/-- Two right steps joined by a U-turn are a left step. -/
theorem right_mul_uTurn_mul_right (y : SmallVertex n → Aˣ) (a : Fin 3) :
    stepMatrix y a false * uTurn n * stepMatrix y (a + 1) false = stepMatrix y a true := by
  have ha : a + 2 + 2 = a + 1 := by revert a; decide
  have hs : ((-1 : A) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h3 := left_mul_uTurn_mul_left y a
  have hR : stepMatrix y a false =
      (-1 : A) ^ (n - 1) • (stepMatrix y a true * uTurn n * stepMatrix y (a + 2) true) := by
    rw [h3, smul_smul, hs, one_smul]
  have h1 := left_mul_uTurn_mul_right y (a + 2)
  rw [ha] at h1
  rw [hR, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
    (stepMatrix y (a + 2) true), h1, Matrix.mul_assoc, uTurn_mul_uTurn, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, hs, one_smul]

end Skein.SnakePaths
