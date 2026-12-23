/-
Pairs of triangular matrices over a commutative ring that satisfy the relation of the figure-eight
group.
-/
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Arithmetic

/-!
# Triangular matrices and the figure-eight relation

For `m * n = 1` the matrices `!![m, c; 0, n]` and `!![m, 0; d, n]` satisfy the relation of the
figure-eight group only if `m * d * φ = 0`, `φ` Riley's relation at `t = c * d`; on `φ = 0` the
longitude word is upper triangular with upper left entry `longitudeEntry m n t`.  These are the
statements of `APolynomial` over a field, here over any commutative ring.
-/

open Matrix

namespace Skein

namespace FigureEightFilling

section Group

variable {G H : Type*} [Group G] [Group H]

/-- The relation of the figure-eight group for a pair of elements of a group. -/
def Related (x y : G) : Prop :=
  x⁻¹ * y * x * y⁻¹ * x * y = y * x⁻¹ * y * x

/-- The longitude word of the figure-eight group at a pair of elements of a group. -/
def longitudeWord (x y : G) : G :=
  y⁻¹ * x * y * x⁻¹ * x⁻¹ * y * x * y⁻¹

/-- A pair of elements satisfies the relations of the `p / q` filling of the figure-eight knot. -/
def IsFillingPair (p q : ℤ) (x y : G) : Prop :=
  Related x y ∧ x ^ p * longitudeWord x y ^ q = 1

/-- A homomorphism maps the longitude word to the longitude word. -/
theorem map_longitudeWord (f : G →* H) (x y : G) :
    f (longitudeWord x y) = longitudeWord (f x) (f y) := by
  simp [longitudeWord]

/-- A homomorphism maps filling pairs to filling pairs. -/
theorem IsFillingPair.map {p q : ℤ} {x y : G} (h : IsFillingPair p q x y) (f : G →* H) :
    IsFillingPair p q (f x) (f y) := by
  refine ⟨?_, ?_⟩
  · simpa [Related] using congrArg f h.1
  · simpa [map_longitudeWord] using congrArg f h.2

/-- For a pair with the figure-eight relation the longitude word commutes with the first
element. -/
theorem Related.commute_longitudeWord {x y : G} (h : Related x y) :
    Commute (longitudeWord x y) x := by
  have hc :=
    FigureEightPresentation.commute_longitude.map (FigureEightPresentation.lift x y h)
  have hl : FigureEightPresentation.lift x y h FigureEightPresentation.longitude =
      longitudeWord x y := by
    rw [FigureEightPresentation.longitude]
    simp only [map_mul, map_inv, FigureEightPresentation.lift_a x y h,
      FigureEightPresentation.lift_b x y h, longitudeWord]
  rwa [hl, FigureEightPresentation.lift_a x y h] at hc

/-- The two elements of a pair with the figure-eight relation are conjugate. -/
theorem Related.exists_eq_conj {x y : G} (h : Related x y) : ∃ w : G, y = w * x * w⁻¹ := by
  refine ⟨x⁻¹ * y * x * y⁻¹, ?_⟩
  have hb := congrArg (FigureEightPresentation.lift x y h) FigureEightPresentation.b_eq_conj
  simp only [map_mul, map_inv] at hb
  rwa [FigureEightPresentation.lift_a x y h, FigureEightPresentation.lift_b x y h] at hb

/-- For equal elements the longitude word is trivial. -/
theorem longitudeWord_self (x : G) : longitudeWord x x = 1 := by
  simp [longitudeWord]

end Group

section Ring

variable {R : Type*} [CommRing R]

/-- The matrix `!![m, c; 0, n]` with `m * n = 1`. -/
def upperMatrix (m n c : R) (h : m * n = 1) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![m, c; 0, n], by simp [Matrix.det_fin_two, h]⟩

/-- The matrix `!![m, 0; d, n]` with `m * n = 1`. -/
def lowerMatrix (m n d : R) (h : m * n = 1) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![m, 0; d, n], by simp [Matrix.det_fin_two, h]⟩

/-- The entries of `upperMatrix m n c h`. -/
theorem coe_upperMatrix (m n c : R) (h : m * n = 1) :
    (upperMatrix m n c h : Matrix (Fin 2) (Fin 2) R) = !![m, c; 0, n] :=
  rfl

/-- The entries of `lowerMatrix m n d h`. -/
theorem coe_lowerMatrix (m n d : R) (h : m * n = 1) :
    (lowerMatrix m n d h : Matrix (Fin 2) (Fin 2) R) = !![m, 0; d, n] :=
  rfl

/-- If the two triangular matrices satisfy the figure-eight relation, then `m * d` annihilates
Riley's relation at `c * d`. -/
theorem mul_rileyRel_eq_zero {m n c d : R} (h : m * n = 1)
    (hr : Related (upperMatrix m n c h) (lowerMatrix m n d h)) :
    m * d * rileyRel m n (c * d) = 0 := by
  have h10 := congrFun (congrFun (congrArg Subtype.val hr) 1) 0
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upperMatrix,
    coe_lowerMatrix, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two] at h10
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h10
  unfold rileyRel
  grind

/-- The lower left and upper left entries of the longitude word at the two triangular matrices,
when Riley's relation vanishes. -/
theorem longitudeWord_apply {m n c d : R} (h : m * n = 1) (hφ : rileyRel m n (c * d) = 0) :
    ((longitudeWord (upperMatrix m n c h) (lowerMatrix m n d h) :
      SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    ((longitudeWord (upperMatrix m n c h) (lowerMatrix m n d h) :
      SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 =
        longitudeEntry m n (c * d) := by
  unfold rileyRel at hφ
  simp only [longitudeWord, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_upperMatrix, coe_lowerMatrix, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  unfold longitudeEntry
  constructor <;> grind

/-- The two triangular matrices satisfy the figure-eight relation when Riley's relation
vanishes. -/
theorem related_of_rileyRel_eq_zero {m n c d : R} (h : m * n = 1)
    (hφ : rileyRel m n (c * d) = 0) : Related (upperMatrix m n c h) (lowerMatrix m n d h) := by
  unfold rileyRel at hφ
  apply Subtype.ext
  ext i j
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upperMatrix,
    coe_lowerMatrix, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> grind

/-- An integer power of an upper triangular matrix of determinant one is upper triangular, its
upper left entry the power of the upper left entry. -/
theorem zpow_apply_of_apply_one_zero {X : SpecialLinearGroup (Fin 2) R}
    (hX : (X : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) (u : Rˣ)
    (hu : (X : Matrix (Fin 2) (Fin 2) R) 0 0 = u) (k : ℤ) :
    ((X ^ k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      ((X ^ k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 =
        ((u ^ k : Rˣ) : R) := by
  have hdet := X.det_coe
  rw [Matrix.det_fin_two, hX, hu, mul_zero, sub_zero] at hdet
  have h11 : (X : Matrix (Fin 2) (Fin 2) R) 1 1 = ((u⁻¹ : Rˣ) : R) :=
    (Units.inv_eq_of_mul_eq_one_right hdet).symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, SpecialLinearGroup.coe_mul, Units.val_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, hX, hu, mul_zero, zero_mul,
      add_zero, and_self]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, SpecialLinearGroup.coe_mul, Units.val_mul,
      SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih.1, ih.2, hX, h11,
      neg_zero, mul_zero, zero_mul, add_zero, and_self]

/-- The slope equation of two commuting upper triangular matrices, read at the upper left
entries. -/
theorem units_zpow_mul_zpow_eq_one {X Y : SpecialLinearGroup (Fin 2) R} {p q : ℤ}
    (hX : (X : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) (hY : (Y : Matrix (Fin 2) (Fin 2) R) 1 0 = 0)
    (u v : Rˣ) (hu : (X : Matrix (Fin 2) (Fin 2) R) 0 0 = u)
    (hv : (Y : Matrix (Fin 2) (Fin 2) R) 0 0 = v) (h : X ^ p * Y ^ q = 1) :
    u ^ p * v ^ q = 1 := by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    (zpow_apply_of_apply_one_zero hY v hv q).1, (zpow_apply_of_apply_one_zero hX u hu p).2,
    (zpow_apply_of_apply_one_zero hY v hv q).2, mul_zero, add_zero] at h00
  exact Units.ext (by simpa using h00)

end Ring

end FigureEightFilling

end Skein
