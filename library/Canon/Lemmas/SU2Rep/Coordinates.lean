import Canon.SU2Rep.LieAlgebra

/-!
# The Lie algebra `su(2)` and the group `SU(2)` in coordinates

Real coordinates on `su(2)`, the normal form of a matrix of `SU(2)`, and the centraliser in
`su(2)` of a matrix of `SU(2)`. These lemmas feed the computations of `h⁰` and `h¹`.
-/

/-!
## Coordinates on `su(2)` and on `SU(2)`

Explicit real coordinates on the Lie algebra `su(2)` (it is three-dimensional, with the
quaternion-like basis `su2Mat 1 0 0`, `su2Mat 0 1 0`, `su2Mat 0 0 1`), the normal form of a matrix
of `SU(2)`, and the description of the centraliser of a non-central element of `SU(2)` inside
`su(2)`. These lemmas feed the computations of `h⁰` and `h¹`.
-/

namespace SU2Rep

open Matrix Complex

/-- The matrix of `su(2)` with real coordinates `a`, `b`, `c`:
`!![a i, b + c i; -b + c i, -a i]`. -/
def su2Mat (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ) * I, (b : ℂ) + (c : ℂ) * I; -(b : ℂ) + (c : ℂ) * I, -((a : ℂ) * I)]

/-- Membership in `su(2)` unfolded: skew-Hermitian and traceless. -/
theorem mem_su2_iff {X : Matrix (Fin 2) (Fin 2) ℂ} : X ∈ su2 ↔ Xᴴ = -X ∧ X.trace = 0 := Iff.rfl

/-- Every matrix `su2Mat a b c` lies in `su(2)`. -/
theorem su2Mat_mem (a b c : ℝ) : su2Mat a b c ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Complex.ext_iff]
  · simp [su2Mat, Matrix.trace_fin_two]

/-- Every matrix of `su(2)` is `su2Mat a b c`, with coordinates read off its first row. -/
theorem eq_su2Mat_of_mem {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    X = su2Mat (X 0 0).im (X 0 1).re (X 0 1).im := by
  obtain ⟨h1, h2⟩ := hX
  have h00 := congrFun (congrFun h1 0) 0
  have h01 := congrFun (congrFun h1 0) 1
  simp only [conjTranspose_apply] at h00 h01
  rw [Matrix.trace_fin_two] at h2
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [su2Mat, Fin.zero_eta, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
    apply Complex.ext
    · have := congrArg Complex.re h00
      simp at this
      simp; linarith
    · simp
  · simp only [su2Mat, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_zero,
      cons_val_fin_one]
    apply Complex.ext <;> simp
  · simp only [su2Mat, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_zero,
      cons_val_fin_one]
    have hr := congrArg Complex.re h01
    have hi := congrArg Complex.im h01
    simp at hr hi
    apply Complex.ext <;> simp <;> linarith
  · simp only [su2Mat, Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_fin_one]
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    have hr' := congrArg Complex.re h00
    simp at hr hi hr'
    apply Complex.ext <;> simp <;> linarith

/-- A matrix lies in `su(2)` exactly when it is `su2Mat a b c` for some real `a`, `b`, `c`. -/
theorem mem_su2_iff_exists {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ su2 ↔ ∃ a b c : ℝ, X = su2Mat a b c :=
  ⟨fun h => ⟨_, _, _, eq_su2Mat_of_mem h⟩, by rintro ⟨a, b, c, rfl⟩; exact su2Mat_mem a b c⟩

/-- The coordinates of `su2Mat a b c` are `a`, `b`, `c`. -/
theorem su2Mat_injective {a b c a' b' c' : ℝ} (h : su2Mat a b c = su2Mat a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
  have h01r := congrArg Complex.re (congrFun (congrFun h 0) 1)
  have h01i := congrArg Complex.im (congrFun (congrFun h 0) 1)
  simp [su2Mat] at h00 h01r h01i
  exact ⟨h00, h01r, h01i⟩

/-- `su2Mat a b c = 0` only for `a = b = c = 0`. -/
theorem su2Mat_eq_zero_iff {a b c : ℝ} : su2Mat a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 : su2Mat 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat]
    exact su2Mat_injective (h.trans h0.symm)
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The linear isomorphism `ℝ³ ≃ su(2)` given by the coordinates `a`, `b`, `c`. -/
noncomputable def su2Equiv : (Fin 3 → ℝ) ≃ₗ[ℝ] su2 where
  toFun x := ⟨su2Mat (x 0) (x 1) (x 2), su2Mat_mem _ _ _⟩
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring
  invFun X := ![(X.1 0 0).im, (X.1 0 1).re, (X.1 0 1).im]
  left_inv x := by
    ext i
    fin_cases i <;> simp [su2Mat]
  right_inv X := by
    ext : 1
    exact (eq_su2Mat_of_mem X.2).symm

/-- `su(2)` is three-dimensional over `ℝ`. -/
theorem finrank_su2 : Module.finrank ℝ su2 = 3 := by
  rw [← su2Equiv.finrank_eq]
  simp

/-- Real scalar multiples of `su2Mat a b c`, in coordinates. -/
theorem smul_su2Mat (t a b c : ℝ) : t • su2Mat a b c = su2Mat (t * a) (t * b) (t * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- The product of two matrices of `su(2)` in coordinates: minus the dot product on the
diagonal, plus the cross product. -/
theorem su2Mat_mul (a b c a' b' c' : ℝ) :
    su2Mat a b c * su2Mat a' b' c' =
      (-(a * a' + b * b' + c * c') : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        su2Mat (b * c' - c * b') (c * a' - a * c') (a * b' - b * a') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring

/-- Two matrices of `su(2)` commute exactly when the cross product of their coordinate vectors
vanishes. -/
theorem su2Mat_commute_iff (a b c a' b' c' : ℝ) :
    su2Mat a b c * su2Mat a' b' c' = su2Mat a' b' c' * su2Mat a b c ↔
      b * c' - c * b' = 0 ∧ c * a' - a * c' = 0 ∧ a * b' - b * a' = 0 := by
  rw [su2Mat_mul, su2Mat_mul]
  have hdot : a * a' + b * b' + c * c' = a' * a + b' * b + c' * c := by ring
  rw [hdot, add_right_inj]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := su2Mat_injective h
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have e1 : b' * c - c' * b = 0 := by linarith
    have e2 : c' * a - a' * c = 0 := by linarith
    have e3 : a' * b - b' * a = 0 := by linarith
    rw [h1, h2, h3, e1, e2, e3]

/-- Two commuting matrices of `su(2)`, the second non-zero: the first is a real multiple of the
second. -/
theorem exists_smul_of_commute {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2)
    (hY0 : Y ≠ 0) (h : X * Y = Y * X) : ∃ t : ℝ, X = t • Y := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  obtain ⟨a', b', c', rfl⟩ := mem_su2_iff_exists.mp hY
  obtain ⟨h1, h2, h3⟩ := (su2Mat_commute_iff a b c a' b' c').mp h
  have hn : a' * a' + b' * b' + c' * c' ≠ 0 := by
    intro h0
    apply hY0
    rw [su2Mat_eq_zero_iff]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a', sq_nonneg b', sq_nonneg c']
  refine ⟨(a * a' + b * b' + c * c') / (a' * a' + b' * b' + c' * c'), ?_⟩
  have key : ∀ x y : ℝ, x * (a' * a' + b' * b' + c' * c') = (a * a' + b * b' + c * c') * y →
      (a * a' + b * b' + c * c') / (a' * a' + b' * b' + c' * c') * y = x := by
    intro x y hxy
    rw [div_mul_eq_mul_div, div_eq_iff hn]
    exact hxy.symm
  have ka := key a a' (by linear_combination (-c') * h2 + b' * h3)
  have kb := key b b' (by linear_combination c' * h1 + (-a') * h3)
  have kc := key c c' (by linear_combination (-b') * h1 + a' * h2)
  rw [smul_su2Mat, ka, kb, kc]

/-- The matrix `diag(i, -i)` lies in `su(2)`. -/
theorem diag_mem_su2 : (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The rotation matrix `!![0, 1; -1, 0]` lies in `su(2)`. -/
theorem rotation_mem_su2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The matrix `!![0, i; i, 0]` lies in `su(2)`. -/
theorem antidiag_mem_su2 : (!![0, I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ su2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace_fin_two]

/-- The identity matrix does not lie in `su(2)`. -/
theorem one_not_mem_su2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ su2 := by
  rintro ⟨-, h2⟩
  simp at h2

end SU2Rep

/-!
## Matrices of `SU(2)` and their centralisers in `su(2)`

A matrix of `SU(2)` is a real multiple of the identity plus a matrix of `su(2)` (its
`vecPart`), it is central exactly when this part vanishes, and otherwise its centraliser in
`su(2)` is the line spanned by this part.
-/

namespace SU2Rep

open Matrix Complex

/-- The inverse of a matrix of `SU(2)` is its conjugate transpose, as matrices. -/
theorem coe_inv (A : specialUnitaryGroup (Fin 2) ℂ) : (A⁻¹).1 = star A.1 := rfl

/-- A matrix of `SU(2)` times its conjugate transpose is the identity. -/
theorem mul_star_self (A : specialUnitaryGroup (Fin 2) ℂ) : A.1 * star A.1 = 1 :=
  mem_unitaryGroup_iff.mp A.2.1

/-- The conjugate transpose of a matrix of `SU(2)` times the matrix is the identity. -/
theorem star_mul_self (A : specialUnitaryGroup (Fin 2) ℂ) : star A.1 * A.1 = 1 :=
  mem_unitaryGroup_iff'.mp A.2.1

/-- Conjugation by a matrix of `SU(2)` preserves `su(2)`. -/
theorem conj_mem_su2 (A : specialUnitaryGroup (Fin 2) ℂ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2) : A.1 * X * (A⁻¹).1 ∈ su2 := by
  obtain ⟨h1, h2⟩ := hX
  rw [coe_inv]
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, h1, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
    simp [mul_assoc]
  · rw [trace_mul_cycle, star_mul_self, one_mul, h2]

/-- `A X A⁻¹ = X` says that `A` and `X` commute. -/
theorem conj_eq_iff (A : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    A.1 * X * (A⁻¹).1 = X ↔ A.1 * X = X * A.1 := by
  rw [coe_inv]
  constructor
  · intro h
    calc A.1 * X = A.1 * X * (star A.1 * A.1) := by rw [star_mul_self, mul_one]
      _ = (A.1 * X * star A.1) * A.1 := by simp only [mul_assoc]
      _ = X * A.1 := by rw [h]
  · intro h
    rw [h, mul_assoc, mul_star_self, mul_one]

/-- The normal form of a matrix of `SU(2)`: the second row is determined by the first, whose
entries have squared absolute values adding up to one. -/
theorem su2_normal_form (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 1 1 = star (A.1 0 0) ∧ A.1 1 0 = -star (A.1 0 1) ∧
      normSq (A.1 0 0) + normSq (A.1 0 1) = 1 := by
  have hdet : A.1.det = 1 := A.2.2
  have hadj : star A.1 = A.1.adjugate := by
    have h1 : A.1 * A.1.adjugate = 1 := by rw [mul_adjugate, hdet, one_smul]
    calc star A.1 = star A.1 * (A.1 * A.1.adjugate) := by rw [h1, mul_one]
      _ = (star A.1 * A.1) * A.1.adjugate := by rw [mul_assoc]
      _ = A.1.adjugate := by rw [star_mul_self, one_mul]
  rw [adjugate_fin_two] at hadj
  have h00 := congrFun (congrFun hadj 0) 0
  have h01 := congrFun (congrFun hadj 0) 1
  simp [star_apply] at h00 h01
  have e1 : A.1 1 1 = star (A.1 0 0) := by simp [← h00]
  have e2 : A.1 1 0 = -star (A.1 0 1) := by
    have := congrArg star h01
    simp at this
    simpa using this
  refine ⟨e1, e2, ?_⟩
  rw [det_fin_two, e1, e2] at hdet
  have := congrArg Complex.re hdet
  simp [Complex.normSq_apply] at this ⊢
  linarith

/-- The `su(2)`-part of a matrix of `SU(2)`, read off its first row: `A` is a real multiple of
the identity plus `vecPart A`. -/
def vecPart (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Mat (A 0 0).im (A 0 1).re (A 0 1).im

/-- `vecPart A` lies in `su(2)`. -/
theorem vecPart_mem (A : Matrix (Fin 2) (Fin 2) ℂ) : vecPart A ∈ su2 := su2Mat_mem _ _ _

/-- A matrix of `SU(2)` is a real multiple of the identity plus its `su(2)`-part. -/
theorem eq_smul_one_add_vecPart (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 = ((A.1 0 0).re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + vecPart A.1 := by
  obtain ⟨e1, e2, -⟩ := su2_normal_form A
  ext i j
  fin_cases i <;> fin_cases j
  · simp [vecPart, su2Mat]
  · simp [vecPart, su2Mat]
  · simp [vecPart, su2Mat, e2]
    apply Complex.ext <;> simp
  · simp [vecPart, su2Mat, e1]
    apply Complex.ext <;> simp

/-- A matrix commutes with `A` in `SU(2)` exactly when it commutes with the `su(2)`-part of
`A`. -/
theorem commute_iff_commute_vecPart (A : specialUnitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    A.1 * X = X * A.1 ↔ vecPart A.1 * X = X * vecPart A.1 := by
  conv_lhs => rw [eq_smul_one_add_vecPart A]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_right_inj]

/-- The `su(2)`-part of `A` in `SU(2)` vanishes exactly when `A` is `1` or `-1`. -/
theorem vecPart_eq_zero_iff (A : specialUnitaryGroup (Fin 2) ℂ) :
    vecPart A.1 = 0 ↔ A.1 = 1 ∨ A.1 = -1 := by
  constructor
  · intro h
    have hA := eq_smul_one_add_vecPart A
    rw [h, add_zero] at hA
    obtain ⟨-, -, hn⟩ := su2_normal_form A
    rw [vecPart, su2Mat_eq_zero_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hr : (A.1 0 0).re * (A.1 0 0).re = 1 := by
      simp [Complex.normSq_apply, h1, h2, h3] at hn
      exact hn
    have hr' : (A.1 0 0).re = 1 ∨ (A.1 0 0).re = -1 := mul_self_eq_one_iff.mp hr
    rcases hr' with hr' | hr'
    · left; rw [hA, hr', one_smul]
    · right; rw [hA, hr']; simp
  · rintro (h | h)
    · rw [h, vecPart, su2Mat_eq_zero_iff]; simp
    · rw [h, vecPart, su2Mat_eq_zero_iff]; simp

/-- The centraliser in `su(2)` of a non-central matrix `A` of `SU(2)` is the line spanned by the
`su(2)`-part of `A`. -/
theorem exists_smul_vecPart_of_commute (A : specialUnitaryGroup (Fin 2) ℂ)
    (hA : vecPart A.1 ≠ 0) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (h : A.1 * X = X * A.1) : ∃ t : ℝ, X = t • vecPart A.1 :=
  exists_smul_of_commute hX (vecPart_mem _) hA ((commute_iff_commute_vecPart A X).mp h).symm

/-- Two matrices of `SU(2)` commute exactly when their `su(2)`-parts commute. -/
theorem commute_iff_vecPart_commute (A B : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 * B.1 = B.1 * A.1 ↔ vecPart A.1 * vecPart B.1 = vecPart B.1 * vecPart A.1 := by
  rw [commute_iff_commute_vecPart A B.1]
  have := commute_iff_commute_vecPart B (vecPart A.1)
  constructor
  · intro h
    exact (this.mp h.symm).symm
  · intro h
    exact (this.mpr h.symm).symm

end SU2Rep

/-!
## Explicit elements of `SU(2)`

The unit quaternions `i` and `j` as matrices of `SU(2)`, a diagonal matrix with rational
entries whose adjoint action has infinite order, and the one-parameter subgroup of diagonal
matrices, with the matrix identities between them that the tests of `Canon.SU2Rep` use.
-/

namespace SU2Rep

open Matrix Complex

/-- The diagonal matrix `diag(i, -i)` as an element of `SU(2)`. -/
def diagI : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![I, 0; 0, -I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
    · simp [det_fin_two]⟩

/-- The real rotation matrix `!![0, 1; -1, 0]` as an element of `SU(2)`. -/
def rotJ : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
    · simp [det_fin_two]⟩

/-- The matrix of `diagI`. -/
theorem coe_diagI : diagI.1 = !![I, 0; 0, -I] := rfl

/-- The matrix of `rotJ`. -/
theorem coe_rotJ : rotJ.1 = !![0, 1; -1, 0] := rfl

/-- The matrix of the inverse of `diagI`. -/
theorem coe_inv_diagI : (diagI⁻¹).1 = !![-I, 0; 0, I] := by
  change star diagI.1 = _
  rw [coe_diagI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_apply]

/-- The matrix of the inverse of `rotJ`. -/
theorem coe_inv_rotJ : (rotJ⁻¹).1 = !![0, -1; 1, 0] := by
  change star rotJ.1 = _
  rw [coe_rotJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_apply]

/-- The matrices of `diagI` and `rotJ` do not commute. -/
theorem diagI_mul_rotJ_ne : diagI.1 * rotJ.1 ≠ rotJ.1 * diagI.1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [coe_diagI, coe_rotJ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have := congrArg Complex.im h01
  simp at this
  norm_num at this

/-- The matrix of the square of `diagI` is `-1`. -/
theorem coe_diagI_mul_self : diagI.1 * diagI.1 = -1 := by
  rw [coe_diagI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of the square of `rotJ` is `-1`. -/
theorem coe_rotJ_mul_self : rotJ.1 * rotJ.1 = -1 := by
  rw [coe_rotJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `diagI` is not the identity. -/
theorem diagI_ne_one : diagI ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp [coe_diagI] at h00
  have := congrArg Complex.re h00
  simp at this

/-- `diagI` has order dividing four. -/
theorem diagI_pow_four : diagI ^ 4 = 1 := by
  apply Subtype.ext
  have h : (diagI ^ 4).1 = (diagI.1 * diagI.1) * (diagI.1 * diagI.1) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
    rfl
  rw [h, coe_diagI_mul_self]
  simp

/-- The squares of `rotJ` and of `diagI` agree. -/
theorem rotJ_mul_self : rotJ * rotJ = diagI * diagI := by
  apply Subtype.ext
  change rotJ.1 * rotJ.1 = diagI.1 * diagI.1
  rw [coe_rotJ_mul_self, coe_diagI_mul_self]

/-- Conjugation by `rotJ` inverts `diagI`. -/
theorem diagI_mul_rotJ_mul_diagI : diagI * rotJ * diagI = rotJ := by
  apply Subtype.ext
  change diagI.1 * rotJ.1 * diagI.1 = rotJ.1
  rw [coe_diagI, coe_rotJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The diagonal matrix `diag(3/5 + 4/5 i, 3/5 - 4/5 i)` as an element of `SU(2)`; conjugation by
it is a rotation of `su(2)` of infinite order. -/
noncomputable def diagZ : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![⟨3 / 5, 4 / 5⟩, 0; 0, ⟨3 / 5, -(4 / 5)⟩], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.ext_iff] <;> norm_num
    · simp [det_fin_two, Complex.ext_iff]
      norm_num⟩

/-- The matrix of `diagZ`. -/
theorem coe_diagZ : diagZ.1 = !![⟨3 / 5, 4 / 5⟩, 0; 0, ⟨3 / 5, -(4 / 5)⟩] := rfl

/-- The matrix of the inverse of `diagZ`. -/
theorem coe_inv_diagZ : (diagZ⁻¹).1 = !![⟨3 / 5, -(4 / 5)⟩, 0; 0, ⟨3 / 5, 4 / 5⟩] := by
  change star diagZ.1 = _
  rw [coe_diagZ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_apply, Complex.ext_iff]

/-- The diagonal matrix `diag(e^{it}, e^{-it})` as an element of `SU(2)`. -/
noncomputable def torus (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![exp (t * I), 0; 0, exp (-(t * I))], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    have h1 : exp (t * I) * exp (-(t * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h2 : (starRingEnd ℂ) (exp (t * I)) = exp (-(t * I)) := by
      rw [← exp_conj]
      simp
    have h3 : (starRingEnd ℂ) (exp (-(t * I))) = exp (t * I) := by
      rw [← exp_conj]
      simp
    have h1' : exp (-(t * I)) * exp (t * I) = 1 := by rw [mul_comm, h1]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, h1, h1', h2, h3]
    · simp [det_fin_two, h1]⟩

/-- The matrix of `torus t`. -/
theorem coe_torus (t : ℝ) : (torus t).1 = !![exp (t * I), 0; 0, exp (-(t * I))] := rfl

/-- `torus 0 = 1`. -/
theorem torus_zero : torus 0 = 1 := by
  apply Subtype.ext
  rw [coe_torus]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `torus` turns sums into products. -/
theorem torus_add (s t : ℝ) : torus (s + t) = torus s * torus t := by
  apply Subtype.ext
  change (torus (s + t)).1 = (torus s).1 * (torus t).1
  simp only [coe_torus]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← exp_add, add_mul, add_comm]

/-- `torus`, as a homomorphism from the additive group of the reals. -/
noncomputable def torusHom : Multiplicative ℝ →* specialUnitaryGroup (Fin 2) ℂ where
  toFun t := torus (Multiplicative.toAdd t)
  map_one' := torus_zero
  map_mul' _ _ := torus_add _ _

/-- The powers of `torus t` are the `torus (k t)`. -/
theorem torus_zpow (t : ℝ) (k : ℤ) : torus t ^ k = torus (k * t) := by
  have h := map_zpow torusHom (Multiplicative.ofAdd t) k
  change torus (Multiplicative.toAdd (Multiplicative.ofAdd t ^ k)) = torus t ^ k at h
  rw [← h, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]

/-- `torus (π / 2)` is `diag(i, -i)`. -/
theorem torus_pi_div_two : torus (Real.pi / 2) = diagI := by
  apply Subtype.ext
  rw [coe_torus, coe_diagI]
  have h : exp ((Real.pi / 2 : ℝ) * I) = I := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * I = (Real.pi : ℂ) / 2 * I by push_cast; ring]
    exact exp_pi_div_two_mul_I
  have h' : exp (-((Real.pi / 2 : ℝ) * I)) = -I := by
    rw [exp_neg, h, inv_I]
  rw [h, h']

/-- The upper left entry of `torus t` has real part `cos t`. -/
theorem torus_apply_zero_zero_re (t : ℝ) : ((torus t).1 0 0).re = Real.cos t := by
  simp [coe_torus, exp_ofReal_mul_I_re]

/-- Every matrix entry of `torus t` depends continuously on `t`. -/
theorem continuous_torus_apply (i j : Fin 2) : Continuous fun t : ℝ => (torus t).1 i j := by
  fin_cases i <;> fin_cases j <;> simp [coe_torus] <;> fun_prop

end SU2Rep

/-!
## Elements of order two and four of `SU(2)`
-/

namespace SU2Rep

open Matrix Complex

/-- A matrix of `SU(2)` plus its inverse is a real multiple of the identity, by twice the real
part of its upper left entry (its trace). -/
theorem add_inv_eq_smul_one (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 + (A⁻¹).1 = ((2 * (A.1 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨e1, e2, -⟩ := su2_normal_form A
  rw [coe_inv]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.star_apply, Complex.ext_iff]
    ring
  · simp [Matrix.star_apply, e2]
  · simp [Matrix.star_apply, e2]
  · simp [Matrix.star_apply, e1, Complex.ext_iff]
    ring

/-- A matrix of `SU(2)` whose square is the identity is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mul_self_eq_one (A : specialUnitaryGroup (Fin 2) ℂ)
    (h : A * A = 1) : A.1 = 1 ∨ A.1 = -1 := by
  have hinv : A⁻¹ = A := inv_eq_of_mul_eq_one_left h
  have h2 := add_inv_eq_smul_one A
  rw [hinv] at h2
  rw [← vecPart_eq_zero_iff, vecPart, su2Mat_eq_zero_iff]
  have h00 := congrFun (congrFun h2 0) 0
  have h01 := congrFun (congrFun h2 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero] at h00 h01
  have h00i := congrArg Complex.im h00
  have h01' : A.1 0 1 = 0 := by
    have : (2 : ℂ) * A.1 0 1 = 0 := by rw [two_mul]; exact h01
    simpa using this
  simp only [Complex.add_im, Complex.ofReal_im] at h00i
  refine ⟨by linarith, by rw [h01']; simp, by rw [h01']; simp⟩

/-- A matrix of `SU(2)` whose fourth power is the identity and whose trace does not vanish is
`1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_pow_four_eq_one (A : specialUnitaryGroup (Fin 2) ℂ)
    (h : A ^ 4 = 1) (hre : (A.1 0 0).re ≠ 0) : A.1 = 1 ∨ A.1 = -1 := by
  have h4 : (A * A) * (A * A) = 1 := by
    rw [← h, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  rcases eq_one_or_eq_neg_one_of_mul_self_eq_one (A * A) h4 with h2 | h2
  · exact eq_one_or_eq_neg_one_of_mul_self_eq_one A (Subtype.ext h2)
  · exfalso
    have h2' : A.1 * A.1 = -1 := h2
    have hinv : (A⁻¹).1 = -A.1 := by
      rw [coe_inv]
      have := congrArg (fun M => star A.1 * M) h2'
      simp only [← mul_assoc, star_mul_self, one_mul, mul_neg, mul_one] at this
      rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
      exact this
    have h3 := add_inv_eq_smul_one A
    rw [hinv, add_neg_cancel] at h3
    have h00 := congrFun (congrFun h3 0) 0
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    have := congrArg Complex.re h00
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    exact hre (by linarith)

end SU2Rep

/-!
## Coordinate functionals on `su(2)`
-/

namespace SU2Rep

open Matrix Complex

/-- The three real coordinates of a matrix of `su(2)`: those of `su2Mat a b c` are `a`, `b`,
`c`. They are defined on all matrices. -/
def su2CoordLin : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
  ![{ toFun := fun M => (M 0 0).im
      map_add' := fun M N => by simp
      map_smul' := fun t M => by simp },
    { toFun := fun M => (M 0 1).re
      map_add' := fun M N => by simp
      map_smul' := fun t M => by simp },
    { toFun := fun M => (M 0 1).im
      map_add' := fun M N => by simp
      map_smul' := fun t M => by simp }]

/-- The first coordinate. -/
theorem su2CoordLin_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : su2CoordLin 0 M = (M 0 0).im := rfl

/-- The second coordinate. -/
theorem su2CoordLin_one (M : Matrix (Fin 2) (Fin 2) ℂ) : su2CoordLin 1 M = (M 0 1).re := rfl

/-- The third coordinate. -/
theorem su2CoordLin_two (M : Matrix (Fin 2) (Fin 2) ℂ) : su2CoordLin 2 M = (M 0 1).im := rfl

/-- The coordinates of `su2Mat (x 0) (x 1) (x 2)` are the `x c`. -/
theorem su2CoordLin_su2Mat (x : Fin 3 → ℝ) (c : Fin 3) :
    su2CoordLin c (su2Mat (x 0) (x 1) (x 2)) = x c := by
  fin_cases c
  · simp [su2CoordLin_zero, su2Mat]
  · simp [su2CoordLin_one, su2Mat]
  · simp [su2CoordLin_two, su2Mat]

/-- A matrix of `su(2)` is recovered from its coordinates. -/
theorem su2Mat_su2CoordLin {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ su2) :
    su2Mat (su2CoordLin 0 M) (su2CoordLin 1 M) (su2CoordLin 2 M) = M :=
  (eq_su2Mat_of_mem hM).symm

/-- A matrix of `su(2)` whose coordinates vanish is zero. -/
theorem eq_zero_of_su2CoordLin_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ su2)
    (h : ∀ c, su2CoordLin c M = 0) : M = 0 := by
  rw [← su2Mat_su2CoordLin hM, h 0, h 1, h 2]
  exact su2Mat_eq_zero_iff.mpr ⟨rfl, rfl, rfl⟩

/-- The family of matrices of `su(2)` with coordinates `x (i, 0)`, `x (i, 1)`, `x (i, 2)`, as a
linear map of `x`. -/
def su2Family (ι : Type*) : (ι × Fin 3 → ℝ) →ₗ[ℝ] (ι → Matrix (Fin 2) (Fin 2) ℂ) where
  toFun x i := su2Mat (x (i, 0)) (x (i, 1)) (x (i, 2))
  map_add' x y := by
    funext i
    ext a b
    fin_cases a <;> fin_cases b <;> simp [su2Mat] <;> ring
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_su2Mat]

/-- The value of `su2Family`. -/
theorem su2Family_apply {ι : Type*} (x : ι × Fin 3 → ℝ) (i : ι) :
    su2Family ι x i = su2Mat (x (i, 0)) (x (i, 1)) (x (i, 2)) := rfl

/-- The matrices of `su2Family` lie in `su(2)`. -/
theorem su2Family_mem {ι : Type*} (x : ι × Fin 3 → ℝ) (i : ι) : su2Family ι x i ∈ su2 :=
  su2Mat_mem _ _ _

/-- The coordinates of the matrices of `su2Family x` are the numbers `x (i, c)`. -/
theorem su2CoordLin_su2Family {ι : Type*} (x : ι × Fin 3 → ℝ) (i : ι) (c : Fin 3) :
    su2CoordLin c (su2Family ι x i) = x (i, c) :=
  su2CoordLin_su2Mat (fun c => x (i, c)) c

end SU2Rep
