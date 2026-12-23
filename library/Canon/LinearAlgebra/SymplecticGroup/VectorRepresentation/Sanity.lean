import Canon.LinearAlgebra.SymplecticGroup.VectorRepresentation
import Canon.RepresentationTheory.PolynomialRep
import Mathlib.Tactic.FinCases
import Mathlib.Data.Complex.Basic

open Matrix SymplecticGroup

namespace SymplecticVectorRepresentationTests

/-- Kirillov's form on `ℚ²`: `ω(e₁, e₂) = 1` (p. 15: `ω(x, y) = x₁ y₂ − y₁ x₂`). -/
theorem symplecticForm_e1_e2 :
    symplecticForm (Fin 1) ℚ (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1) = 1 := by
  rw [symplecticForm_eq_sum]
  simp

/-- The form is skew: `ω(e₂, e₁) = -1`. -/
theorem symplecticForm_e2_e1 :
    symplecticForm (Fin 1) ℚ (Pi.single (Sum.inr 0) 1) (Pi.single (Sum.inl 0) 1) = -1 := by
  rw [symplecticForm_eq_sum]
  simp

/-- A value of the form: `ω((1, 2), (3, 5)) = 1 · 5 − 3 · 2 = -1`. -/
theorem symplecticForm_value :
    symplecticForm (Fin 1) ℚ (Sum.elim ![1] ![2]) (Sum.elim ![3] ![5]) = -1 := by
  rw [symplecticForm_eq_sum]
  norm_num

/-- The shear `[[1, 1], [0, 1]]` is symplectic, by the printed definition
`ω(Ax, Ay) = ω(x, y)` (p. 15). -/
theorem shear_mem :
    fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 0 1 ∈ symplecticGroup (Fin 1) ℚ := by
  rw [mem_iff_symplecticForm]
  intro x y
  simp only [symplecticForm_eq_sum, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    one_mulVec, zero_mulVec, zero_add, Pi.add_apply, Function.comp_apply, Fin.sum_univ_one]
  ring

/-- Non-example: `diag(2, 1)` is not symplectic: it sends `ω(e₁, e₂) = 1` to `2`. -/
theorem diag_two_one_not_mem :
    fromBlocks (2 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 1 ∉ symplecticGroup (Fin 1) ℚ := by
  rw [mem_iff_symplecticForm]
  intro h
  have h1 := h (Sum.elim ![1] ![0]) (Sum.elim ![0] ![1])
  simp only [symplecticForm_eq_sum, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    one_mulVec, zero_mulVec, zero_add, add_zero, Function.comp_apply, Fin.sum_univ_one] at h1
  norm_num [mulVec, dotProduct, Matrix.ofNat_apply] at h1

/-- The group acts on the left on column vectors: the shear sends `e₂` to `e₁ + e₂`. -/
theorem vectorRep_shear_e2 :
    vectorRep (Fin 1) ℚ ⟨_, shear_mem⟩ (Pi.single (Sum.inr 0) 1) =
      Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inr 0) 1 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- The action is multiplicative: the square of the shear sends `e₂` to `2e₁ + e₂`. -/
theorem vectorRep_shear_sq_e2 :
    vectorRep (Fin 1) ℚ (⟨_, shear_mem⟩ * ⟨_, shear_mem⟩) (Pi.single (Sum.inr 0) 1) =
      (2 : ℚ) • Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inr 0) 1 := by
  rw [map_mul, Module.End.mul_apply, vectorRep_shear_e2, map_add, vectorRep_shear_e2]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp
  norm_num

/-- `J` sends `e₁` to `e₂` (the inverse `J⁻¹ = -J` would send it to `-e₂`). -/
theorem vectorRep_J_e1 :
    vectorRep (Fin 1) ℚ (symJ (Fin 1) ℚ) (Pi.single (Sum.inl 0) 1) = Pi.single (Sum.inr 0) 1 := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [coe_J, J, mulVec, dotProduct, Fintype.sum_sum_type]

/-- The character at the identity is the dimension `2N = 2`. -/
theorem character_one_fin1 : (vectorFDRep (Fin 1) ℚ).character 1 = 2 := by
  rw [vectorFDRep_character]
  norm_num [Matrix.trace]

/-- The character of the shear is its trace `2`. -/
theorem character_shear : (vectorFDRep (Fin 1) ℚ).character ⟨_, shear_mem⟩ = 2 := by
  rw [vectorFDRep_character]
  simp [Matrix.trace, Fintype.sum_sum_type]
  norm_num

/-- The character of `J` is its trace `0`. -/
theorem character_J : (vectorFDRep (Fin 1) ℚ).character (symJ (Fin 1) ℚ) = 0 := by
  rw [vectorFDRep_character]
  simp [coe_J, J, Matrix.trace, Fintype.sum_sum_type]

/-- For `Sp(6)` (`N = 3`): the character at the identity is `2N = 6`. -/
theorem character_one_fin3 : (vectorFDRep (Fin 3) ℚ).character 1 = 6 := by
  rw [FDRep.char_one]
  change ((Module.finrank ℚ (Fin 3 ⊕ Fin 3 → ℚ) : ℕ) : ℚ) = 6
  rw [finrank_vectorRep]
  norm_num

/-- For `Sp(6)` the vector representation has dimension `6` (Tuba–Wenzl, p. 14: dimension `2N`). -/
theorem finrank_fin3 : Module.finrank ℚ (Fin 3 ⊕ Fin 3 → ℚ) = 6 := by
  rw [finrank_vectorRep]
  simp

/-- `diag(1, -1)` lies in `sp(2, ℚ)`, by the printed equation `a + J aᵗ J⁻¹ = 0` (p. 127). -/
theorem diag_mem_sp :
    fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 (-1) ∈ LieAlgebra.Symplectic.sp (Fin 1) ℚ := by
  rw [LieAlgebra.Symplectic.mem_sp_iff, J_inv]
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add]

/-- `diag(1, -1)` acts on `(2, 3)` by matrix multiplication, giving `(2, -3)`. -/
theorem lie_vectorRep_diag :
    LieAlgebra.Symplectic.vectorRep (Fin 1) ℚ ⟨_, diag_mem_sp⟩ (Sum.elim ![2] ![3]) =
      Sum.elim ![2] ![-3] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Non-example: the identity does not lie in `sp(2, ℚ)`: `1 + J 1ᵗ J⁻¹ = 2 ≠ 0`. -/
theorem one_not_mem_sp : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) ∉
    LieAlgebra.Symplectic.sp (Fin 1) ℚ := by
  rw [LieAlgebra.Symplectic.mem_sp_iff, transpose_one, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ (isUnit_det_J (Fin 1) ℚ)]
  intro h
  have h1 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0)
  norm_num at h1

/-- The description of the form given in `symplecticForm`'s docstring, checked at the definition's
own binders: `ω` is `Matrix.toBilin'` of `Jᵀ`, `Jᵀ = -J`, so `ω` is the form of `-J`, and the
matrix of `ω` (`BilinForm.toMatrix'`) is `-J`. -/
theorem symplecticForm_eq_toBilin'_neg_J (l R : Type*) [DecidableEq l] [Fintype l]
    [CommRing R] :
    symplecticForm l R = Matrix.toBilin' (J l R)ᵀ ∧ (J l R)ᵀ = -J l R ∧
      symplecticForm l R = Matrix.toBilin' (-J l R) ∧
      LinearMap.BilinForm.toMatrix' (symplecticForm l R) = -J l R := by
  refine ⟨rfl, J_transpose l R, ?_, ?_⟩
  · rw [symplecticForm, J_transpose]
  · rw [symplecticForm, J_transpose, LinearMap.BilinForm.toMatrix'_toBilin']

/-- Agreement of the Mathlib token `Matrix.toBilin'` (body of `symplecticForm`) with the form of a
matrix as the source reads it: `toBilin' M x y = Σᵢⱼ xᵢ Mᵢⱼ yⱼ = xᵀ M y`, the first argument
taking the row index (`toBilin' M eᵢ eⱼ = Mᵢⱼ`), and `toBilin' Mᵀ x y = (Mx, y)`: at `M = J`
this is Kirillov's `ω(x, y) = (Jx, y)` (§2.5, pdf p. 15). -/
theorem matrix_toBilin'_agreement (n R : Type*) [DecidableEq n] [Fintype n] [CommRing R]
    (M : Matrix n n R) (x y : n → R) (i j : n) :
    Matrix.toBilin' M x y = ∑ a, ∑ b, x a * M a b * y b ∧
      Matrix.toBilin' M x y = x ⬝ᵥ (M *ᵥ y) ∧
      Matrix.toBilin' M (Pi.single i 1) (Pi.single j 1) = M i j ∧
      Matrix.toBilin' Mᵀ x y = (M *ᵥ x) ⬝ᵥ y := by
  refine ⟨Matrix.toBilin'_apply M x y, Matrix.toBilin'_apply' M x y,
    Matrix.toBilin'_single M i j, ?_⟩
  rw [Matrix.toBilin'_apply', dotProduct_mulVec, vecMul_transpose]

/-- Agreement of the Mathlib token `Matrix.toLin'` (body of `SymplecticGroup.vectorRep`) with the
action of the print, `v ↦ A v` on column vectors: `toLin' M v = M v`, its `i`-th entry is
`Σₖ Mᵢₖ vₖ`, and `toLin' M` sends the basis vector `eⱼ` to the `j`-th column of `M`. -/
theorem matrix_toLin'_agreement (m n R : Type*) [DecidableEq n] [Fintype n] [CommRing R]
    (M : Matrix m n R) (v : n → R) (j : n) :
    Matrix.toLin' M v = M *ᵥ v ∧
      (∀ i, Matrix.toLin' M v i = ∑ k, M i k * v k) ∧
      Matrix.toLin' M (Pi.single j 1) = M.col j := by
  refine ⟨Matrix.toLin'_apply M v, fun i => ?_, ?_⟩
  · rw [Matrix.toLin'_apply]
    rfl
  · rw [Matrix.toLin'_apply, mulVec_single_one]

/-- Test for `SymplecticGroup.vectorRep`: the shear `[[1, 1], [0, 1]]` sends `e₂` to `e₁ + e₂`,
so the first coordinate of the image is `1`. The trivial representation, the fallback, gives `0`;
so does the right action `vᵀ g`. -/
theorem vectorRep_shear_e2_inl :
    vectorRep (Fin 1) ℚ ⟨_, shear_mem⟩ (Pi.single (Sum.inr 0) 1) (Sum.inl 0) = 1 := by
  rw [vectorRep_apply, mulVec_single_one]
  simp

/-- An action-level value of `SymplecticGroup.vectorFDRep`: the object's action of `J` sends `e₁`
to `e₂`, as the vector representation does. The trivial representation would fix `e₁`. -/
theorem vectorFDRep_J_e1 :
    (vectorFDRep (Fin 1) ℚ).ρ (symJ (Fin 1) ℚ) (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℚ) =
      (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℚ) :=
  vectorRep_J_e1

/-- The upper nilpotent matrix `[[0, 1], [0, 0]]` lies in `sp(2, ℚ)`, by the printed equation
`a + J aᵗ J⁻¹ = 0` (p. 127). Unlike `diag(1, -1)` it is not symmetric. -/
theorem upper_mem_sp :
    fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℚ) 1 0 0 ∈ LieAlgebra.Symplectic.sp (Fin 1) ℚ := by
  rw [LieAlgebra.Symplectic.mem_sp_iff, J_inv]
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add]

/-- Test for `LieAlgebra.Symplectic.vectorRep`: `[[0, 1], [0, 0]]` sends `e₂` to `e₁`, so the
first coordinate of the image is `1`. The zero morphism, the fallback, gives `0`. -/
theorem lie_vectorRep_upper_e2_inl :
    LieAlgebra.Symplectic.vectorRep (Fin 1) ℚ ⟨_, upper_mem_sp⟩ (Pi.single (Sum.inr 0) 1)
      (Sum.inl 0) = 1 := by
  rw [LieAlgebra.Symplectic.vectorRep_apply, mulVec_single_one]
  simp

/-- Tuba–Wenzl's clause, for every `N` over `ℂ`: the vector representation of `Sp(N)` (their
indexing; Kirillov's `Sp(2N)`) has dimension `2N`, read off as its character at the identity. -/
theorem vectorFDRep_character_one_fin (N : ℕ) :
    (vectorFDRep (Fin N) ℂ).character 1 = 2 * N := by
  rw [FDRep.char_one]
  change ((Module.finrank ℂ (Fin N ⊕ Fin N → ℂ) : ℕ) : ℂ) = 2 * N
  rw [finrank_vectorRep, Fintype.card_fin]
  norm_num

/-- The source's example (Tuba–Wenzl p. 14): the defining representation of `Sp(N)`, of dimension
`2N`, at `N = 2` over `ℂ` (Kirillov's `Sp(4, ℂ)` on `ℂ⁴`). Its character at the identity, its
dimension, is `2N = 4`. -/
theorem vectorFDRep_character_one_fin2_complex : (vectorFDRep (Fin 2) ℂ).character 1 = 4 := by
  rw [vectorFDRep_character_one_fin]
  norm_num

/-- Test for `SymplecticGroup.vectorFDRep`: the object's action of `J` sends `e₁` to `e₂`, so
the second coordinate of the image is `1`. The trivial representation, the fallback, fixes `e₁`
and gives `0` there; the zero object gives `0` too. -/
theorem vectorFDRep_J_e1_inr :
    ((vectorFDRep (Fin 1) ℚ).ρ (symJ (Fin 1) ℚ) (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℚ) :
      Fin 1 ⊕ Fin 1 → ℚ) (Sum.inr 0) = 1 := by
  rw [vectorFDRep_J_e1]
  simp

/-- At `n = 2` (`l = Fin 2`, Kirillov's `Sp(4, ℝ)`; coordinates `e₁ = Sum.inl 0`,
`e₂ = Sum.inl 1`, `e₃ = Sum.inr 0`, `e₄ = Sum.inr 1`), a matrix of determinant `1` outside the
symplectic group: the shear `A = [[1, S], [0, 1]]` with the non-symmetric block
`S = [[0, 1], [0, 0]]`. Its determinant is `1` (block triangular with identity blocks), and it
does not preserve `ω` (Kirillov's printed definition, §2.5, pdf p. 15):
`ω(A e₃, A e₄) = ω(e₃, e₁ + e₄) = -1`, while `ω(e₃, e₄) = 0`. At `n = 1` there is no such
matrix, since `Sp(2) = SL(2)`. -/
theorem shear_asymm_fin2_det_one_not_mem :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 0, 0] 0 1).det = 1 ∧
      fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 0, 0] 0 1 ∉
        symplecticGroup (Fin 2) ℝ := by
  refine ⟨by rw [det_fromBlocks_zero₂₁]; simp, ?_⟩
  rw [mem_iff_symplecticForm]
  intro h
  have h1 := h (Sum.elim ![0, 0] ![1, 0]) (Sum.elim ![0, 0] ![0, 1])
  simp only [symplecticForm_eq_sum, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    one_mulVec, zero_mulVec, zero_add, Pi.add_apply, Function.comp_apply,
    Fin.sum_univ_two] at h1
  norm_num [mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- At `n = 2`, a member of `Sp(4, ℝ)` that mixes the two symplectic pairs: the shear
`[[1, S], [0, 1]]` with the symmetric block `S = [[0, 1], [1, 0]]`, proved through the printed
definition `ω(Ax, Ay) = ω(x, y)` (§2.5, pdf p. 15). -/
theorem shear_symm_fin2_mem :
    fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 1, 0] 0 1 ∈ symplecticGroup (Fin 2) ℝ := by
  rw [mem_iff_symplecticForm]
  intro x y
  simp only [symplecticForm_eq_sum, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    one_mulVec, zero_mulVec, zero_add, Pi.add_apply, Function.comp_apply, Fin.sum_univ_two]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
    Function.comp_apply]
  ring

/-- The member `[[1, S], [0, 1]]`, `S = [[0, 1], [1, 0]]`, of `Sp(4, ℝ)` acts on the left on
column vectors: it sends `e₄` to `e₁ + e₄`, so the first coordinate of the image is `1`. -/
theorem vectorRep_shear_symm_fin2_e4_inl :
    vectorRep (Fin 2) ℝ ⟨_, shear_symm_fin2_mem⟩ (Pi.single (Sum.inr 1) 1) (Sum.inl 0) = 1 := by
  rw [vectorRep_apply, mulVec_single_one]
  simp

/-- At `n = 2`, a trace-zero matrix outside `sp(4, ℝ)`: `[[0, S], [0, 0]]` with the
non-symmetric block `S = [[0, 1], [0, 0]]`. By the printed equation `a + J aᵗ J⁻¹ = 0`
(App. C.3, pdf p. 127), `a + J aᵗ J⁻¹ = [[0, S - Sᵗ], [0, 0]]`, whose `(e₁, e₄)` entry is `1`.
At `n = 1` there is no such matrix, since `sp(2) = sl(2)`. -/
theorem upper_asymm_fin2_trace_zero_not_mem_sp :
    trace (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 0, 0] 0 0) = 0 ∧
      fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 0, 0] 0 0 ∉
        LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  refine ⟨by simp [trace, Fintype.sum_sum_type], ?_⟩
  rw [LieAlgebra.Symplectic.mem_sp_iff, J_inv]
  intro h
  have h1 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 1)
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg] at h1

/-- At `n = 2`, a member of `sp(4, ℝ)` that mixes the two symplectic pairs: `[[0, S], [0, 0]]`
with the symmetric block `S = [[0, 1], [1, 0]]`, by the printed equation `a + J aᵗ J⁻¹ = 0`
(App. C.3, pdf p. 127). -/
theorem upper_symm_fin2_mem_sp :
    fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 1, 0] 0 0 ∈
      LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  rw [LieAlgebra.Symplectic.mem_sp_iff, J_inv]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

/-- The printed formula of the form, `ω(x, y) = Σᵢ (xᵢ yᵢ₊ₙ − yᵢ xᵢ₊ₙ)`, and its description
`ω(x, y) = (Jx, y)` through the dot product, for every index type and every commutative ring. -/
theorem symplecticForm_eq_sum_and_dotProduct (l R : Type*) [DecidableEq l] [Fintype l]
    [CommRing R] (x y : l ⊕ l → R) :
    symplecticForm l R x y =
        ∑ i, (x (Sum.inl i) * y (Sum.inr i) - y (Sum.inl i) * x (Sum.inr i)) ∧
      symplecticForm l R x y = (J l R *ᵥ x) ⬝ᵥ y :=
  ⟨symplecticForm_eq_sum x y, symplecticForm_apply x y⟩

/-- The form is alternating: `ω(x, x) = 0`. -/
theorem symplecticForm_isAlt (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R] :
    (symplecticForm l R).IsAlt := by
  intro x
  rw [symplecticForm_eq_sum]
  exact Finset.sum_eq_zero fun i _ => sub_self _

/-- The form is skew-symmetric: `ω(y, x) = -ω(x, y)`. -/
theorem symplecticForm_swap (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R]
    (x y : l ⊕ l → R) : symplecticForm l R y x = -symplecticForm l R x y := by
  rw [symplecticForm_eq_sum, symplecticForm_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm

/-- The form is nondegenerate, over every commutative ring: its matrix `Jᵀ` is invertible. -/
theorem symplecticForm_nondegenerate (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R] :
    (symplecticForm l R).Nondegenerate := by
  refine Matrix.Nondegenerate.toBilin' (.of_det_mem_nonZeroDivisors ?_)
  rw [det_transpose]
  exact (isUnit_det_J l R).mem_nonZeroDivisors

/-- The standard basis is a symplectic basis: `ω(eᵢ, eⱼ₊ₙ) = δᵢⱼ`, and `ω` vanishes on two
vectors of the first half and on two vectors of the second half. -/
theorem symplecticForm_single (l R : Type*) [DecidableEq l] [Fintype l] [CommRing R] (i j : l) :
    symplecticForm l R (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr j) 1) =
        (if i = j then 1 else 0) ∧
      symplecticForm l R (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inl j) 1) = 0 ∧
      symplecticForm l R (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inr j) 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [symplecticForm, Matrix.toBilin'_single, transpose_apply, J, fromBlocks_apply₂₁,
      Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  · rw [symplecticForm, Matrix.toBilin'_single, transpose_apply, J, fromBlocks_apply₁₁,
      Matrix.zero_apply]
  · rw [symplecticForm, Matrix.toBilin'_single, transpose_apply, J, fromBlocks_apply₂₂,
      Matrix.zero_apply]

/-- A value over `ℂ` for `N = 2`: with `x = (1, i, 0, 2)` and `y = (0, 1, 3, 1)`,
`ω(x, y) = (1 · 3 − 0 · 0) + (i · 1 − 1 · 2) = 1 + i`. -/
theorem symplecticForm_value_complex :
    symplecticForm (Fin 2) ℂ (Sum.elim ![1, Complex.I] ![0, 2]) (Sum.elim ![0, 1] ![3, 1]) =
      1 + Complex.I := by
  rw [symplecticForm_eq_sum]
  simp [Fin.sum_univ_two]
  ring

/-- The symplectic group of Mathlib, on which the vector representation is defined, is the group
of the matrices that preserve `ω`: the description of `Sp(N)` in the source. -/
theorem mem_symplecticGroup_iff_symplecticForm (l R : Type*) [DecidableEq l] [Fintype l]
    [CommRing R] (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    A ∈ symplecticGroup l R ↔
      ∀ x y, symplecticForm l R (A *ᵥ x) (A *ᵥ y) = symplecticForm l R x y :=
  mem_iff_symplecticForm

/-- The vector representation acts by left multiplication of column vectors, `A · v = A v`. -/
theorem vectorFDRep_ρ_apply (l R : Type) [DecidableEq l] [Fintype l] [CommRing R]
    (g : symplecticGroup l R) (v : l ⊕ l → R) :
    ((vectorFDRep l R).ρ g (v : l ⊕ l → R) : l ⊕ l → R) =
      (g : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ v :=
  vectorRep_apply g v

/-- The group acts on the vector representation by isometries of `ω`. -/
theorem symplecticForm_vectorFDRep (l R : Type) [DecidableEq l] [Fintype l] [CommRing R]
    (g : symplecticGroup l R) (x y : l ⊕ l → R) :
    symplecticForm l R ((vectorFDRep l R).ρ g (x : l ⊕ l → R) : l ⊕ l → R)
        ((vectorFDRep l R).ρ g (y : l ⊕ l → R) : l ⊕ l → R) =
      symplecticForm l R x y :=
  symplecticForm_vectorRep g x y

/-- The vector representation is faithful. -/
theorem vectorFDRep_ρ_injective (l R : Type) [DecidableEq l] [Fintype l] [CommRing R] :
    Function.Injective (vectorFDRep l R).ρ :=
  vectorRep_injective

/-- The object's action of the shear `[[1, 1], [0, 1]]` sends `e₂` to `e₁ + e₂`; the
contragredient representation, in which `g` acts by the transpose of `g⁻¹`, would fix `e₂`. -/
theorem vectorFDRep_shear_e2 :
    ((vectorFDRep (Fin 1) ℚ).ρ ⟨_, shear_mem⟩
        (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℚ) : Fin 1 ⊕ Fin 1 → ℚ) =
      Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inr 0) 1 :=
  vectorRep_shear_e2

/-- The vector representation of the symplectic group is the vector representation
`FDRep.vector` of a monoid of matrices, for the inclusion of the symplectic group. -/
theorem vectorFDRep_eq_vector (l K : Type) [DecidableEq l] [Fintype l] [Field K] :
    vectorFDRep l K = FDRep.vector (symplecticGroup l K).subtype :=
  rfl

end SymplecticVectorRepresentationTests
