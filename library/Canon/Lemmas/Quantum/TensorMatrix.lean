import Canon.Quantum.Pauli
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Matrices and basis vectors on a register of qubits

For a family of `2 × 2` complex matrices `u j`, one for each qubit `j` of a register, the matrix
`Quantum.tensorMatrix u` has the entry `∏ j, u j (x j) (y j)` at the bit strings `(x, y)`: it is the
matrix of the tensor product `⊗_j u_j` in the basis of bit strings. This file

* proves that `tensorMatrix` is multiplicative in `u` and compatible with adjoints, and computes it
  when `u` differs from the identity at one qubit only;
* names the three Pauli matrices with rows and columns indexed by the bits;
* shows that conjugating the operator of a matrix by a permutation of the coordinates reindexes the
  matrix;
* shows that the Pauli operators on one qubit of a register have the matrices of one-qubit product
  operators, and computes them on the basis vectors;
* gives two spin rotations in `SU(2)` and their action on the Pauli matrices.
-/

namespace Quantum

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the product operator `⊗_j u_j` in the basis of bit strings. -/
def tensorMatrix (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y => ∏ j, u j (x j) (y j)

omit [DecidableEq ι] in
/-- The entries of the matrix of a product operator. -/
theorem tensorMatrix_apply (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (x y : ι → ZMod 2) :
    tensorMatrix u x y = ∏ j, u j (x j) (y j) := rfl

/-- The matrix of a product operator is multiplicative in the family of one-qubit matrices. -/
theorem tensorMatrix_mul (u v : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorMatrix u * tensorMatrix v = tensorMatrix (fun j => u j * v j) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix_apply]
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- The product operator of the identity matrices has the identity matrix. -/
theorem tensorMatrix_one :
    tensorMatrix (fun _ : ι => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext x y
  simp only [tensorMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

omit [DecidableEq ι] in
/-- The conjugate transpose of the matrix of a product operator. -/
theorem tensorMatrix_conjTranspose (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorMatrix u)ᴴ = tensorMatrix (fun j => (u j)ᴴ) := by
  ext x y
  simp [tensorMatrix_apply, Matrix.conjTranspose_apply]

/-- The matrix entries of an operator acting on one qubit: the entry of the one-qubit matrix at the
bits of that qubit when all the other bits agree, and zero otherwise. -/
theorem tensorMatrix_update_one_apply (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ)
    (x y : ι → ZMod 2) :
    tensorMatrix (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e m) x y =
      if ∀ j, j ≠ e → x j = y j then m (x e) (y e) else 0 := by
  rw [tensorMatrix_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
    Function.update_self]
  have h : ∀ j ∈ Finset.univ.erase e,
      Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e m j (x j) (y j) =
        if x j = y j then 1 else 0 := by
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_boole]
  by_cases hxy : ∀ j, j ≠ e → x j = y j
  · rw [if_pos hxy, if_pos (fun j hj => hxy j (Finset.ne_of_mem_erase hj)), mul_one]
  · rw [if_neg hxy, if_neg, mul_zero]
    intro h'
    exact hxy fun j hj => h' j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-! ## The Pauli matrices -/

/-- The Pauli matrix `σˣ`, with rows and columns indexed by the bits. -/
def sigmaX : Matrix (ZMod 2) (ZMod 2) ℂ := (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The Pauli matrix `σʸ`, with rows and columns indexed by the bits. -/
def sigmaY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The Pauli matrix `σᶻ`, with rows and columns indexed by the bits. -/
def sigmaZ : Matrix (ZMod 2) (ZMod 2) ℂ := (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The entries of `σˣ`. -/
theorem sigmaX_apply (a b : ZMod 2) : sigmaX a b = if a = b + 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The entries of `σʸ`. -/
theorem sigmaY_apply (a b : ZMod 2) :
    sigmaY a b = if a = b + 1 then (if b = 0 then Complex.I else -Complex.I) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The entries of `σᶻ`. -/
theorem sigmaZ_apply (a b : ZMod 2) :
    sigmaZ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

omit [Fintype ι] in
/-- Two bit strings differ by a change `c` of the bit at `e` exactly when they agree elsewhere and
their bits at `e` differ by `c`. -/
theorem eq_add_single_iff (x y : ι → ZMod 2) (e : ι) (c : ZMod 2) :
    x = y + Pi.single e c ↔ (∀ j, j ≠ e → x j = y j) ∧ x e = y e + c := by
  constructor
  · rintro rfl
    refine ⟨fun j hj => by simp [Pi.single_eq_of_ne hj], by simp⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j = e
    · subst hj; simp [h2]
    · simp [Pi.single_eq_of_ne hj, h1 j hj]

/-! ## Permutations of the coordinates -/

omit [Fintype ι] [DecidableEq ι] in
/-- Conjugating the operator of a square matrix by the permutation of the coordinates along an
equivalence `φ` of index types gives the operator of the matrix reindexed along `φ`. -/
theorem conj_piLpCongrLeft_toEuclideanCLM {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (φ : m ≃ n) (M : Matrix m m ℂ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ φ).toContinuousLinearEquiv.conjContinuousAlgEquiv
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex φ φ M) := by
  ext v z
  simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv φ _ _ (fun x => ?_)
  have h3 : ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ φ).toContinuousLinearEquiv.symm v) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ φ.symm) v := by
    rw [← LinearIsometryEquiv.piLpCongrLeft_symm]; rfl
  rw [h3, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]

end Quantum

/-!
## The Pauli operators have the matrices of one-qubit product operators

The Pauli operators `σˣ`, `σʸ`, `σᶻ` on the qubit `e` of a register are the operators whose matrix
in the basis of bit strings is the tensor product of the Pauli matrix at the qubit `e` with the
identity matrices at all the other qubits.
-/

namespace Quantum

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of `σˣ` on the qubit `e` is the matrix `σˣ` at `e` tensored with identities. -/
theorem pauliX_eq_toEuclideanCLM_tensorMatrix (e : ι) :
    pauliX e = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (tensorMatrix (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e sigmaX)) := by
  unfold pauliX
  congr 1
  ext x y
  rw [Matrix.of_apply, tensorMatrix_update_one_apply, sigmaX_apply]
  simp only [eq_add_single_iff, ite_and]

/-- The matrix of `σʸ` on the qubit `e` is the matrix `σʸ` at `e` tensored with identities. -/
theorem pauliY_eq_toEuclideanCLM_tensorMatrix (e : ι) :
    pauliY e = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (tensorMatrix (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e sigmaY)) := by
  unfold pauliY
  congr 1
  ext x y
  rw [Matrix.of_apply, tensorMatrix_update_one_apply, sigmaY_apply]
  simp only [eq_add_single_iff, ite_and]

/-- The matrix of `σᶻ` on the qubit `e` is the matrix `σᶻ` at `e` tensored with identities. -/
theorem pauliZ_eq_toEuclideanCLM_tensorMatrix (e : ι) :
    pauliZ e = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (tensorMatrix (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e sigmaZ)) := by
  unfold pauliZ
  congr 1
  ext x y
  rw [tensorMatrix_update_one_apply, sigmaZ_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases h : ∀ j, j ≠ e → x j = y j
    · have hne : x e ≠ y e := fun he => hxy (funext fun j => by
        by_cases hj : j = e
        · subst hj; exact he
        · exact h j hj)
      simp [hne]
    · simp [h]

end Quantum

/-!
## The Pauli operators on basis vectors

The three Pauli operators on one qubit of a register send the basis vector of a bit string to a
multiple of a basis vector. The formulas are stated for an arbitrary amplitude, so that they can be
applied one after the other to evaluate a product of Pauli operators on a basis vector. Operators
on a register are determined by their values on the basis vectors.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of a matrix sends a multiple of a basis vector to the multiple of the
corresponding column. -/
theorem toEuclideanCLM_single_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (y : n) (c : ℂ) (x : n) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single y c)).ofLp x = M x y * c := by
  rw [Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single]
  simp [mul_comm]

omit [Fintype ι] in
/-- Flipping the bit `e` twice gives back the bit string. -/
theorem add_single_add_single (x : ι → ZMod 2) (e : ι) :
    x + Pi.single e 1 + Pi.single e 1 = x := by
  rw [add_assoc, ZModModule.add_self, add_zero]

omit [DecidableEq ι] in
/-- The opposite of a multiple of a basis vector. -/
theorem neg_single (x : ι → ZMod 2) (c : ℂ) :
    -EuclideanSpace.single x c = EuclideanSpace.single x (-c) :=
  (PiLp.single_neg 2 x).symm

/-- `σˣ` on the qubit `e` flips the bit `e` of a basis vector. -/
theorem pauliX_single (e : ι) (x : ι → ZMod 2) (c : ℂ) :
    pauliX e (EuclideanSpace.single x c) = EuclideanSpace.single (x + Pi.single e 1) c := by
  ext y
  rw [pauliX, toEuclideanCLM_single_apply, Matrix.of_apply, PiLp.single_apply]
  by_cases h : y = x + Pi.single e 1
  · rw [if_pos h, if_pos h, one_mul]
  · rw [if_neg h, if_neg h, zero_mul]

/-- `σʸ` on the qubit `e` flips the bit `e` of a basis vector and multiplies it by `i` if that bit
was `0` and by `-i` if it was `1`. -/
theorem pauliY_single (e : ι) (x : ι → ZMod 2) (c : ℂ) :
    pauliY e (EuclideanSpace.single x c) =
      EuclideanSpace.single (x + Pi.single e 1)
        ((if x e = 0 then Complex.I else -Complex.I) * c) := by
  ext y
  rw [pauliY, toEuclideanCLM_single_apply, Matrix.of_apply, PiLp.single_apply]
  by_cases h : y = x + Pi.single e 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_mul]

/-- `σᶻ` on the qubit `e` multiplies a basis vector by `1` if its bit `e` is `0` and by `-1` if
it is `1`. -/
theorem pauliZ_single (e : ι) (x : ι → ZMod 2) (c : ℂ) :
    pauliZ e (EuclideanSpace.single x c) =
      EuclideanSpace.single x ((if x e = 0 then 1 else -1) * c) := by
  ext y
  rw [pauliZ, toEuclideanCLM_single_apply, Matrix.diagonal_apply, PiLp.single_apply]
  by_cases h : y = x
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h, zero_mul]

/-- Two operators from a register to a normed space that agree on the basis vectors are equal. -/
theorem ext_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] F}
    (h : ∀ x : ι → ZMod 2, A (EuclideanSpace.single x 1) = B (EuclideanSpace.single x 1)) :
    A = B := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.ext fun x => ?_
  simpa using h x

end Quantum

/-!
## Two spin rotations and their action on the Pauli matrices

Conjugation by an element of `SU(2)` rotates the vector of Pauli matrices. This file gives the
quarter turn about the `z` axis, which carries `σʸ` to `σˣ` and fixes `σᶻ`, and the third of a turn
about the diagonal axis, which carries `σᶻ` to `σˣ` and `σʸ` to `σᶻ`.
-/

namespace Quantum

open Matrix Complex

/-- The quarter turn about the `z` axis, `diag((1 + i)/√2, (1 - i)/√2)`, as a `2 × 2` matrix with
rows and columns indexed by the bits. -/
noncomputable def quarterTurnZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (!![(1 + I) / Real.sqrt 2, 0; 0, (1 - I) / Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The third of a turn about the axis `(1, 1, 1)`, the matrix `(1 - i (σˣ + σʸ + σᶻ)) / 2`, with
rows and columns indexed by the bits. -/
noncomputable def thirdTurnDiagonal : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (!![(1 - I) / 2, (-1 - I) / 2; (1 - I) / 2, (1 + I) / 2] : Matrix (Fin 2) (Fin 2) ℂ)

private theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt_two_sq
  rw [h] at this
  norm_num at this

private theorem thirdTurn_mem_fin :
    (!![(1 - I) / 2, (-1 - I) / 2; (1 - I) / 2, (1 + I) / 2] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf
  · simp [Matrix.det_fin_two]
    ring_nf; simp [Complex.I_sq]; ring_nf

private theorem thirdTurn_conj_Z_fin :
    (!![(1 - I) / 2, (-1 - I) / 2; (1 - I) / 2, (1 + I) / 2] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, 0; 0, -1] *
        star (!![(1 - I) / 2, (-1 - I) / 2; (1 - I) / 2, (1 + I) / 2] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

private theorem thirdTurn_conj_Y_fin :
    (!![(1 - I) / 2, (-1 - I) / 2; (1 - I) / 2, (1 + I) / 2] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![0, -I; I, 0] *
        star (!![(1 - I) / 2, (-1 - I) / 2; (1 - I) / 2, (1 + I) / 2] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem quarterTurn_mem_fin :
    (!![(1 + I) / Real.sqrt 2, 0; 0, (1 - I) / Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h2 := sqrt_two_sq
  have h0 := sqrt_two_ne_zero
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · field_simp
      rw [h2]; ring_nf; simp; norm_num
    · field_simp
      rw [h2]; ring_nf; simp; norm_num
  · simp [Matrix.det_fin_two]
    field_simp
    rw [h2]; ring_nf; simp; norm_num

private theorem quarterTurn_conj_Y_fin :
    (!![(1 + I) / Real.sqrt 2, 0; 0, (1 - I) / Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![0, -I; I, 0] *
        star (!![(1 + I) / Real.sqrt 2, 0; 0, (1 - I) / Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, 1; 1, 0] := by
  have h2 := sqrt_two_sq
  have h0 := sqrt_two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · field_simp
    rw [h2]; ring_nf; simp
  · field_simp
    rw [h2]; ring_nf; simp

private theorem quarterTurn_conj_Z_fin :
    (!![(1 + I) / Real.sqrt 2, 0; 0, (1 - I) / Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, 0; 0, -1] *
        star (!![(1 + I) / Real.sqrt 2, 0; 0, (1 - I) / Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 0; 0, -1] := by
  have h2 := sqrt_two_sq
  have h0 := sqrt_two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · field_simp
    rw [h2]; ring_nf; simp; norm_num
  · field_simp
    rw [h2]; ring_nf; simp; norm_num

/-- The quarter turn about the `z` axis lies in `SU(2)`. -/
theorem quarterTurnZ_mem : quarterTurnZ ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ :=
  quarterTurn_mem_fin

/-- The third of a turn about the diagonal axis lies in `SU(2)`. -/
theorem thirdTurnDiagonal_mem : thirdTurnDiagonal ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ :=
  thirdTurn_mem_fin

/-- The quarter turn about the `z` axis carries `σʸ` to `σˣ`. -/
theorem quarterTurnZ_conj_sigmaY : quarterTurnZ * sigmaY * star quarterTurnZ = sigmaX :=
  quarterTurn_conj_Y_fin

/-- The quarter turn about the `z` axis fixes `σᶻ`. -/
theorem quarterTurnZ_conj_sigmaZ : quarterTurnZ * sigmaZ * star quarterTurnZ = sigmaZ :=
  quarterTurn_conj_Z_fin

/-- The third of a turn about the diagonal axis carries `σᶻ` to `σˣ`. -/
theorem thirdTurnDiagonal_conj_sigmaZ :
    thirdTurnDiagonal * sigmaZ * star thirdTurnDiagonal = sigmaX :=
  thirdTurn_conj_Z_fin

/-- The third of a turn about the diagonal axis carries `σʸ` to `σᶻ`. -/
theorem thirdTurnDiagonal_conj_sigmaY :
    thirdTurnDiagonal * sigmaY * star thirdTurnDiagonal = sigmaZ :=
  thirdTurn_conj_Y_fin

end Quantum
