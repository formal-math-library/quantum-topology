/-
Tests for the inertia and signature of real square matrices.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lemmas.Inertia.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.Signature

namespace Matrix.InertiaSanity

open Matrix

/-- Example. The diagonal matrix `diag(1, -1)` has one positive eigenvalue. -/
theorem posInertia_diag_one_neg_one : (diagonal ![(1 : ℝ), -1]).posInertia = 1 := by
  rw [posInertia_diagonal, Fintype.card_subtype]
  have : (Finset.univ.filter fun i : Fin 2 => 0 < ![(1 : ℝ), -1] i) = {0} := by
    ext i; fin_cases i <;> simp
  rw [this]; rfl

/-- Example. The diagonal matrix `diag(1, -1)` has one negative eigenvalue. -/
theorem negInertia_diag_one_neg_one : (diagonal ![(1 : ℝ), -1]).negInertia = 1 := by
  rw [negInertia_diagonal, Fintype.card_subtype]
  have : (Finset.univ.filter fun i : Fin 2 => ![(1 : ℝ), -1] i < 0) = {1} := by
    ext i; fin_cases i <;> simp
  rw [this]; rfl

/-- Value. The signature of `diag(1, -1)` is `0`. -/
theorem signature_diag_one_neg_one : (diagonal ![(1 : ℝ), -1]).signature = 0 := by
  unfold signature
  rw [posInertia_diag_one_neg_one, negInertia_diag_one_neg_one]; rfl

/-- Value. A zero eigenvalue is counted neither as positive nor as negative: `diag(0, 5, -3, 0)`
has inertia `(1, 1)`. -/
theorem inertia_diag_with_zeros :
    (diagonal ![(0 : ℝ), 5, -3, 0]).posInertia = 1 ∧ (diagonal ![(0 : ℝ), 5, -3, 0]).negInertia = 1 := by
  constructor
  · rw [posInertia_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 4 => 0 < ![(0 : ℝ), 5, -3, 0] i) = {1} := by
      ext i; fin_cases i <;> simp
    rw [this]; rfl
  · rw [negInertia_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 4 => ![(0 : ℝ), 5, -3, 0] i < 0) = {2} := by
      ext i; fin_cases i <;> simp
    rw [this]; rfl

/-- Value. The zero matrix has no positive and no negative eigenvalue, and signature `0`. -/
theorem inertia_zero (k : ℕ) :
    (0 : Matrix (Fin k) (Fin k) ℝ).posInertia = 0 ∧ (0 : Matrix (Fin k) (Fin k) ℝ).negInertia = 0
      ∧ (0 : Matrix (Fin k) (Fin k) ℝ).signature = 0 := by
  have h0 : (0 : Matrix (Fin k) (Fin k) ℝ) = diagonal fun _ => 0 := by simp
  have hp : (0 : Matrix (Fin k) (Fin k) ℝ).posInertia = 0 := by
    rw [h0, posInertia_diagonal, Fintype.card_subtype]; simp
  have hn : (0 : Matrix (Fin k) (Fin k) ℝ).negInertia = 0 := by
    rw [h0, negInertia_diagonal, Fintype.card_subtype]; simp
  refine ⟨hp, hn, ?_⟩
  unfold signature; rw [hp, hn]; rfl

/-- Value. The identity matrix of size `k` has signature `k`. -/
theorem signature_one (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ).signature = k := by
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) = diagonal fun _ => 1 := by simp
  unfold signature
  rw [h1, posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
  simp

/-- Value. The `1 × 1` matrices `(1)` and `(-1)`, the linking matrices of the unknots of framing
`+1` and `-1`, have signatures `1` and `-1`. -/
theorem signature_framed_unknot :
    (diagonal ![(1 : ℝ)]).signature = 1 ∧ (diagonal ![(-1 : ℝ)]).signature = -1 := by
  constructor
  · unfold signature
    rw [posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
    simp
  · unfold signature
    rw [posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
    simp

/-- Value. The hyperbolic plane `(0 1; 1 0)`, the linking matrix of the Hopf link with framings
`0`, has one positive and one negative eigenvalue, so signature `0`. -/
theorem inertia_hyperbolic :
    (!![(0 : ℝ), 1; 1, 0]).posInertia = 1 ∧ (!![(0 : ℝ), 1; 1, 0]).negInertia = 1
      ∧ (!![(0 : ℝ), 1; 1, 0]).signature = 0 := by
  have hH : (!![(0 : ℝ), 1; 1, 0]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 1; 1, -1]).det := by
    rw [det_fin_two_of]; norm_num
  have hcongr : (!![(1 : ℝ), 1; 1, -1])ᵀ * !![(0 : ℝ), 1; 1, 0] * !![(1 : ℝ), 1; 1, -1]
      = diagonal ![(2 : ℝ), -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hp : (!![(0 : ℝ), 1; 1, 0]).posInertia = 1 := by
    rw [← hH.posInertia_congr _ hP, hcongr, posInertia_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 2 => 0 < ![(2 : ℝ), -2] i) = {0} := by
      ext i; fin_cases i <;> simp
    rw [this]; rfl
  have hn : (!![(0 : ℝ), 1; 1, 0]).negInertia = 1 := by
    rw [← hH.negInertia_congr _ hP, hcongr, negInertia_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter fun i : Fin 2 => ![(2 : ℝ), -2] i < 0) = {1} := by
      ext i; fin_cases i <;> simp
    rw [this]; rfl
  refine ⟨hp, hn, ?_⟩
  unfold signature; rw [hp, hn]; rfl

/-- Value. The positive definite matrix `(2 1; 1 2)` has signature `2`. -/
theorem signature_two_one_one_two : (!![(2 : ℝ), 1; 1, 2]).signature = 2 := by
  have hH : (!![(2 : ℝ), 1; 1, 2]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), -1 / 2; 0, 1]).det := by
    rw [det_fin_two_of]; norm_num
  have hcongr : (!![(1 : ℝ), -1 / 2; 0, 1])ᵀ * !![(2 : ℝ), 1; 1, 2] * !![(1 : ℝ), -1 / 2; 0, 1]
      = diagonal ![(2 : ℝ), 3 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [← hH.signature_congr _ hP, hcongr]
  unfold signature
  rw [posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin 2 => 0 < ![(2 : ℝ), 3 / 2] i) = Finset.univ := by
    ext i; fin_cases i <;> simp
  have h2 : (Finset.univ.filter fun i : Fin 2 => ![(2 : ℝ), 3 / 2] i < 0) = ∅ := by
    ext i; fin_cases i <;> norm_num
  rw [h1, h2]; simp

/-- Value. The negative definite matrix `(-4 1; 1 -4)` has signature `-2`. -/
theorem signature_neg_four : (!![(-4 : ℝ), 1; 1, -4]).signature = -2 := by
  have hH : (!![(-4 : ℝ), 1; 1, -4]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 1; 1, -1]).det := by
    rw [det_fin_two_of]; norm_num
  have hcongr : (!![(1 : ℝ), 1; 1, -1])ᵀ * !![(-4 : ℝ), 1; 1, -4] * !![(1 : ℝ), 1; 1, -1]
      = diagonal ![(-6 : ℝ), -10] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [← hH.signature_congr _ hP, hcongr]
  unfold signature
  rw [posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin 2 => 0 < ![(-6 : ℝ), -10] i) = ∅ := by
    ext i; fin_cases i <;> simp
  have h2 : (Finset.univ.filter fun i : Fin 2 => ![(-6 : ℝ), -10] i < 0) = Finset.univ := by
    ext i; fin_cases i <;> simp
  rw [h1, h2]; simp

/-- Value. The symmetric matrix with rows `(6, 2, 0)`, `(2, 0, 0)`, `(0, 0, -1)`, of determinant
`4`, has one positive and two negative eigenvalues, and signature `-1`. -/
theorem inertia_six_two_zero :
    (!![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1]).posInertia = 1 ∧
      (!![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1]).negInertia = 2 ∧
      (!![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1]).signature = -1 := by
  have hH : (!![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), -1 / 3, 0; 0, 1, 0; 0, 0, 1]).det := by
    rw [det_fin_three]; simp
  have hcongr : (!![(1 : ℝ), -1 / 3, 0; 0, 1, 0; 0, 0, 1])ᵀ * !![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1] *
      !![(1 : ℝ), -1 / 3, 0; 0, 1, 0; 0, 0, 1] = diagonal ![(6 : ℝ), -2 / 3, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have h1 : (Finset.univ.filter fun i : Fin 3 => 0 < ![(6 : ℝ), -2 / 3, -1] i) = {0} := by
    ext i; fin_cases i <;> simp
  have h2 : (Finset.univ.filter fun i : Fin 3 => ![(6 : ℝ), -2 / 3, -1] i < 0) = {1, 2} := by
    ext i; fin_cases i <;> simp
    norm_num
  have hp : (!![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1]).posInertia = 1 := by
    rw [← hH.posInertia_congr _ hP, hcongr, posInertia_diagonal, Fintype.card_subtype, h1]; rfl
  have hn : (!![(6 : ℝ), 2, 0; 2, 0, 0; 0, 0, -1]).negInertia = 2 := by
    rw [← hH.negInertia_congr _ hP, hcongr, negInertia_diagonal, Fintype.card_subtype, h2]; rfl
  refine ⟨hp, hn, ?_⟩
  unfold signature; rw [hp, hn]; rfl

/-- Degenerate case. A rotation by a quarter turn is not symmetric and has no real eigenvalue:
both counts vanish. -/
theorem inertia_rotation :
    (!![(0 : ℝ), -1; 1, 0]).posInertia = 0 ∧ (!![(0 : ℝ), -1; 1, 0]).negInertia = 0 := by
  have hroots : (!![(0 : ℝ), -1; 1, 0]).charpoly.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hx' := (Polynomial.mem_roots'.1 hx).2
    rw [Polynomial.IsRoot.def, charpoly_fin_two] at hx'
    simp [Matrix.trace_fin_two_of, det_fin_two_of] at hx'
    nlinarith [sq_nonneg x]
  unfold posInertia negInertia
  rw [hroots]; simp

/-- Degenerate case. Eigenvalues that are not real are not counted, whatever the sign of their
real part: the matrix with rows `(1, -1)` and `(1, 1)` has the eigenvalues `1 ± i` and positive
inertia `0`, and its negative, with the eigenvalues `-1 ± i`, has negative inertia `0`. -/
theorem inertia_complex_eigenvalues :
    (!![(1 : ℝ), -1; 1, 1]).posInertia = 0 ∧ (!![(-1 : ℝ), 1; -1, -1]).negInertia = 0 := by
  have hp : (!![(1 : ℝ), -1; 1, 1]).charpoly.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hx' := (Polynomial.mem_roots'.1 hx).2
    rw [Polynomial.IsRoot.def, charpoly_fin_two] at hx'
    simp [Matrix.trace_fin_two_of, det_fin_two_of] at hx'
    nlinarith [sq_nonneg (x - 1)]
  have hn : (!![(-1 : ℝ), 1; -1, -1]).charpoly.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hx' := (Polynomial.mem_roots'.1 hx).2
    rw [Polynomial.IsRoot.def, charpoly_fin_two] at hx'
    simp [Matrix.trace_fin_two_of, det_fin_two_of] at hx'
    nlinarith [sq_nonneg (x + 1)]
  unfold posInertia negInertia
  rw [hp, hn]; simp

/-- Value. The multiplicity is that of the root: a Jordan block of size two has its one eigenvalue
twice, although the eigenvectors form a line. -/
theorem inertia_jordan_block :
    (!![(1 : ℝ), 1; 0, 1]).posInertia = 2 ∧ (!![(-1 : ℝ), 1; 0, -1]).negInertia = 2 := by
  have h (a : ℝ) : (!![a, 1; 0, a]).charpoly.roots = {a, a} := by
    have hc : (!![a, 1; 0, a]).charpoly =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) := by
      rw [charpoly_fin_two]
      simp only [trace_fin_two_of, det_fin_two_of, Polynomial.C_add, Polynomial.C_sub,
        Polynomial.C_mul, Polynomial.C_0]
      ring
    rw [hc, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero a)), Polynomial.roots_X_sub_C]
    rfl
  simp [posInertia, negInertia, h, Multiset.filter_singleton]

/-- Property. For a symmetric matrix the positive (negative) inertia is the number of positive
(negative) eigenvalues of the spectral decomposition. -/
theorem inertia_eq_card_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) :
    B.posInertia = Fintype.card {i // 0 < hB.eigenvalues i}
      ∧ B.negInertia = Fintype.card {i // hB.eigenvalues i < 0} :=
  ⟨posInertia_eq_card_of_isHermitian hB, negInertia_eq_card_of_isHermitian hB⟩

/-- Property. The positive inertia of a symmetric matrix is the largest dimension of a subspace
on which its quadratic form is positive definite. -/
theorem posInertia_isGreatest {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) :
    IsGreatest {d | ∃ W : Submodule ℝ (n → ℝ), Module.finrank ℝ W = d ∧
      ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ B *ᵥ v} B.posInertia := by
  refine ⟨hB.exists_finrank_eq_posInertia, ?_⟩
  rintro d ⟨W, rfl, hW⟩
  exact hB.finrank_le_posInertia W hW

/-- Property (Sylvester's law of inertia). Congruent symmetric matrices have the same inertia
and the same signature. -/
theorem sylvester {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    (Pᵀ * B * P).posInertia = B.posInertia ∧ (Pᵀ * B * P).negInertia = B.negInertia
      ∧ (Pᵀ * B * P).signature = B.signature :=
  ⟨hB.posInertia_congr P hP, hB.negInertia_congr P hP, hB.signature_congr P hP⟩

/-- Property. Changing the sign of the matrix exchanges the two counts and negates the
signature. -/
theorem inertia_neg {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    (-B).posInertia = B.negInertia ∧ (-B).negInertia = B.posInertia
      ∧ (-B).signature = -B.signature :=
  ⟨(negInertia_eq_posInertia_neg B).symm, (posInertia_eq_negInertia_neg B).symm, signature_neg B⟩

/-- Property. The two counts add up to at most the size of the matrix. -/
theorem inertia_le_card {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    B.posInertia + B.negInertia ≤ Fintype.card n :=
  posInertia_add_negInertia_le B

/-- Property. For a symmetric matrix `B` the positive and the negative inertia are the invariants
`sigPos` and `sigNeg` of Mathlib for the quadratic form `x ↦ xᵀ B x`: the largest dimensions of
subspaces on which the form is positive, respectively negative, definite. -/
theorem inertia_eq_sigPos_sigNeg {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) :
    B.posInertia = sigPos (Matrix.toQuadraticForm' B)
      ∧ B.negInertia = sigNeg (Matrix.toQuadraticForm' B) := by
  have key : ∀ C : Matrix n n ℝ, C.IsHermitian →
      C.posInertia = sigPos (Matrix.toQuadraticForm' C) := by
    intro C hC
    have happ : ∀ x : n → ℝ, Matrix.toQuadraticForm' C x = x ⬝ᵥ C *ᵥ x := fun x => by
      simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
    apply le_antisymm
    · obtain ⟨W, hdim, hW⟩ := hC.exists_finrank_eq_posInertia
      rw [← hdim]
      apply le_sigPos_of_posDef
      intro x hx
      have hx' : (x : n → ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
      simpa [happ] using hW x x.2 hx'
    · obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (Matrix.toQuadraticForm' C)
      rw [← hdim]
      apply hC.finrank_le_posInertia
      intro v hv hv0
      simpa [happ] using hV ⟨v, hv⟩ (fun h => hv0 (congrArg Subtype.val h))
  refine ⟨key B hB, ?_⟩
  rw [negInertia_eq_posInertia_neg, key (-B) hB.neg, ← sigPos_neg]
  congr 1
  ext x
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- Property. A symmetric matrix is positive definite exactly when its signature is its size,
that is, when all its eigenvalues are positive, and negative definite exactly when its signature
is minus its size. -/
theorem signature_eq_card_iff_posDef {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) :
    (B.signature = Fintype.card n ↔ B.PosDef) ∧
      (B.signature = -(Fintype.card n : ℤ) ↔ (-B).PosDef) := by
  have key : ∀ C : Matrix n n ℝ, C.IsHermitian → (C.signature = Fintype.card n ↔ C.PosDef) := by
    intro C hC
    have hle := posInertia_add_negInertia_le C
    rw [hC.posDef_iff_eigenvalues_pos]
    unfold signature
    constructor
    · intro h
      have hp : C.posInertia = Fintype.card n := by omega
      rw [posInertia_eq_card_of_isHermitian hC] at hp
      intro i
      by_contra hi
      have hlt : Fintype.card {i // 0 < hC.eigenvalues i} < Fintype.card n :=
        Fintype.card_subtype_lt hi
      omega
    · intro h
      have hp : C.posInertia = Fintype.card n := by
        rw [posInertia_eq_card_of_isHermitian hC]
        exact Fintype.card_of_subtype Finset.univ fun i => by simpa using h i
      omega
  refine ⟨key B hB, ?_⟩
  rw [← key (-B) hB.neg, signature_neg]
  constructor <;> intro h <;> omega

/-- Property. A complex Hermitian matrix `A + iB` of size `n` acts on `ℂⁿ = ℝⁿ ⊕ ℝⁿ` through the
real symmetric matrix with rows `(A, -B)` and `(B, A)`.  Its number of positive minus its number of
negative eigenvalues is half the signature of that real matrix. -/
theorem signature_fromBlocks_re_im {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (fromBlocks (H.map Complex.re) (-H.map Complex.im) (H.map Complex.im)
        (H.map Complex.re)).signature =
      2 * ((Fintype.card {i // 0 < hH.eigenvalues i} : ℤ) -
        Fintype.card {i // hH.eigenvalues i < 0}) := by
  set R := fromBlocks (H.map Complex.re) (-H.map Complex.im) (H.map Complex.im) (H.map Complex.re)
  let P : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 1 (-(Complex.I • 1)) (Complex.I • 1)
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := (2 : ℂ)⁻¹ • fromBlocks 1 (Complex.I • 1) 1 (-(Complex.I • 1))
  have hPQ : P * Q = 1 := by
    simp only [P, Q, Matrix.mul_smul, fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [Matrix.one_apply, h, Matrix.smul_apply] <;> norm_num
  have hR : R.map (algebraMap ℝ ℂ) = P * fromBlocks H 0 0 Hᵀ * Q := by
    simp only [P, Q, Matrix.mul_smul, fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      have hre := congrArg Complex.re (hH.apply i j) <;>
      have him := congrArg Complex.im (hH.apply i j) <;>
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at hre him <;>
      apply Complex.ext <;> simp [R, hre, ← him] <;> ring
  have hchar : R.charpoly = (∏ i, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) ^ 2 := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [← charpoly_map, hR]
    have h : (P * fromBlocks H 0 0 Hᵀ * P⁻¹).charpoly = (fromBlocks H 0 0 Hᵀ).charpoly :=
      charpoly_units_conj ⟨P, Q, hPQ, mul_eq_one_comm.1 hPQ⟩ _
    rw [inv_eq_right_inv hPQ] at h
    rw [h, charpoly_fromBlocks_zero₁₂, charpoly_transpose, hH.charpoly_eq, sq]
    simp [Polynomial.map_mul, Polynomial.map_prod]
  have hroots : R.charpoly.roots = 2 • Finset.univ.val.map hH.eigenvalues := by
    rw [hchar, Polynomial.roots_pow, Finset.prod]
    conv_rhs => rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map hH.eigenvalues),
      Multiset.map_map]
    rfl
  unfold signature posInertia negInertia
  rw [hroots, Fintype.card_subtype, Fintype.card_subtype]
  simp only [Multiset.filter_nsmul, Multiset.card_nsmul, Multiset.filter_map, Multiset.card_map]
  push_cast
  rw [mul_sub]
  rfl

end Matrix.InertiaSanity
