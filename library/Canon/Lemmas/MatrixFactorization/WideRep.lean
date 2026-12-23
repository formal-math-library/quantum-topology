import Canon.Lemmas.MatrixFactorization.MatrixBaseChange
import Mathlib.Tactic.LinearCombination

/-!
# The matrix representation of a wide edge

For two variables `x_i`, `x_j` the ring `ℚ[x][t] / ((t - x_i)(t - x_j))` is free of rank two over
`ℚ[x]` with basis `1`, `t`.  Letting the variable `x_i` act by the multiplication by `t`, the
variable `x_j` by `x_i + x_j - t` and every other variable by itself makes it a graded matrix
representation of the polynomial ring over itself: the bimodule `R ⊗_{R^s} R` of the
transposition `s` of the two variables, in the basis `1 ⊗ 1`, `1 ⊗ x_i` of its left module.
Polynomials symmetric in the two variables act by scalars, so a potential symmetric in the two
variables is kept.  The base change of a graded factorization along this representation is the
result of attaching a wide edge at the two variables and excluding the variables between.

## Main definitions

* `MatrixFactorization.aevalCommute`: the homomorphism from a polynomial algebra given by
  pairwise commuting elements of an algebra.
* `MatrixFactorization.MatRep.one`: the identity representation, on one generator.
* `MatrixFactorization.wideRep`: the representation of the wide edge.
* `MatrixFactorization.wideCounit`, `MatrixFactorization.wideUnit`: the intertwining matrices
  `t ↦ x_i` and `1 ↦ t - x_j` between the representation of the wide edge and the identity
  representation.
-/

open CategoryTheory Matrix

namespace MatrixFactorization

variable {ι : Type}

open scoped IsMulCommutative in
/-- The homomorphism of algebras from the polynomials in the variables `x_i` that takes each
variable `x_i` to the element `A i` of an algebra, for pairwise commuting elements `A i`. -/
noncomputable def aevalCommute {S : Type} [Ring S] [Algebra ℚ S] (A : ι → S)
    (hA : ∀ i j, A i * A j = A j * A i) : MvPolynomial ι ℚ →ₐ[ℚ] S :=
  haveI := Algebra.isMulCommutative_adjoin ℚ (s := Set.range A) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hA i j)
  (Algebra.adjoin ℚ (Set.range A)).val.comp
    (MvPolynomial.aeval fun i => ⟨A i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- The homomorphism given by commuting elements takes the variable `x_i` to `A i`. -/
@[simp]
theorem aevalCommute_X {S : Type} [Ring S] [Algebra ℚ S] (A : ι → S)
    (hA : ∀ i j, A i * A j = A j * A i) (i : ι) :
    aevalCommute A hA (MvPolynomial.X i) = A i := by
  simp [aevalCommute]

/-- The identity representation of the polynomial ring over itself, on one generator of degree
`k`: every polynomial acts by itself. -/
noncomputable def MatRep.one (w : MvPolynomial ι ℚ) (k : ℤ) : MatRep ι ι w w where
  C := Unit
  deg _ := k
  toAlgHom := IsScalarTower.toAlgHom ℚ (MvPolynomial ι ℚ) (Matrix Unit Unit (MvPolynomial ι ℚ))
  graded i := by
    rw [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_eq_smul_one]
    exact (IsGradedMatrix.smul (HasDegree.X i) IsGradedMatrix.one).congr (add_zero 2)
  map_potential := by
    rw [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_eq_smul_one]

/-- In the identity representation a polynomial acts by the scalar matrix. -/
theorem MatRep.one_toAlgHom (w : MvPolynomial ι ℚ) (k : ℤ) (p : MvPolynomial ι ℚ) :
    (MatRep.one w k).toAlgHom p = p • (1 : Matrix Unit Unit (MvPolynomial ι ℚ)) := by
  show IsScalarTower.toAlgHom ℚ (MvPolynomial ι ℚ) (Matrix Unit Unit (MvPolynomial ι ℚ)) p = _
  rw [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_eq_smul_one]

/-- Two matrices of the form `a + b W` commute. -/
theorem commute_smul_one_add_smul {m : Type} [Fintype m] [DecidableEq m]
    (W : Matrix m m (MvPolynomial ι ℚ)) (a b a' b' : MvPolynomial ι ℚ) :
    Commute (a • (1 : Matrix m m (MvPolynomial ι ℚ)) + b • W) (a' • 1 + b' • W) :=
  ((((Commute.one_left _).smul_right a').add_right ((Commute.one_left _).smul_right b')).smul_left
    a).add_left
    ((((Commute.one_right W).smul_right a').add_right ((Commute.refl W).smul_right b')).smul_left
      b)

section Wide

variable [DecidableEq ι] (i j : ι)

/-- The matrix of the multiplication by `t` on `ℚ[x][t] / ((t - x_i)(t - x_j))` in the basis
`1`, `t`. -/
noncomputable def wideMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ) :=
  !![0, -(MvPolynomial.X i * MvPolynomial.X j); 1, MvPolynomial.X i + MvPolynomial.X j]

/-- The matrices by which the variables act on `ℚ[x][t] / ((t - x_i)(t - x_j))`: the variable
`x_i` by the multiplication by `t`, the variable `x_j` by `x_i + x_j - t`, any other variable by
itself. -/
noncomputable def wideGen (p : ι) : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ) :=
  if p = i then wideMatrix i j
  else if p = j then
    (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial ι ℚ)
      • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) - wideMatrix i j
  else (MvPolynomial.X p : MvPolynomial ι ℚ) • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))

/-- Each of the matrices of the variables is of the form `a + b t`. -/
theorem wideGen_eq_smul_add_smul (p : ι) : ∃ a b : MvPolynomial ι ℚ,
    wideGen i j p = a • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) + b • wideMatrix i j := by
  unfold wideGen
  split_ifs
  · exact ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
  · exact ⟨MvPolynomial.X i + MvPolynomial.X j, -1, by rw [neg_smul, one_smul, sub_eq_add_neg]⟩
  · exact ⟨MvPolynomial.X p, 0, by rw [zero_smul, add_zero]⟩

/-- The matrices of the variables commute. -/
theorem wideGen_mul_comm (p q : ι) :
    wideGen i j p * wideGen i j q = wideGen i j q * wideGen i j p := by
  obtain ⟨a, b, h⟩ := wideGen_eq_smul_add_smul i j p
  obtain ⟨a', b', h'⟩ := wideGen_eq_smul_add_smul i j q
  rw [h, h']
  exact (commute_smul_one_add_smul (wideMatrix i j) a b a' b').eq

/-- The degrees of the basis `1`, `t`: `k` and `k + 2`. -/
def wideDeg (k : ℤ) : Fin 2 → ℤ := ![k, k + 2]

omit [DecidableEq ι] in
/-- The multiplication by `t` is homogeneous of degree `2`. -/
theorem isGradedMatrix_wideMatrix (k : ℤ) :
    IsGradedMatrix (wideDeg k) (wideDeg k) (wideMatrix i j) 2 := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact HasDegree.zero _
  · exact (HasDegree.neg (HasDegree.mul (HasDegree.X i) (HasDegree.X j))).congr (by
      simp [wideDeg]; ring)
  · exact HasDegree.one.congr (by simp [wideDeg]; ring)
  · exact (HasDegree.add (HasDegree.X i) (HasDegree.X j)).congr (by simp [wideDeg])

/-- The matrices of the variables are homogeneous of degree `2`. -/
theorem isGradedMatrix_wideGen (k : ℤ) (p : ι) :
    IsGradedMatrix (wideDeg k) (wideDeg k) (wideGen i j p) 2 := by
  unfold wideGen
  split_ifs
  · exact isGradedMatrix_wideMatrix i j k
  · exact ((IsGradedMatrix.smul (HasDegree.add (HasDegree.X i) (HasDegree.X j))
      IsGradedMatrix.one).congr (add_zero 2)).sub (isGradedMatrix_wideMatrix i j k)
  · exact (IsGradedMatrix.smul (HasDegree.X p) IsGradedMatrix.one).congr (add_zero 2)

/-- The matrix with the rows `(1, x_i)` and `(1, x_j)`: the evaluations of `a + b t` at `t = x_i`
and at `t = x_j`. -/
noncomputable def wideEval : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ) :=
  !![1, MvPolynomial.X i; 1, MvPolynomial.X j]

/-- Evaluating at the two roots turns the action of a variable into the multiplication by the
variable and by its image under the exchange of `x_i` and `x_j`. -/
theorem wideEval_mul_wideGen (p : ι) :
    wideEval i j * wideGen i j p
      = Matrix.diagonal ![MvPolynomial.X p, MvPolynomial.rename (Equiv.swap i j)
          (MvPolynomial.X p)] * wideEval i j := by
  unfold wideGen
  split_ifs with h1 h2
  · subst h1
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      simp [wideEval, wideMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · subst h2
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      simp [wideEval, wideMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      simp [wideEval, Matrix.mul_apply, Fin.sum_univ_two, Equiv.swap_apply_of_ne_of_ne h1 h2,
        mul_comm]

/-- Evaluating at the two roots turns the action of a polynomial `p` into the multiplication by
`p` and by its image under the exchange of `x_i` and `x_j`. -/
theorem wideEval_mul_aevalCommute (p : MvPolynomial ι ℚ) :
    wideEval i j * aevalCommute (wideGen i j) (wideGen_mul_comm i j) p
      = Matrix.diagonal ![p, MvPolynomial.rename (Equiv.swap i j) p] * wideEval i j := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
    refine Matrix.ext fun u v => ?_
    fin_cases u <;> fin_cases v <;>
      simp [wideEval, Matrix.mul_apply, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul, mul_comm]
  | add p q hp hq =>
    rw [map_add, Matrix.mul_add, hp, hq, ← Matrix.add_mul, map_add]
    congr 1
    refine Matrix.ext fun u v => ?_
    fin_cases u <;> fin_cases v <;> simp [Matrix.diagonal]
  | mul_X p q hp =>
    rw [map_mul, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, aevalCommute_X, wideEval_mul_wideGen,
      ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, map_mul]
    congr 2
    refine funext fun u => ?_
    fin_cases u <;> simp

omit [DecidableEq ι] in
/-- The matrix of the evaluations at the two roots can be cancelled on the left, when the two
variables are different. -/
theorem wideEval_mul_left_cancel (hij : i ≠ j) {X Y : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)}
    (h : wideEval i j * X = wideEval i j * Y) : X = Y := by
  have hne : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ι ℚ) ≠ 0 := fun h0 =>
    hij (MvPolynomial.X_injective (sub_eq_zero.1 h0))
  have key : ∀ c, X 1 c = Y 1 c ∧ X 0 c = Y 0 c := by
    intro c
    have h0 := congrFun (congrFun h 0) c
    have h1 := congrFun (congrFun h 1) c
    simp only [wideEval, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, one_mul] at h0 h1
    have h2 : (MvPolynomial.X i - MvPolynomial.X j) * (X 1 c - Y 1 c) = 0 := by
      linear_combination h0 - h1
    have h3 : X 1 c = Y 1 c := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne)
    refine ⟨h3, ?_⟩
    rw [h3] at h0
    exact add_right_cancel h0
  refine Matrix.ext fun a c => ?_
  fin_cases a
  · exact (key c).2
  · exact (key c).1

/-- The representation of the wide edge at the variables `x_i`, `x_j` on the free module with the
basis `1`, `t` of degrees `k`, `k + 2`: the variable `x_i` acts by the multiplication by `t`,
where `(t - x_i)(t - x_j) = 0`, the variable `x_j` by `x_i + x_j - t`, and every other variable
by itself.  A potential that is symmetric in `x_i` and `x_j` acts by itself. -/
noncomputable def wideRep (hij : i ≠ j) (w : MvPolynomial ι ℚ)
    (hw : MvPolynomial.rename (Equiv.swap i j) w = w) (k : ℤ) : MatRep ι ι w w where
  C := Fin 2
  deg := wideDeg k
  toAlgHom := aevalCommute (wideGen i j) (wideGen_mul_comm i j)
  graded p := by
    rw [aevalCommute_X]
    exact isGradedMatrix_wideGen i j k p
  map_potential := by
    refine wideEval_mul_left_cancel i j hij ?_
    rw [wideEval_mul_aevalCommute, hw]
    refine Matrix.ext fun u v => ?_
    fin_cases u <;> fin_cases v <;>
      simp [wideEval, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- In the representation of the wide edge the variable `x_p` acts by the matrix `wideGen i j p`. -/
theorem wideRep_toAlgHom_X (hij : i ≠ j) (w : MvPolynomial ι ℚ)
    (hw : MvPolynomial.rename (Equiv.swap i j) w = w) (k : ℤ) (p : ι) :
    (wideRep i j hij w hw k).toAlgHom (MvPolynomial.X p) = wideGen i j p :=
  aevalCommute_X (wideGen i j) (wideGen_mul_comm i j) p

/-- The row `(1, x_i)`: the matrix of the evaluation of `a + b t` at `t = x_i`. -/
noncomputable def wideRow : Matrix Unit (Fin 2) (MvPolynomial ι ℚ) :=
  Matrix.of fun _ c => ![1, MvPolynomial.X i] c

/-- The column `(-x_j, 1)`: the coordinates of `t - x_j`. -/
noncomputable def wideCol : Matrix (Fin 2) Unit (MvPolynomial ι ℚ) :=
  Matrix.of fun c _ => ![-MvPolynomial.X j, 1] c

/-- The evaluation at `t = x_i` intertwines the action of a variable on `ℚ[x][t] / ((t - x_i)(t -
x_j))` with the multiplication by the variable. -/
theorem wideRow_mul_wideGen (p : ι) :
    wideRow i * wideGen i j p
      = (MvPolynomial.X p : MvPolynomial ι ℚ) • (1 : Matrix Unit Unit (MvPolynomial ι ℚ))
        * wideRow i := by
  unfold wideGen
  split_ifs with h1 h2
  · subst h1
    refine Matrix.ext fun a b => ?_
    fin_cases b <;> simp [wideRow, wideMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · subst h2
    refine Matrix.ext fun a b => ?_
    fin_cases b <;> simp [wideRow, wideMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · refine Matrix.ext fun a b => ?_
    fin_cases b <;> simp [wideRow, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The multiplication by `t - x_j` intertwines the multiplication by a variable with its action
on `ℚ[x][t] / ((t - x_i)(t - x_j))`. -/
theorem wideCol_mul_smul_one (p : ι) :
    wideCol j * (MvPolynomial.X p : MvPolynomial ι ℚ) • (1 : Matrix Unit Unit (MvPolynomial ι ℚ))
      = wideGen i j p * wideCol j := by
  unfold wideGen
  split_ifs with h1 h2
  · subst h1
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> simp [wideCol, wideMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · subst h2
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> simp [wideCol, wideMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · refine Matrix.ext fun a b => ?_
    fin_cases a <;> simp [wideCol, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The homomorphism from the representation of the wide edge to the identity representation
given by `t ↦ x_i`: the matrix with the row `(1, x_i)`. -/
noncomputable def wideCounit (hij : i ≠ j) (w : MvPolynomial ι ℚ)
    (hw : MvPolynomial.rename (Equiv.swap i j) w = w) (k : ℤ) :
    wideRep i j hij w hw k ⟶ MatRep.one w k :=
  ⟨wideRow i, by
    refine ⟨fun _ => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun p => ?_⟩
    · exact HasDegree.one.congr (by simp [wideRep, MatRep.one, wideDeg])
    · exact (HasDegree.X i).congr (by simp [wideRep, MatRep.one, wideDeg])
    · rw [wideRep_toAlgHom_X, MatRep.one_toAlgHom]
      exact wideRow_mul_wideGen i j p⟩

/-- The homomorphism from the identity representation to the representation of the wide edge
given by `1 ↦ t - x_j`: the matrix with the column `(-x_j, 1)`. -/
noncomputable def wideUnit (hij : i ≠ j) (w : MvPolynomial ι ℚ)
    (hw : MvPolynomial.rename (Equiv.swap i j) w = w) (k : ℤ) :
    MatRep.one w (k + 2) ⟶ wideRep i j hij w hw k :=
  ⟨wideCol j, by
    refine ⟨Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩, fun p => ?_⟩
    · exact (HasDegree.neg (HasDegree.X j)).congr (by simp [wideRep, MatRep.one, wideDeg])
    · exact HasDegree.one.congr (by simp [wideRep, MatRep.one, wideDeg])
    · rw [wideRep_toAlgHom_X, MatRep.one_toAlgHom]
      exact wideCol_mul_smul_one i j p⟩

/-- The matrix of the homomorphism `t ↦ x_i` is the row `(1, x_i)`. -/
theorem wideCounit_val (hij : i ≠ j) (w : MvPolynomial ι ℚ)
    (hw : MvPolynomial.rename (Equiv.swap i j) w = w) (k : ℤ) :
    (wideCounit i j hij w hw k).1 = wideRow i :=
  rfl

/-- The matrix of the homomorphism `1 ↦ t - x_j` is the column `(-x_j, 1)`. -/
theorem wideUnit_val (hij : i ≠ j) (w : MvPolynomial ι ℚ)
    (hw : MvPolynomial.rename (Equiv.swap i j) w = w) (k : ℤ) :
    (wideUnit i j hij w hw k).1 = wideCol j :=
  rfl

end Wide

end MatrixFactorization
