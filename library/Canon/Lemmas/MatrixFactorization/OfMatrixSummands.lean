import Canon.MatrixFactorization.OfMatrix
import Canon.Lemmas.MatrixFactorization.SplittingSummands

/-!
# Rank-one summands of a factorization given by matrices

Let a graded factorization be given by two matrices `D₀`, `D₁`.  If, in other homogeneous bases of
its even and of its odd part, the two matrices become diagonal, the factorization is the direct
sum of the rank-one factorizations of the diagonal entries.  This file records such *adapted
bases* (`MatrixFactorization.GradedFactorization.Adapted`: the matrices of the two new bases, with
their inverses), the inclusions of and the projections onto the rank-one summands, and the matrix
entries of a homomorphism given by matrices between two factorizations with adapted bases.

## Main definitions and results

* `MatrixFactorization.GradedFactorization.rankOne`: the factorization of rank one with the two
  maps `a` and `b`.
* `MatrixFactorization.GradedFactorization.Adapted`, `Adapted.piece`, `Adapted.incl`,
  `Adapted.proj`: adapted bases and the summands they give.
* `Adapted.incl_comp_proj_self`, `Adapted.incl_comp_proj_of_ne`, `Adapted.sum_proj_comp_incl`:
  the summands make a direct sum decomposition.
* `Adapted.incl_comp_homOfMatrix_comp_proj_val`: the entries of a homomorphism.
* `eq_zero_of_val`: a homomorphism between rank-one factorizations whose two multipliers vanish
  is zero.
-/

open CategoryTheory

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The composite of two maps given by block diagonal matrices is given by the products of the
blocks. -/
theorem toLin'_fromBlocks_comp_toLin'_fromBlocks {G₀ G₁ H₀ H₁ K₀ K₁ : Type} [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype H₀] [DecidableEq H₀] [Fintype H₁]
    [DecidableEq H₁] (F₀ : Matrix H₀ G₀ (MvPolynomial ι ℚ))
    (F₁ : Matrix H₁ G₁ (MvPolynomial ι ℚ)) (F₀' : Matrix K₀ H₀ (MvPolynomial ι ℚ))
    (F₁' : Matrix K₁ H₁ (MvPolynomial ι ℚ)) :
    Matrix.toLin' (Matrix.fromBlocks F₀' 0 0 F₁') ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)
      = Matrix.toLin' (Matrix.fromBlocks (F₀' * F₀) 0 0 (F₁' * F₁)) := by
  rw [← Matrix.toLin'_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- A finite sum of maps given by block diagonal matrices is given by the sums of the blocks. -/
theorem sum_toLin'_fromBlocks {G₀ G₁ H₀ H₁ J : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
    [DecidableEq G₁] (s : Finset J)
    (F₀ : J → Matrix H₀ G₀ (MvPolynomial ι ℚ)) (F₁ : J → Matrix H₁ G₁ (MvPolynomial ι ℚ)) :
    ∑ j ∈ s, Matrix.toLin' (Matrix.fromBlocks (F₀ j) 0 0 (F₁ j))
      = Matrix.toLin' (Matrix.fromBlocks (∑ j ∈ s, F₀ j) 0 0 (∑ j ∈ s, F₁ j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, Matrix.fromBlocks_zero, map_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih, ← map_add,
      Matrix.fromBlocks_add, add_zero, add_zero]

/-! ### Columns and rows as matrices -/

section Unit

variable {S : Type*} {G H J : Type}

/-- The `j`-th column of a matrix, as a matrix with one column. -/
def colUnit (M : Matrix G J S) (j : J) : Matrix G Unit S := Matrix.of fun i _ => M i j

/-- The `j`-th row of a matrix, as a matrix with one row. -/
def rowUnit (M : Matrix J G S) (j : J) : Matrix Unit G S := Matrix.of fun _ i => M j i

/-- An element as a matrix with one entry. -/
def scalarUnit (a : S) : Matrix Unit Unit S := Matrix.of fun _ _ => a

@[simp]
theorem colUnit_apply (M : Matrix G J S) (j : J) (i : G) (u : Unit) : colUnit M j i u = M i j :=
  rfl

@[simp]
theorem rowUnit_apply (M : Matrix J G S) (j : J) (u : Unit) (i : G) : rowUnit M j u i = M j i :=
  rfl

@[simp]
theorem scalarUnit_apply (a : S) (u u' : Unit) : scalarUnit a u u' = a :=
  rfl

variable [CommRing S]

theorem scalarUnit_one : scalarUnit (1 : S) = 1 :=
  Matrix.ext fun _ _ => by simp

theorem scalarUnit_zero : scalarUnit (0 : S) = 0 :=
  Matrix.ext fun _ _ => by simp

theorem scalarUnit_mul (a b : S) : scalarUnit a * scalarUnit b = scalarUnit (a * b) :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

theorem scalarUnit_mul_eq_smul_one {a b w : S} (hab : a * b = w) :
    scalarUnit a * scalarUnit b = w • (1 : Matrix Unit Unit S) := by
  rw [scalarUnit_mul, hab]
  exact Matrix.ext fun _ _ => by simp

theorem mul_colUnit [Fintype G] (N : Matrix H G S) (M : Matrix G J S) (j : J) :
    N * colUnit M j = colUnit (N * M) j :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

theorem rowUnit_mul [Fintype G] (M : Matrix J G S) (N : Matrix G H S) (j : J) :
    rowUnit M j * N = rowUnit (M * N) j :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

theorem rowUnit_mul_colUnit [Fintype G] {J' : Type} (M : Matrix J G S) (N : Matrix G J' S)
    (j : J) (j' : J') : rowUnit M j * colUnit N j' = scalarUnit ((M * N) j j') :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

theorem colUnit_mul_scalarUnit [DecidableEq J] [Fintype J] (M : Matrix G J S) (a : J → S)
    (j : J) : colUnit M j * scalarUnit (a j) = colUnit (M * Matrix.diagonal a) j :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply, Matrix.diagonal_apply]

theorem scalarUnit_mul_rowUnit [DecidableEq J] [Fintype J] (M : Matrix J G S) (a : J → S)
    (j : J) : scalarUnit (a j) * rowUnit M j = rowUnit (Matrix.diagonal a * M) j :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply, Matrix.diagonal_apply]

theorem sum_colUnit_mul_rowUnit [Fintype J] (M : Matrix G J S) (N : Matrix J H S) :
    ∑ j, colUnit M j * rowUnit N j = M * N :=
  Matrix.ext fun _ _ => by simp [Matrix.mul_apply, Matrix.sum_apply]

end Unit

/-- The graded factorization of rank one with the two maps `a` and `b`: one basis element of
parity `0` and degree `x₀`, one of parity `1` and degree `x₁`, the differential taking the first
to `a` times the second and the second to `b` times the first. -/
noncomputable def rankOne (x₀ x₁ : ℤ) (a b : MvPolynomial ι ℚ)
    (ha : HasDegree a (x₀ + (n + 1) - x₁)) (hb : HasDegree b (x₁ + (n + 1) - x₀))
    (hab : a * b = w) : GradedFactorization ι n w :=
  ofMatrix (G₀ := Unit) (G₁ := Unit) (fun _ => x₀) (fun _ => x₁) (scalarUnit a) (scalarUnit b)
    (fun _ _ => ha) (fun _ _ => hb)
    (scalarUnit_mul_eq_smul_one ((mul_comm b a).trans hab)) (scalarUnit_mul_eq_smul_one hab)

/-- Adapted bases of a graded factorization given by two matrices `D₀`, `D₁`: homogeneous bases
of the even part (the columns of `T`, with inverse matrix `T'`) and of the odd part (the columns
of `U`, with inverse `U'`), indexed by the same set `J`, in which the two matrices are diagonal,
with the entries `a j` and `b j`. -/
structure Adapted {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    (n : ℕ) (w : MvPolynomial ι ℚ) (deg₀ : G₀ → ℤ) (deg₁ : G₁ → ℤ)
    (D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ)) (D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)) (J : Type)
    [Fintype J] [DecidableEq J] where
  /-- the degrees of the new basis of the even part -/
  e₀ : J → ℤ
  /-- the degrees of the new basis of the odd part -/
  e₁ : J → ℤ
  /-- the diagonal entries of the first matrix -/
  a : J → MvPolynomial ι ℚ
  /-- the diagonal entries of the second matrix -/
  b : J → MvPolynomial ι ℚ
  /-- the new basis of the even part -/
  T : Matrix G₀ J (MvPolynomial ι ℚ)
  /-- the inverse of `T` -/
  T' : Matrix J G₀ (MvPolynomial ι ℚ)
  /-- the new basis of the odd part -/
  U : Matrix G₁ J (MvPolynomial ι ℚ)
  /-- the inverse of `U` -/
  U' : Matrix J G₁ (MvPolynomial ι ℚ)
  ha : ∀ j, HasDegree (a j) (e₀ j + (n + 1) - e₁ j)
  hb : ∀ j, HasDegree (b j) (e₁ j + (n + 1) - e₀ j)
  hab : ∀ j, a j * b j = w
  hT : ∀ i j, HasDegree (T i j) (e₀ j - deg₀ i)
  hT' : ∀ j i, HasDegree (T' j i) (deg₀ i - e₀ j)
  hU : ∀ i j, HasDegree (U i j) (e₁ j - deg₁ i)
  hU' : ∀ j i, HasDegree (U' j i) (deg₁ i - e₁ j)
  T_mul_T' : T * T' = 1
  T'_mul_T : T' * T = 1
  U_mul_U' : U * U' = 1
  U'_mul_U : U' * U = 1
  D₀_mul_T : D₀ * T = U * Matrix.diagonal a
  D₁_mul_U : D₁ * U = T * Matrix.diagonal b

namespace Adapted

variable {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
  {deg₀ : G₀ → ℤ} {deg₁ : G₁ → ℤ} {D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ)}
  {D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)} {J : Type} [Fintype J] [DecidableEq J]
  (A : Adapted n w deg₀ deg₁ D₀ D₁ J)

theorem U'_mul_D₀ : A.U' * D₀ = Matrix.diagonal A.a * A.T' := by
  calc A.U' * D₀ = A.U' * (D₀ * A.T) * A.T' := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, A.T_mul_T', Matrix.mul_one]
    _ = Matrix.diagonal A.a * A.T' := by
        rw [A.D₀_mul_T, ← Matrix.mul_assoc, A.U'_mul_U, Matrix.one_mul]

theorem T'_mul_D₁ : A.T' * D₁ = Matrix.diagonal A.b * A.U' := by
  calc A.T' * D₁ = A.T' * (D₁ * A.U) * A.U' := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, A.U_mul_U', Matrix.mul_one]
    _ = Matrix.diagonal A.b * A.U' := by
        rw [A.D₁_mul_U, ← Matrix.mul_assoc, A.T'_mul_T, Matrix.one_mul]

/-- The rank-one summand at `j` of a factorization with adapted bases. -/
noncomputable def piece (j : J) : GradedFactorization ι n w :=
  rankOne (A.e₀ j) (A.e₁ j) (A.a j) (A.b j) (A.ha j) (A.hb j) (A.hab j)

variable {h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i)}
  {h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i)}
  {h₁₀ : D₁ * D₀ = w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ))}
  {h₀₁ : D₀ * D₁ = w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))}

/-- The inclusion of the rank-one summand at `j`: the `j`-th vectors of the adapted bases. -/
noncomputable def incl (j : J) :
    A.piece j ⟶ ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁ :=
  homOfMatrix (D₀ := scalarUnit (A.a j)) (D₁ := scalarUnit (A.b j))
    (h₀ := fun _ _ => A.ha j) (h₁ := fun _ _ => A.hb j)
    (h₁₀ := scalarUnit_mul_eq_smul_one ((mul_comm _ _).trans (A.hab j)))
    (h₀₁ := scalarUnit_mul_eq_smul_one (A.hab j))
    (colUnit A.T j) (colUnit A.U j) (fun i _ => A.hT i j) (fun i _ => A.hU i j)
    (by rw [colUnit_mul_scalarUnit, mul_colUnit, A.D₀_mul_T])
    (by rw [colUnit_mul_scalarUnit, mul_colUnit, A.D₁_mul_U])

/-- The projection onto the rank-one summand at `j`: the `j`-th coordinates in the adapted
bases. -/
noncomputable def proj (j : J) :
    ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁ ⟶ A.piece j :=
  homOfMatrix (D₀' := scalarUnit (A.a j)) (D₁' := scalarUnit (A.b j))
    (h₀' := fun _ _ => A.ha j) (h₁' := fun _ _ => A.hb j)
    (h₁₀' := scalarUnit_mul_eq_smul_one ((mul_comm _ _).trans (A.hab j)))
    (h₀₁' := scalarUnit_mul_eq_smul_one (A.hab j))
    (rowUnit A.T' j) (rowUnit A.U' j) (fun _ i => A.hT' j i) (fun _ i => A.hU' j i)
    (by rw [scalarUnit_mul_rowUnit, rowUnit_mul, A.U'_mul_D₀])
    (by rw [scalarUnit_mul_rowUnit, rowUnit_mul, A.T'_mul_D₁])

/-- The inclusion of a summand followed by its projection is the identity. -/
theorem incl_comp_proj_self (j : J) :
    A.incl (h₀ := h₀) (h₁ := h₁) (h₁₀ := h₁₀) (h₀₁ := h₀₁) j ≫ A.proj j = 𝟙 (A.piece j) := by
  apply Subtype.ext
  rw [comp_val, id_val]
  show Matrix.toLin' (Matrix.fromBlocks (rowUnit A.T' j) 0 0 (rowUnit A.U' j))
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks (colUnit A.T j) 0 0 (colUnit A.U j)) = LinearMap.id
  rw [toLin'_fromBlocks_comp_toLin'_fromBlocks, rowUnit_mul_colUnit, rowUnit_mul_colUnit,
    A.T'_mul_T, A.U'_mul_U, Matrix.one_apply_eq, scalarUnit_one, Matrix.fromBlocks_one,
    Matrix.toLin'_one]

/-- The inclusion of a summand followed by the projection onto another one is zero. -/
theorem incl_comp_proj_of_ne {j j' : J} (h : j ≠ j') :
    A.incl (h₀ := h₀) (h₁ := h₁) (h₁₀ := h₁₀) (h₀₁ := h₀₁) j ≫ A.proj j' = 0 := by
  apply Subtype.ext
  rw [comp_val, zero_val]
  show Matrix.toLin' (Matrix.fromBlocks (rowUnit A.T' j') 0 0 (rowUnit A.U' j'))
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks (colUnit A.T j) 0 0 (colUnit A.U j)) = 0
  rw [toLin'_fromBlocks_comp_toLin'_fromBlocks, rowUnit_mul_colUnit, rowUnit_mul_colUnit,
    A.T'_mul_T, A.U'_mul_U, Matrix.one_apply_ne (Ne.symm h), scalarUnit_zero,
    Matrix.fromBlocks_zero, map_zero]

/-- The idempotents of the summands add up to the identity. -/
theorem sum_proj_comp_incl :
    ∑ j, A.proj j ≫ A.incl j
      = 𝟙 (ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁) := by
  apply Subtype.ext
  rw [sum_val, id_val]
  show ∑ j, Matrix.toLin' (Matrix.fromBlocks (colUnit A.T j) 0 0 (colUnit A.U j))
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks (rowUnit A.T' j) 0 0 (rowUnit A.U' j)) = LinearMap.id
  simp only [toLin'_fromBlocks_comp_toLin'_fromBlocks]
  rw [sum_toLin'_fromBlocks, sum_colUnit_mul_rowUnit, sum_colUnit_mul_rowUnit, A.T_mul_T',
    A.U_mul_U', Matrix.fromBlocks_one, Matrix.toLin'_one]

/-- The entry at two summands of a homomorphism given by matrices between two factorizations
with adapted bases: it is given by the entries of the two matrices in the adapted bases. -/
theorem incl_comp_homOfMatrix_comp_proj_val {H₀ H₁ : Type} [Fintype H₀] [DecidableEq H₀]
    [Fintype H₁] [DecidableEq H₁] {deg₀' : H₀ → ℤ} {deg₁' : H₁ → ℤ}
    {D₀' : Matrix H₁ H₀ (MvPolynomial ι ℚ)} {D₁' : Matrix H₀ H₁ (MvPolynomial ι ℚ)}
    {h₀' : ∀ i j, HasDegree (D₀' i j) (deg₀' j + (n + 1) - deg₁' i)}
    {h₁' : ∀ i j, HasDegree (D₁' i j) (deg₁' j + (n + 1) - deg₀' i)}
    {h₁₀' : D₁' * D₀' = w • (1 : Matrix H₀ H₀ (MvPolynomial ι ℚ))}
    {h₀₁' : D₀' * D₁' = w • (1 : Matrix H₁ H₁ (MvPolynomial ι ℚ))} {J' : Type} [Fintype J']
    [DecidableEq J'] (A' : Adapted n w deg₀' deg₁' D₀' D₁' J')
    (F₀ : Matrix H₀ G₀ (MvPolynomial ι ℚ)) (F₁ : Matrix H₁ G₁ (MvPolynomial ι ℚ))
    (hF₀ : ∀ i j, HasDegree (F₀ i j) (deg₀ j - deg₀' i))
    (hF₁ : ∀ i j, HasDegree (F₁ i j) (deg₁ j - deg₁' i))
    (c₀ : F₁ * D₀ = D₀' * F₀) (c₁ : F₀ * D₁ = D₁' * F₁) (j : J) (j' : J') :
    (A.incl (h₀ := h₀) (h₁ := h₁) (h₁₀ := h₁₀) (h₀₁ := h₀₁) j ≫
        homOfMatrix (h₀' := h₀') (h₁' := h₁') (h₁₀' := h₁₀') (h₀₁' := h₀₁') F₀ F₁ hF₀ hF₁ c₀ c₁ ≫
        A'.proj j').1
      = Matrix.toLin' (Matrix.fromBlocks (scalarUnit ((A'.T' * F₀ * A.T) j' j)) 0 0
          (scalarUnit ((A'.U' * F₁ * A.U) j' j))) := by
  rw [comp_val, comp_val]
  show (Matrix.toLin' (Matrix.fromBlocks (rowUnit A'.T' j') 0 0 (rowUnit A'.U' j'))
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁))
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks (colUnit A.T j) 0 0 (colUnit A.U j)) = _
  rw [toLin'_fromBlocks_comp_toLin'_fromBlocks, toLin'_fromBlocks_comp_toLin'_fromBlocks,
    rowUnit_mul A'.T' F₀, rowUnit_mul A'.U' F₁, rowUnit_mul_colUnit, rowUnit_mul_colUnit]

end Adapted

/-! ### Homomorphisms between rank-one factorizations -/

section rankOneHom

variable {x₀ x₁ x₀' x₁' x₀'' x₁'' : ℤ} {a b a' b' a'' b'' : MvPolynomial ι ℚ}
  {ha : HasDegree a (x₀ + (n + 1) - x₁)} {hb : HasDegree b (x₁ + (n + 1) - x₀)}
  {hab : a * b = w} {ha' : HasDegree a' (x₀' + (n + 1) - x₁')}
  {hb' : HasDegree b' (x₁' + (n + 1) - x₀')} {hab' : a' * b' = w}

/-- The homomorphism between two rank-one factorizations that multiplies the basis element of
parity `0` by `p₀` and the one of parity `1` by `p₁`. -/
noncomputable def rankOneHom (p₀ p₁ : MvPolynomial ι ℚ) (hp₀ : HasDegree p₀ (x₀ - x₀'))
    (hp₁ : HasDegree p₁ (x₁ - x₁')) (c₀ : p₁ * a = a' * p₀) (c₁ : p₀ * b = b' * p₁) :
    rankOne (n := n) x₀ x₁ a b ha hb hab ⟶ rankOne x₀' x₁' a' b' ha' hb' hab' :=
  homOfMatrix (D₀ := scalarUnit a) (D₁ := scalarUnit b) (D₀' := scalarUnit a')
    (D₁' := scalarUnit b') (h₀ := fun _ _ => ha) (h₁ := fun _ _ => hb)
    (h₁₀ := scalarUnit_mul_eq_smul_one ((mul_comm _ _).trans hab))
    (h₀₁ := scalarUnit_mul_eq_smul_one hab) (h₀' := fun _ _ => ha') (h₁' := fun _ _ => hb')
    (h₁₀' := scalarUnit_mul_eq_smul_one ((mul_comm _ _).trans hab'))
    (h₀₁' := scalarUnit_mul_eq_smul_one hab')
    (scalarUnit p₀) (scalarUnit p₁) (fun _ _ => hp₀) (fun _ _ => hp₁)
    (by rw [scalarUnit_mul, scalarUnit_mul, c₀]) (by rw [scalarUnit_mul, scalarUnit_mul, c₁])

/-- A homomorphism between rank-one factorizations is determined by its two multipliers. -/
theorem eq_rankOneHom_of_val {p₀ p₁ : MvPolynomial ι ℚ} (hp₀ : HasDegree p₀ (x₀ - x₀'))
    (hp₁ : HasDegree p₁ (x₁ - x₁')) (c₀ : p₁ * a = a' * p₀) (c₁ : p₀ * b = b' * p₁)
    (g : rankOne (n := n) x₀ x₁ a b ha hb hab ⟶ rankOne x₀' x₁' a' b' ha' hb' hab')
    (hg : g.1 = Matrix.toLin' (Matrix.fromBlocks (scalarUnit p₀) 0 0 (scalarUnit p₁))) :
    g = rankOneHom p₀ p₁ hp₀ hp₁ c₀ c₁ :=
  Subtype.ext hg

/-- A homomorphism between rank-one factorizations whose multipliers vanish is zero. -/
theorem eq_zero_of_val
    (g : rankOne (n := n) x₀ x₁ a b ha hb hab ⟶ rankOne x₀' x₁' a' b' ha' hb' hab')
    (hg : g.1 = Matrix.toLin' (Matrix.fromBlocks (scalarUnit (0 : MvPolynomial ι ℚ)) 0 0
      (scalarUnit (0 : MvPolynomial ι ℚ)))) : g = 0 := by
  apply Subtype.ext
  rw [hg, scalarUnit_zero, Matrix.fromBlocks_zero, map_zero]
  rfl

/-- Two homomorphisms between rank-one factorizations with inverse multipliers compose to the
identity. -/
theorem rankOneHom_comp_eq_id {p₀ p₁ r₀ r₁ : MvPolynomial ι ℚ} (hp₀ : HasDegree p₀ (x₀ - x₀'))
    (hp₁ : HasDegree p₁ (x₁ - x₁')) (c₀ : p₁ * a = a' * p₀) (c₁ : p₀ * b = b' * p₁)
    (hr₀ : HasDegree r₀ (x₀' - x₀)) (hr₁ : HasDegree r₁ (x₁' - x₁)) (c₀' : r₁ * a' = a * r₀)
    (c₁' : r₀ * b' = b * r₁) (h₀ : r₀ * p₀ = 1) (h₁ : r₁ * p₁ = 1) :
    rankOneHom (ha := ha) (hb := hb) (hab := hab) (ha' := ha') (hb' := hb') (hab' := hab')
        p₀ p₁ hp₀ hp₁ c₀ c₁ ≫ rankOneHom r₀ r₁ hr₀ hr₁ c₀' c₁' = 𝟙 _ := by
  apply Subtype.ext
  rw [comp_val, id_val]
  show Matrix.toLin' (Matrix.fromBlocks (scalarUnit r₀) 0 0 (scalarUnit r₁))
      ∘ₗ Matrix.toLin' (Matrix.fromBlocks (scalarUnit p₀) 0 0 (scalarUnit p₁)) = LinearMap.id
  rw [toLin'_fromBlocks_comp_toLin'_fromBlocks, scalarUnit_mul, scalarUnit_mul, h₀, h₁,
    scalarUnit_one, Matrix.fromBlocks_one, Matrix.toLin'_one]

end rankOneHom

end GradedFactorization

end MatrixFactorization
