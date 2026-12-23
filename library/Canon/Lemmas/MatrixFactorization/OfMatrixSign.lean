import Canon.Lemmas.MatrixFactorization.OfMatrixIso
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# Composites and rescalings of factorizations given by matrices

Homomorphisms between graded factorizations given by matrices
(`MatrixFactorization.GradedFactorization.homOfMatrix`) compose by the products of their
matrices, so an equality of two composites follows from two equalities of products of matrices.
Two factorizations given by matrices over the same index sets whose matrices agree up to
rational numbers of square `1` are isomorphic, by a rescaling of the even and of the odd part.

## Main definitions and results

* `MatrixFactorization.GradedFactorization.comp_apply_of_fromBlocks`,
  `comp_eq_comp_of_fromBlocks`,
  `comp_eq_neg_comp_of_fromBlocks`: equalities of composites from equalities of matrices.
* `MatrixFactorization.GradedFactorization.isoOfMatrixSMul`: the isomorphism by a rescaling.
* `MatrixFactorization.C_one_smul_eq_C_neg_one_smul`, `C_neg_one_smul_eq_C_one_smul`,
  `C_one_smul_one`, `C_neg_one_smul_one`: the matrix identities for the signs `1` and `-1`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

/-- An entry of a rational multiple of the identity matrix is homogeneous of degree `m` as soon
as `m = 0` on the diagonal. -/
theorem hasDegree_C_smul_one_apply {G : Type} [DecidableEq G] (q : ℚ) (i j : G) {m : ℤ}
    (h : i = j → m = 0) :
    HasDegree (((MvPolynomial.C q : MvPolynomial ι ℚ) • (1 : Matrix G G (MvPolynomial ι ℚ))) i j)
      m := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · rw [mul_one, h hij]
    exact HasDegree.C q
  · rw [mul_zero]
    exact HasDegree.zero _

section Sign

variable {G H : Type}

/-- A matrix and its negative agree up to the signs `1` and `-1`. -/
theorem C_one_smul_eq_C_neg_one_smul {M N : Matrix G H (MvPolynomial ι ℚ)} (h : M = -N) :
    (MvPolynomial.C 1 : MvPolynomial ι ℚ) • M = (MvPolynomial.C (-1) : MvPolynomial ι ℚ) • N := by
  rw [h, MvPolynomial.C_1, one_smul, MvPolynomial.C_neg, MvPolynomial.C_1, neg_smul, one_smul]

/-- A matrix and its negative agree up to the signs `-1` and `1`. -/
theorem C_neg_one_smul_eq_C_one_smul {M N : Matrix G H (MvPolynomial ι ℚ)} (h : M = -N) :
    (MvPolynomial.C (-1) : MvPolynomial ι ℚ) • M = (MvPolynomial.C 1 : MvPolynomial ι ℚ) • N := by
  rw [h, MvPolynomial.C_neg, MvPolynomial.C_1, neg_smul, one_smul, one_smul, neg_neg]

variable [DecidableEq G]

/-- The scalar matrix of the constant `1` is the identity matrix. -/
theorem C_one_smul_one :
    (MvPolynomial.C 1 : MvPolynomial ι ℚ) • (1 : Matrix G G (MvPolynomial ι ℚ)) = 1 := by
  rw [MvPolynomial.C_1, one_smul]

/-- The scalar matrix of the constant `-1` is the negative of the identity matrix. -/
theorem C_neg_one_smul_one :
    (MvPolynomial.C (-1) : MvPolynomial ι ℚ) • (1 : Matrix G G (MvPolynomial ι ℚ)) = -1 := by
  rw [MvPolynomial.C_neg, MvPolynomial.C_1, neg_smul, one_smul]

end Sign

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

section Comp

variable {A₀ A₁ B₀ B₁ E₀ E₁ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁]
  [Fintype B₀] [DecidableEq B₀] [Fintype B₁] [DecidableEq B₁] [Fintype E₀] [DecidableEq E₀]
  [Fintype E₁] [DecidableEq E₁]
  {a₀ : A₀ → ℤ} {a₁ : A₁ → ℤ} {DA₀ : Matrix A₁ A₀ (MvPolynomial ι ℚ)}
  {DA₁ : Matrix A₀ A₁ (MvPolynomial ι ℚ)}
  {hA₀ : ∀ i j, HasDegree (DA₀ i j) (a₀ j + (n + 1) - a₁ i)}
  {hA₁ : ∀ i j, HasDegree (DA₁ i j) (a₁ j + (n + 1) - a₀ i)}
  {hA₁₀ : DA₁ * DA₀ = w • (1 : Matrix A₀ A₀ (MvPolynomial ι ℚ))}
  {hA₀₁ : DA₀ * DA₁ = w • (1 : Matrix A₁ A₁ (MvPolynomial ι ℚ))}
  {b₀ : B₀ → ℤ} {b₁ : B₁ → ℤ} {DB₀ : Matrix B₁ B₀ (MvPolynomial ι ℚ)}
  {DB₁ : Matrix B₀ B₁ (MvPolynomial ι ℚ)}
  {hB₀ : ∀ i j, HasDegree (DB₀ i j) (b₀ j + (n + 1) - b₁ i)}
  {hB₁ : ∀ i j, HasDegree (DB₁ i j) (b₁ j + (n + 1) - b₀ i)}
  {hB₁₀ : DB₁ * DB₀ = w • (1 : Matrix B₀ B₀ (MvPolynomial ι ℚ))}
  {hB₀₁ : DB₀ * DB₁ = w • (1 : Matrix B₁ B₁ (MvPolynomial ι ℚ))}
  {e₀ : E₀ → ℤ} {e₁ : E₁ → ℤ} {DE₀ : Matrix E₁ E₀ (MvPolynomial ι ℚ)}
  {DE₁ : Matrix E₀ E₁ (MvPolynomial ι ℚ)}
  {hE₀ : ∀ i j, HasDegree (DE₀ i j) (e₀ j + (n + 1) - e₁ i)}
  {hE₁ : ∀ i j, HasDegree (DE₁ i j) (e₁ j + (n + 1) - e₀ i)}
  {hE₁₀ : DE₁ * DE₀ = w • (1 : Matrix E₀ E₀ (MvPolynomial ι ℚ))}
  {hE₀₁ : DE₀ * DE₁ = w • (1 : Matrix E₁ E₁ (MvPolynomial ι ℚ))}

variable {B₀' B₁' : Type} [Fintype B₀'] [DecidableEq B₀'] [Fintype B₁'] [DecidableEq B₁']
  {b₀' : B₀' → ℤ} {b₁' : B₁' → ℤ} {DB₀' : Matrix B₁' B₀' (MvPolynomial ι ℚ)}
  {DB₁' : Matrix B₀' B₁' (MvPolynomial ι ℚ)}
  {hB₀' : ∀ i j, HasDegree (DB₀' i j) (b₀' j + (n + 1) - b₁' i)}
  {hB₁' : ∀ i j, HasDegree (DB₁' i j) (b₁' j + (n + 1) - b₀' i)}
  {hB₁₀' : DB₁' * DB₀' = w • (1 : Matrix B₀' B₀' (MvPolynomial ι ℚ))}
  {hB₀₁' : DB₀' * DB₁' = w • (1 : Matrix B₁' B₁' (MvPolynomial ι ℚ))}

/-- The composite of two homomorphisms between factorizations given by matrices, both with block
diagonal matrices, multiplies a vector by the block diagonal matrix of the products. -/
theorem comp_apply_of_fromBlocks {F₀ : Matrix B₀ A₀ (MvPolynomial ι ℚ)}
    {F₁ : Matrix B₁ A₁ (MvPolynomial ι ℚ)} {F₀' : Matrix E₀ B₀ (MvPolynomial ι ℚ)}
    {F₁' : Matrix E₁ B₁ (MvPolynomial ι ℚ)}
    {φ : ofMatrix (n := n) (w := w) a₀ a₁ DA₀ DA₁ hA₀ hA₁ hA₁₀ hA₀₁
      ⟶ ofMatrix (n := n) (w := w) b₀ b₁ DB₀ DB₁ hB₀ hB₁ hB₁₀ hB₀₁}
    {φ' : ofMatrix (n := n) (w := w) b₀ b₁ DB₀ DB₁ hB₀ hB₁ hB₁₀ hB₀₁
      ⟶ ofMatrix (n := n) (w := w) e₀ e₁ DE₀ DE₁ hE₀ hE₁ hE₁₀ hE₀₁}
    (hφ : φ.1 = Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁))
    (hφ' : φ'.1 = Matrix.toLin' (Matrix.fromBlocks F₀' 0 0 F₁'))
    (x : A₀ ⊕ A₁ → MvPolynomial ι ℚ) :
    (φ ≫ φ').1 x = (Matrix.fromBlocks (F₀' * F₀) 0 0 (F₁' * F₁)).mulVec x := by
  have e : Matrix.fromBlocks F₀' 0 0 F₁' * Matrix.fromBlocks F₀ 0 0 F₁
      = Matrix.fromBlocks (F₀' * F₀) 0 0 (F₁' * F₁) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  refine (LinearMap.congr_fun hφ' _).trans ?_
  refine (congrArg _ (LinearMap.congr_fun hφ x)).trans ?_
  exact (Matrix.mulVec_mulVec x (Matrix.fromBlocks F₀' 0 0 F₁')
    (Matrix.fromBlocks F₀ 0 0 F₁)).trans (congrArg (fun M => M.mulVec x) e)

/-- Two composites of homomorphisms between factorizations given by matrices, all four with
block diagonal matrices, are equal as soon as the products of the blocks are equal. -/
theorem comp_eq_comp_of_fromBlocks {F₀ : Matrix B₀ A₀ (MvPolynomial ι ℚ)}
    {F₁ : Matrix B₁ A₁ (MvPolynomial ι ℚ)} {F₀' : Matrix E₀ B₀ (MvPolynomial ι ℚ)}
    {F₁' : Matrix E₁ B₁ (MvPolynomial ι ℚ)} {U₀ : Matrix B₀' A₀ (MvPolynomial ι ℚ)}
    {U₁ : Matrix B₁' A₁ (MvPolynomial ι ℚ)} {U₀' : Matrix E₀ B₀' (MvPolynomial ι ℚ)}
    {U₁' : Matrix E₁ B₁' (MvPolynomial ι ℚ)} (k₀ : F₀' * F₀ = U₀' * U₀)
    (k₁ : F₁' * F₁ = U₁' * U₁)
    {φ : ofMatrix (n := n) (w := w) a₀ a₁ DA₀ DA₁ hA₀ hA₁ hA₁₀ hA₀₁
      ⟶ ofMatrix (n := n) (w := w) b₀ b₁ DB₀ DB₁ hB₀ hB₁ hB₁₀ hB₀₁}
    {φ' : ofMatrix (n := n) (w := w) b₀ b₁ DB₀ DB₁ hB₀ hB₁ hB₁₀ hB₀₁
      ⟶ ofMatrix (n := n) (w := w) e₀ e₁ DE₀ DE₁ hE₀ hE₁ hE₁₀ hE₀₁}
    {ψ : ofMatrix (n := n) (w := w) a₀ a₁ DA₀ DA₁ hA₀ hA₁ hA₁₀ hA₀₁
      ⟶ ofMatrix (n := n) (w := w) b₀' b₁' DB₀' DB₁' hB₀' hB₁' hB₁₀' hB₀₁'}
    {ψ' : ofMatrix (n := n) (w := w) b₀' b₁' DB₀' DB₁' hB₀' hB₁' hB₁₀' hB₀₁'
      ⟶ ofMatrix (n := n) (w := w) e₀ e₁ DE₀ DE₁ hE₀ hE₁ hE₁₀ hE₀₁}
    (hφ : φ.1 = Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁))
    (hφ' : φ'.1 = Matrix.toLin' (Matrix.fromBlocks F₀' 0 0 F₁'))
    (hψ : ψ.1 = Matrix.toLin' (Matrix.fromBlocks U₀ 0 0 U₁))
    (hψ' : ψ'.1 = Matrix.toLin' (Matrix.fromBlocks U₀' 0 0 U₁')) : φ ≫ φ' = ψ ≫ ψ' := by
  refine Subtype.ext (LinearMap.ext fun (x : A₀ ⊕ A₁ → MvPolynomial ι ℚ) => ?_)
  refine (comp_apply_of_fromBlocks hφ hφ' x).trans ?_
  refine Eq.trans ?_ (comp_apply_of_fromBlocks hψ hψ' x).symm
  rw [k₀, k₁]

/-- Two composites of homomorphisms between factorizations given by matrices, all four with
block diagonal matrices, are opposite as soon as the products of the blocks are opposite. -/
theorem comp_eq_neg_comp_of_fromBlocks {F₀ : Matrix B₀ A₀ (MvPolynomial ι ℚ)}
    {F₁ : Matrix B₁ A₁ (MvPolynomial ι ℚ)} {F₀' : Matrix E₀ B₀ (MvPolynomial ι ℚ)}
    {F₁' : Matrix E₁ B₁ (MvPolynomial ι ℚ)} {U₀ : Matrix B₀' A₀ (MvPolynomial ι ℚ)}
    {U₁ : Matrix B₁' A₁ (MvPolynomial ι ℚ)} {U₀' : Matrix E₀ B₀' (MvPolynomial ι ℚ)}
    {U₁' : Matrix E₁ B₁' (MvPolynomial ι ℚ)} (k₀ : F₀' * F₀ = -(U₀' * U₀))
    (k₁ : F₁' * F₁ = -(U₁' * U₁))
    {φ : ofMatrix (n := n) (w := w) a₀ a₁ DA₀ DA₁ hA₀ hA₁ hA₁₀ hA₀₁
      ⟶ ofMatrix (n := n) (w := w) b₀ b₁ DB₀ DB₁ hB₀ hB₁ hB₁₀ hB₀₁}
    {φ' : ofMatrix (n := n) (w := w) b₀ b₁ DB₀ DB₁ hB₀ hB₁ hB₁₀ hB₀₁
      ⟶ ofMatrix (n := n) (w := w) e₀ e₁ DE₀ DE₁ hE₀ hE₁ hE₁₀ hE₀₁}
    {ψ : ofMatrix (n := n) (w := w) a₀ a₁ DA₀ DA₁ hA₀ hA₁ hA₁₀ hA₀₁
      ⟶ ofMatrix (n := n) (w := w) b₀' b₁' DB₀' DB₁' hB₀' hB₁' hB₁₀' hB₀₁'}
    {ψ' : ofMatrix (n := n) (w := w) b₀' b₁' DB₀' DB₁' hB₀' hB₁' hB₁₀' hB₀₁'
      ⟶ ofMatrix (n := n) (w := w) e₀ e₁ DE₀ DE₁ hE₀ hE₁ hE₁₀ hE₀₁}
    (hφ : φ.1 = Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁))
    (hφ' : φ'.1 = Matrix.toLin' (Matrix.fromBlocks F₀' 0 0 F₁'))
    (hψ : ψ.1 = Matrix.toLin' (Matrix.fromBlocks U₀ 0 0 U₁))
    (hψ' : ψ'.1 = Matrix.toLin' (Matrix.fromBlocks U₀' 0 0 U₁')) : φ ≫ φ' = -(ψ ≫ ψ') := by
  have e : Matrix.fromBlocks (-(U₀' * U₀)) 0 0 (-(U₁' * U₁))
      = -Matrix.fromBlocks (U₀' * U₀) 0 0 (U₁' * U₁) := by
    simp only [Matrix.fromBlocks_neg, neg_zero]
  refine Subtype.ext (LinearMap.ext fun (x : A₀ ⊕ A₁ → MvPolynomial ι ℚ) => ?_)
  refine (comp_apply_of_fromBlocks hφ hφ' x).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg (comp_apply_of_fromBlocks hψ hψ' x)).symm
  rw [k₀, k₁, e, Matrix.neg_mulVec]
  rfl

end Comp

section SMul

variable {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
  {deg₀ deg₀' : G₀ → ℤ} {deg₁ deg₁' : G₁ → ℤ} {D₀ D₀' : Matrix G₁ G₀ (MvPolynomial ι ℚ)}
  {D₁ D₁' : Matrix G₀ G₁ (MvPolynomial ι ℚ)}
  {h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i)}
  {h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i)}
  {h₁₀ : D₁ * D₀ = w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ))}
  {h₀₁ : D₀ * D₁ = w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))}
  {h₀' : ∀ i j, HasDegree (D₀' i j) (deg₀' j + (n + 1) - deg₁' i)}
  {h₁' : ∀ i j, HasDegree (D₁' i j) (deg₁' j + (n + 1) - deg₀' i)}
  {h₁₀' : D₁' * D₀' = w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ))}
  {h₀₁' : D₀' * D₁' = w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))}

/-- Two factorizations given by matrices over the same index sets, with the same degrees of the
basis elements, whose matrices agree up to two rational numbers `ε₀`, `ε₁` of square `1`, are
isomorphic: the isomorphism multiplies the even part by `ε₀` and the odd part by `ε₁`. -/
noncomputable def isoOfMatrixSMul (ε₀ ε₁ : ℚ) (hε₀ : ε₀ * ε₀ = 1) (hε₁ : ε₁ * ε₁ = 1)
    (hdeg₀ : ∀ i, deg₀ i = deg₀' i) (hdeg₁ : ∀ i, deg₁ i = deg₁' i)
    (hD₀ : (MvPolynomial.C ε₁ : MvPolynomial ι ℚ) • D₀
      = (MvPolynomial.C ε₀ : MvPolynomial ι ℚ) • D₀')
    (hD₁ : (MvPolynomial.C ε₀ : MvPolynomial ι ℚ) • D₁
      = (MvPolynomial.C ε₁ : MvPolynomial ι ℚ) • D₁') :
    ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁
      ≅ ofMatrix (n := n) (w := w) deg₀' deg₁' D₀' D₁' h₀' h₁' h₁₀' h₀₁' :=
  ofMatrixIso (MvPolynomial.C ε₀ • 1) (MvPolynomial.C ε₀ • 1) (MvPolynomial.C ε₁ • 1)
    (MvPolynomial.C ε₁ • 1)
    (fun i j => hasDegree_C_smul_one_apply ε₀ i j fun e => by rw [e, hdeg₀, sub_self])
    (fun i j => hasDegree_C_smul_one_apply ε₀ i j fun e => by rw [e, hdeg₀, sub_self])
    (fun i j => hasDegree_C_smul_one_apply ε₁ i j fun e => by rw [e, hdeg₁, sub_self])
    (fun i j => hasDegree_C_smul_one_apply ε₁ i j fun e => by rw [e, hdeg₁, sub_self])
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← MvPolynomial.C_mul, hε₀,
      MvPolynomial.C_1, one_smul])
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← MvPolynomial.C_mul, hε₀,
      MvPolynomial.C_1, one_smul])
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← MvPolynomial.C_mul, hε₁,
      MvPolynomial.C_1, one_smul])
    (by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← MvPolynomial.C_mul, hε₁,
      MvPolynomial.C_1, one_smul])
    (by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, hD₀])
    (by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, hD₁])

end SMul

end GradedFactorization

end MatrixFactorization
