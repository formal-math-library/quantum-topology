/-
The torsion of an acyclic complex of real matrices in terms of its combinatorial Laplacians.
-/
import Canon.Lemmas.Torsion.MatrixComplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The torsion of a complex of real matrices and its Laplacians

A sequence of real matrices `M n` with `M n * M (n + 1) = 0` is a chain complex of coordinate
spaces (`Torsion.matrixComplex`), which carry the standard inner products.  Its combinatorial
Laplacians are `Δ_0 = M 0 * (M 0)ᵀ` and `Δ_{n + 1} = (M n)ᵀ * M n + M (n + 1) * (M (n + 1))ᵀ`.

* `Torsion.acyclic_matrixComplex_iff_det_ne_zero`: the complex is acyclic exactly when all the
  Laplacians are invertible.
* `Torsion.inv_abs_acyclicTorsion_matrixComplex`: for an acyclic complex, the inverse of the
  absolute value of the torsion in the standard bases is the product of the powers
  `(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)` (Ray and Singer, *R-torsion and the Laplacian on
  Riemannian manifolds*, Proposition 1.7).

The torsion is computed with the auxiliary sequences `b_{n + 1}` formed by orthonormal bases of
the orthogonal complements of the kernels of the matrices `M n`
(`Torsion.exists_orthonormal_columns`): the determinant `[∂(b_{n + 1}) b_n / c_n]` has the square
`γ_n = det ((M n * B n)ᵀ * (M n * B n))`, and `det Δ_{n + 1} = γ_{n + 1} * γ_n`
(`Torsion.sq_bracket_and_det_of_blocks`).
-/

open Matrix

namespace Torsion

/-! ### Real matrices -/

/-- A real matrix `A` has a matrix `B` whose columns are an orthonormal basis of the orthogonal
complement of the kernel of `A`: the columns are orthonormal, `A` does not change under the
orthogonal projection `B * Bᵀ` onto their span, and they are orthogonal to every vector killed
by `A`. -/
theorem exists_orthonormal_columns {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ∃ (k : ℕ) (B : Matrix n (Fin k) ℝ), Bᵀ * B = 1 ∧ A * (B * Bᵀ) = A ∧
      ∀ x, A *ᵥ x = 0 → Bᵀ *ᵥ x = 0 := by
  classical
  let f : EuclideanSpace ℝ n →ₗ[ℝ] (m → ℝ) :=
    (Matrix.mulVecLin A).comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  have hf : ∀ x, f x = A *ᵥ x.ofLp := fun x => rfl
  let K : Submodule ℝ (EuclideanSpace ℝ n) := (LinearMap.ker f)ᗮ
  let b := stdOrthonormalBasis ℝ K
  have hinner : ∀ x y : EuclideanSpace ℝ n, inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    intro x y
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  set B : Matrix n (Fin (Module.finrank ℝ K)) ℝ :=
    Matrix.of fun a j => (b j : EuclideanSpace ℝ n).ofLp a with hBdef
  have hBt : ∀ (x : n → ℝ) j,
      (Bᵀ *ᵥ x) j = inner ℝ (b j : EuclideanSpace ℝ n) (WithLp.toLp 2 x) := by
    intro x j
    rw [hinner]
    rfl
  have hB1 : Bᵀ * B = 1 := by
    ext j j'
    have h := (orthonormal_iff_ite.1 b.orthonormal) j j'
    rw [Submodule.coe_inner, hinner] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h
  have hB3 : ∀ x : n → ℝ, A *ᵥ x = 0 → Bᵀ *ᵥ x = 0 := by
    intro x hx
    ext j
    have hmem : WithLp.toLp 2 x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, hf, hx]
    have h1 := (Submodule.mem_orthogonal _ _).1 (b j).2 _ hmem
    rw [hBt, real_inner_comm]
    exact h1
  have hB2 : ∀ y : n → ℝ, Bᵀ *ᵥ y = 0 → A *ᵥ y = 0 := by
    intro y hy
    have hmem : WithLp.toLp 2 y ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have h1 := congrArg Subtype.val (b.sum_repr' ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      rw [← h1, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, ← hBt, hy]
      simp
    rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, hf] at hmem
    exact hmem
  refine ⟨Module.finrank ℝ K, B, hB1, ?_, hB3⟩
  apply Matrix.mulVec_injective
  funext x
  have h0 : Bᵀ *ᵥ (x - (B * Bᵀ) *ᵥ x) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB1, Matrix.one_mul,
      sub_self]
  have h1 := hB2 _ h0
  rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec] at h1
  exact h1.symm

/-- If the Laplacian `Aᵀ A + B Bᵀ` of two real matrices kills a vector, so do `A` and `Bᵀ`. -/
theorem mulVec_eq_zero_of_laplacian_mulVec_eq_zero {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : n → ℝ)
    (hv : (Aᵀ * A + B * Bᵀ) *ᵥ v = 0) : A *ᵥ v = 0 ∧ Bᵀ *ᵥ v = 0 := by
  have hA : v ⬝ᵥ (Aᵀ * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hB : v ⬝ᵥ (B * Bᵀ) *ᵥ v = (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h1 : v ⬝ᵥ (Aᵀ * A + B * Bᵀ) *ᵥ v =
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add, hA, hB]
  rw [hv, dotProduct_zero] at h1
  have ha : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb : 0 ≤ (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact ⟨dotProduct_self_eq_zero.1 (le_antisymm (by linarith) ha),
    dotProduct_self_eq_zero.1 (le_antisymm (by linarith) hb)⟩

/-- If the Laplacian `Aᵀ A + B Bᵀ` of two real matrices with `A B = 0` is invertible, every
vector killed by `A` is in the image of `B`. -/
theorem exists_mulVec_eq_of_det_laplacian_ne_zero {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) (hAB : A * B = 0)
    (hdet : (Aᵀ * A + B * Bᵀ).det ≠ 0) (x : n → ℝ) (hx : A *ᵥ x = 0) : ∃ y, B *ᵥ y = x := by
  set L := Aᵀ * A + B * Bᵀ with hL
  have hBA : Bᵀ * Aᵀ = 0 := by rw [← transpose_mul, hAB, transpose_zero]
  have hLB : L * (B * Bᵀ) = B * Bᵀ * L := by
    rw [hL, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc Aᵀ A, ← Matrix.mul_assoc A B, hAB,
      Matrix.mul_assoc B Bᵀ (Aᵀ * A), ← Matrix.mul_assoc Bᵀ Aᵀ, hBA]
    simp
  have hLx : L *ᵥ x = (B * Bᵀ) *ᵥ x := by
    rw [hL, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx]
    simp
  refine ⟨Bᵀ *ᵥ (L⁻¹ *ᵥ x), ?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  have h : L * (B * (Bᵀ * L⁻¹)) = B * Bᵀ := by
    rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc L, hLB, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
  simp only [Matrix.mulVec_mulVec]
  rw [h, hLx]

/-- The product of the powers `D_q ^ ((-1) ^ (q + 1) * q / 2)` for positive numbers `β_q` and
`D_{q + 1} = β_{q + 1} ^ 2 * β_q ^ 2`: it is the inverse of the alternating product of the
`β_q`, up to a power of the last one. -/
theorem prod_rpow_eq_inv_prod_zpow (β D : ℕ → ℝ) (hβ : ∀ q, 0 < β q)
    (hDs : ∀ n, D (n + 1) = β (n + 1) ^ 2 * β n ^ 2) (m : ℕ) :
    ∏ q ∈ Finset.range (m + 1), D q ^ ((((-1) ^ (q + 1) * q : ℤ) : ℝ) / 2) =
      (∏ q ∈ Finset.range (m + 1), β q ^ ((-1 : ℤ) ^ (q + 1)))⁻¹ *
        β m ^ ((-1 : ℤ) ^ (m + 1) * (m + 1)) := by
  induction m with
  | zero =>
    have h0 : β 0 ≠ 0 := (hβ 0).ne'
    simp [h0]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ _ (m + 1), hDs]
    have hx := hβ (m + 1)
    have hy := hβ m
    have hxy : β (m + 1) ^ 2 * β m ^ 2 = (β (m + 1) * β m) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow]
    rw [hxy, ← Real.rpow_mul (mul_pos hx hy).le, mul_div_cancel₀ _ (two_ne_zero' ℝ),
      Real.rpow_intCast, mul_zpow, mul_inv]
    generalize (∏ q ∈ Finset.range (m + 1), β q ^ ((-1 : ℤ) ^ (q + 1)))⁻¹ = Q
    have e1 : ((-1 : ℤ) ^ (m + 1 + 1) * ((m + 1 : ℕ) : ℤ)) =
        -((-1 : ℤ) ^ (m + 1) * (m + 1)) := by
      push_cast; ring
    have e2 : ((-1 : ℤ) ^ (m + 1 + 1) * (((m + 1 : ℕ) : ℤ) + 1)) =
        -((-1 : ℤ) ^ (m + 1) * (m + 1)) - (-1 : ℤ) ^ (m + 1) := by
      push_cast; ring
    have e3 : ((-1 : ℤ) ^ (m + 1 + 1)) = -(-1 : ℤ) ^ (m + 1) := by ring
    rw [e1, e2, e3, zpow_sub₀ hx.ne', _root_.zpow_neg, _root_.zpow_neg, _root_.zpow_neg,
      inv_inv]
    have h1 : β m ^ ((-1 : ℤ) ^ (m + 1) * (m + 1)) ≠ 0 := zpow_ne_zero _ hy.ne'
    have h2 : β (m + 1) ^ ((-1 : ℤ) ^ (m + 1) * (m + 1)) ≠ 0 := zpow_ne_zero _ hx.ne'
    have h3 : β (m + 1) ^ ((-1 : ℤ) ^ (m + 1)) ≠ 0 := zpow_ne_zero _ hx.ne'
    field_simp

/-! ### Exactness and acyclicity -/

section Exact

variable {F : Type} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)

/-- A complex of matrices is acyclic if it is exact: the first matrix is onto and every vector
killed by a matrix is in the image of the next one. -/
theorem acyclic_matrixComplex_of_exact (h0 : ∀ x : ι 0 → F, ∃ y, M 0 *ᵥ y = x)
    (hex : ∀ n (x : ι (n + 1) → F), M n *ᵥ x = 0 → ∃ y, M (n + 1) *ᵥ y = x) :
    (matrixComplex M hM).Acyclic := by
  refine acyclic_of_subsingleton_homology _ fun i => ⟨fun ξ η => ?_⟩
  suffices h : ∀ ξ : (matrixComplex M hM).homology i, ξ = 0 by rw [h ξ, h η]
  intro ξ
  obtain ⟨z, rfl⟩ := homologyπ_surjective (matrixComplex M hM) i ξ
  rw [homologyπ_eq_zero_iff]
  cases i with
  | zero =>
    obtain ⟨y, hy⟩ := h0 (((matrixComplex M hM).iCycles 0).hom z)
    exact ⟨y, (matrixComplex_d_apply M hM 0 y).trans hy⟩
  | succ n =>
    have hz := d_iCycles_apply (matrixComplex M hM) (n + 1) n z
    obtain ⟨y, hy⟩ := hex n _ ((matrixComplex_d_apply M hM n _).symm.trans hz)
    exact ⟨y, (matrixComplex_d_apply M hM (n + 1) y).trans hy⟩



/-- In an acyclic complex of matrices every vector killed by a matrix is in the image of the
next one. -/
theorem exists_mulVec_succ_eq_of_acyclic (hC : (matrixComplex M hM).Acyclic) (n : ℕ)
    (x : ι (n + 1) → F) (hx : M n *ᵥ x = 0) : ∃ y, M (n + 1) *ᵥ y = x := by
  obtain ⟨z, hz⟩ := exists_cycle_of_d_eq_zero (matrixComplex M hM) n x
    ((matrixComplex_d_apply M hM n x).trans hx)
  have hsub := subsingleton_homology_of_acyclic (matrixComplex M hM) hC (n + 1)
  have h0 : ((matrixComplex M hM).homologyπ (n + 1)).hom z = 0 := hsub.elim _ _
  obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff (matrixComplex M hM) (n + 1) z).1 h0
  exact ⟨y, (matrixComplex_d_apply M hM (n + 1) y).symm.trans (hy.trans hz)⟩

end Exact

/-! ### The Laplacians and the torsion -/

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) ℝ) (hM : ∀ n, M n * M (n + 1) = 0)

/-- **Hodge theory of a finite complex.**  A complex of real matrices is acyclic exactly when its
combinatorial Laplacians `Δ_0 = M 0 * (M 0)ᵀ` and
`Δ_{n + 1} = (M n)ᵀ * M n + M (n + 1) * (M (n + 1))ᵀ` are invertible. -/
theorem acyclic_matrixComplex_iff_det_ne_zero (Δ : ∀ n, Matrix (ι n) (ι n) ℝ)
    (hΔ0 : Δ 0 = M 0 * (M 0)ᵀ)
    (hΔs : ∀ n, Δ (n + 1) = (M n)ᵀ * M n + M (n + 1) * (M (n + 1))ᵀ) :
    (matrixComplex M hM).Acyclic ↔ ∀ n, (Δ n).det ≠ 0 := by
  constructor
  · intro hC n
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv0, hv⟩
    apply hv0
    cases n with
    | zero =>
      rw [hΔ0] at hv
      have h1 : (0 : Matrix (ι 0) (ι 0) ℝ)ᵀ * 0 + M 0 * (M 0)ᵀ = M 0 * (M 0)ᵀ := by
        rw [Matrix.mul_zero, zero_add]
      have h2 := (mulVec_eq_zero_of_laplacian_mulVec_eq_zero (0 : Matrix (ι 0) (ι 0) ℝ) (M 0) v
        (by rw [h1]; exact hv)).2
      obtain ⟨y, rfl⟩ := exists_mulVec_eq_of_acyclic M hM hC v
      have h3 := (mulVec_eq_zero_of_laplacian_mulVec_eq_zero (M 0) (0 : Matrix (ι 1) (ι 1) ℝ) y
        (by rw [Matrix.zero_mul, add_zero, ← Matrix.mulVec_mulVec]; exact h2)).1
      exact h3
    | succ n =>
      rw [hΔs] at hv
      obtain ⟨h1, h2⟩ := mulVec_eq_zero_of_laplacian_mulVec_eq_zero (M n) (M (n + 1)) v hv
      obtain ⟨y, rfl⟩ := exists_mulVec_succ_eq_of_acyclic M hM hC n v h1
      have h3 := (mulVec_eq_zero_of_laplacian_mulVec_eq_zero (M (n + 1))
        (0 : Matrix (ι (n + 1 + 1)) (ι (n + 1 + 1)) ℝ) y
        (by rw [Matrix.zero_mul, add_zero, ← Matrix.mulVec_mulVec]; exact h2)).1
      exact h3
  · intro hdet
    refine acyclic_matrixComplex_of_exact M hM (fun x => ?_) (fun n x hx => ?_)
    · refine exists_mulVec_eq_of_det_laplacian_ne_zero (0 : Matrix (ι 0) (ι 0) ℝ) (M 0)
        (Matrix.zero_mul _) ?_ x (Matrix.zero_mulVec _)
      rw [Matrix.mul_zero, zero_add, ← hΔ0]
      exact hdet 0
    · refine exists_mulVec_eq_of_det_laplacian_ne_zero (M n) (M (n + 1)) (hM n) ?_ x hx
      rw [← hΔs]
      exact hdet (n + 1)

variable {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))

/-- The determinants of the torsion and of the Laplacian in one degree.  Let the vectors `v` of
the chain space of degree `n` be the columns of a matrix `W` followed by the columns of a matrix
`Bp`, as many as the vectors of the standard basis, with `Wᵀ * Bp = 0` and orthonormal columns
of `Bp`.  Then the square of the determinant of `v` in the standard basis is the Gram
determinant `det (Wᵀ * W)`; and a matrix `L` that has, on these vectors, the blocks
`(Wᵀ * W) * (Wᵀ * W)`, `0`, `0` and `Gp` has the determinant `det (Wᵀ * W) * det Gp`. -/
theorem sq_bracket_and_det_of_blocks {n a b : ℕ} (v : Fin (a + b) → (ι n → ℝ))
    (hK : N n = a + b) (W : Matrix (ι n) (Fin a) ℝ) (Bp : Matrix (ι n) (Fin b) ℝ)
    (hW : ∀ x j, W x j = v (Fin.castAdd b j) x) (hB : ∀ x j, Bp x j = v (Fin.natAdd a j) x)
    (L : Matrix (ι n) (ι n) ℝ) (G : Matrix (Fin a) (Fin a) ℝ) (Gp : Matrix (Fin b) (Fin b) ℝ)
    (h1 : Wᵀ * W = G) (h2 : Wᵀ * Bp = 0) (h3 : Bpᵀ * Bp = 1)
    (h4 : Wᵀ * L * W = G * G) (h5 : Wᵀ * L * Bp = 0) (h6 : Bpᵀ * L * W = 0)
    (h7 : Bpᵀ * L * Bp = Gp) (hG : G.det ≠ 0) :
    bracket (matrixBasis M hM e n) v ^ 2 = G.det ∧ L.det = G.det * Gp.det := by
  classical
  let σ : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let P : Matrix (ι n) (Fin a ⊕ Fin b) ℝ := Matrix.fromCols W Bp
  have hP : ∀ x s, P x s = v (σ s) x := by
    rintro x (j | j)
    · exact hW x j
    · exact hB x j
  let τ : ι n ≃ Fin a ⊕ Fin b := (e n).trans ((finCongr hK).trans σ.symm)
  let P' : Matrix (ι n) (ι n) ℝ := P.submatrix id τ
  have hbr : bracket (matrixBasis M hM e n) v = P'.det := by
    unfold bracket
    rw [dif_pos hK, Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self (e n).symm P']
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply]
    refine (matrixBasis_repr M hM e n (v (Fin.cast hK j)) i).trans ?_
    change _ = P ((e n).symm i) (τ ((e n).symm j))
    rw [hP]
    simp [τ, σ]
  have h2' : Bpᵀ * W = 0 := by
    have := congrArg Matrix.transpose h2
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have hPP : Pᵀ * P = Matrix.fromBlocks G 0 0 1 := by
    rw [transpose_fromCols, fromRows_mul_fromCols, h1, h2, h3, h2']
  have hPLP : Pᵀ * L * P = Matrix.fromBlocks (G * G) 0 0 Gp := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, h4, h5, h6, h7]
  have e1 : (Pᵀ * P).det = P'.det ^ 2 := by
    have : P'ᵀ * P' = (Pᵀ * P).submatrix τ τ := by
      rw [← submatrix_mul_equiv (e₂ := Equiv.refl _)]
      rfl
    rw [← det_submatrix_equiv_self τ, ← this, det_mul, det_transpose, sq]
  have e2 : (Pᵀ * L * P).det = P'.det ^ 2 * L.det := by
    have : P'ᵀ * L * P' = (Pᵀ * L * P).submatrix τ τ := by
      rw [← submatrix_mul_equiv (e₂ := Equiv.refl _)]
      rfl
    rw [← det_submatrix_equiv_self τ, ← this, det_mul, det_mul, det_transpose]
    ring
  rw [hPP, det_fromBlocks_zero₂₁, det_one, mul_one] at e1
  rw [hPLP, det_fromBlocks_zero₂₁, det_mul, ← e1] at e2
  refine ⟨by rw [hbr, e1], ?_⟩
  have : G.det * L.det = G.det * (G.det * Gp.det) := by rw [← e2]; ring
  exact mul_left_cancel₀ hG this


/-- For a matrix `A` that does not change under the projection `B * Bᵀ`, the matrix `A * Aᵀ`
acts on the columns of `A * B` by their Gram matrix. -/
theorem transpose_mul_mul_mul_self {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (hB : A * (B * Bᵀ) = A) :
    (A * B)ᵀ * (A * Aᵀ) * (A * B) = (A * B)ᵀ * (A * B) * ((A * B)ᵀ * (A * B)) := by
  calc (A * B)ᵀ * (A * Aᵀ) * (A * B) = (A * B)ᵀ * (A * (B * Bᵀ) * Aᵀ) * (A * B) := by rw [hB]
    _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]

/-- **The torsion and the Laplacians** (Ray and Singer).  For a complex of real matrices that
vanishes above degree `m` and whose combinatorial Laplacians `Δ_0 = M 0 * (M 0)ᵀ` and
`Δ_{n + 1} = (M n)ᵀ * M n + M (n + 1) * (M (n + 1))ᵀ` are invertible, the inverse of the
absolute value of the torsion in the standard bases is the product of the powers
`(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)`. -/
theorem inv_abs_acyclicTorsion_matrixComplex (m : ℕ) (hm : ∀ i, m < i → N i = 0)
    (Δ : ∀ n, Matrix (ι n) (ι n) ℝ) (hΔ0 : Δ 0 = M 0 * (M 0)ᵀ)
    (hΔs : ∀ n, Δ (n + 1) = (M n)ᵀ * M n + M (n + 1) * (M (n + 1))ᵀ)
    (hdet : ∀ n, (Δ n).det ≠ 0) :
    |acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e)|⁻¹ =
      ∏ q ∈ Finset.range (m + 1), (Δ q).det ^ ((((-1) ^ (q + 1) * q : ℤ) : ℝ) / 2) := by
  classical
  have hC : (matrixComplex M hM).Acyclic :=
    (acyclic_matrixComplex_iff_det_ne_zero M hM Δ hΔ0 hΔs).2 hdet
  -- orthonormal bases of the complements of the kernels
  choose r' B hB1 hB2 hB3 using fun n => exists_orthonormal_columns (M n)
  have hB4 : ∀ n, (B n)ᵀ * M (n + 1) = 0 := by
    intro n
    apply Matrix.mulVec_injective
    funext y
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hB3 n _ (by rw [Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec])
  have hB4' : ∀ n, (M (n + 1))ᵀ * B n = 0 := by
    intro n
    have := congrArg Matrix.transpose (hB4 n)
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have hWinj : ∀ n, Function.Injective (M n * B n).mulVec := by
    intro n
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin (M n * B n))).2 fun y hy => ?_
    have h1 := hB3 n (B n *ᵥ y) (by rw [Matrix.mulVec_mulVec]; exact hy)
    rwa [Matrix.mulVec_mulVec, hB1, Matrix.one_mulVec] at h1
  have hGpos : ∀ n, 0 < ((M n * B n)ᵀ * (M n * B n)).det := by
    intro n
    have := Matrix.PosDef.conjTranspose_mul_self (M n * B n) (hWinj n)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this.det_pos
  -- the auxiliary sequences of the torsion
  let r : ℕ → ℕ := fun i => Nat.casesOn i 0 r'
  let b : ∀ i, Fin (r i) → (matrixComplex M hM).X i := fun i =>
    Nat.casesOn (motive := fun i => Fin (r i) → (ι i → ℝ)) i (fun j => j.elim0)
      (fun n j x => B n x j)
  let z : ∀ i, Fin 0 → (matrixComplex M hM).cycles i := fun i j => j.elim0
  have hbd : ∀ i (j : Fin (r' i)) (x : ι i),
      boundarySeq (matrixComplex M hM) b (i + 1) i j x = (M i * B i) x j := by
    intro i j x
    exact congrFun (matrixComplex_d_apply M hM i (fun x => B i x j)) x
  have hsum : ∀ i (y : Fin (r' i) → ℝ),
      (∑ j, y j • (fun x => (M i * B i) x j) : ι i → ℝ) = (M i * B i) *ᵥ y := by
    intro i y
    funext x
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hbd' : ∀ i, boundarySeq (matrixComplex M hM) b (i + 1) i =
      fun j x => (M i * B i) x j := fun i => funext fun j => funext fun x => hbd i j x
  have hs : IsSplitting (matrixComplex M hM) (emptyHomologyBasis _ hC) b z := by
    refine ⟨rfl, fun i => ?_, fun i => ?_, fun i j => j.elim0⟩
    · have hli : LinearIndependent ℝ (fun (j : Fin (r' i)) (x : ι i) => (M i * B i) x j) := by
        rw [Fintype.linearIndependent_iff]
        intro y hy
        have hy' : (M i * B i) *ᵥ y = 0 := (hsum i y).symm.trans hy
        have := hWinj i (hy'.trans (Matrix.mulVec_zero _).symm)
        exact fun j => congrFun this j
      rw [hbd']
      exact hli
    · rintro _ ⟨x, rfl⟩
      have hx : ((matrixComplex M hM).d (i + 1) i).hom x =
          (∑ j, ((B i)ᵀ *ᵥ x) j • (fun x => (M i * B i) x j) : ι i → ℝ) := by
        have h1 : ∀ x : ι (i + 1) → ℝ, (M i * B i) *ᵥ ((B i)ᵀ *ᵥ x) = M i *ᵥ x := by
          intro x
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hB2]
        exact (matrixComplex_d_apply M hM i x).trans ((h1 x).symm.trans (hsum i _).symm)
      rw [hx, hbd']
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard := fun i => hs.card_eq (matrixBasis M hM e) i
  -- the determinants of the torsion and of the Laplacians
  have key0 : bracket (matrixBasis M hM e 0) (juxtaposed (matrixComplex M hM) b z 1 0) ^ 2 =
      ((M 0 * B 0)ᵀ * (M 0 * B 0)).det ∧
      (Δ 0).det = ((M 0 * B 0)ᵀ * (M 0 * B 0)).det * (1 : Matrix (Fin 0) (Fin 0) ℝ).det := by
    refine sq_bracket_and_det_of_blocks M hM e (n := 0) (a := r' 0 + 0) (b := 0)
      (juxtaposed (matrixComplex M hM) b z 1 0) (hcard 0) (M 0 * B 0)
      (0 : Matrix (ι 0) (Fin 0) ℝ) (fun x j => ?_) (fun x j => j.elim0) (Δ 0) _ 1 rfl
      ?_ ?_ ?_ ?_ ?_ ?_ (hGpos 0).ne'
    · exact (congrFun (juxtaposed_boundary (matrixComplex M hM) b z 0 j) x).symm ▸ (hbd 0 j x).symm
    · ext i j; exact j.elim0
    · ext i j; exact j.elim0
    · rw [hΔ0]
      exact transpose_mul_mul_mul_self (M 0) (B 0) (hB2 0)
    · ext i j; exact j.elim0
    · ext i j; exact i.elim0
    · ext i j; exact j.elim0
  have keys : ∀ n, bracket (matrixBasis M hM e (n + 1))
        (juxtaposed (matrixComplex M hM) b z (n + 1 + 1) (n + 1)) ^ 2 =
      ((M (n + 1) * B (n + 1))ᵀ * (M (n + 1) * B (n + 1))).det ∧
      (Δ (n + 1)).det = ((M (n + 1) * B (n + 1))ᵀ * (M (n + 1) * B (n + 1))).det *
        ((M n * B n)ᵀ * (M n * B n)).det := by
    intro n
    have hz1 : (M n)ᵀ * M n * (M (n + 1) * B (n + 1)) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M n), hM, Matrix.zero_mul, Matrix.mul_zero]
    have hz2 : (M (n + 1) * B (n + 1))ᵀ * (M n)ᵀ = 0 := by
      rw [← transpose_mul, ← Matrix.mul_assoc, hM, Matrix.zero_mul, transpose_zero]
    refine sq_bracket_and_det_of_blocks M hM e (n := n + 1) (a := r' (n + 1) + 0) (b := r' n)
      (juxtaposed (matrixComplex M hM) b z (n + 1 + 1) (n + 1)) (hcard (n + 1))
      (M (n + 1) * B (n + 1)) (B n) (fun x j => ?_) (fun x j => ?_) (Δ (n + 1)) _ _ rfl
      ?_ (hB1 n) ?_ ?_ ?_ ?_ (hGpos (n + 1)).ne'
    · exact (congrFun (juxtaposed_boundary (matrixComplex M hM) b z (n + 1) j) x).symm ▸
        (hbd (n + 1) j x).symm
    · exact (congrFun (juxtaposed_chain (matrixComplex M hM) b z (n + 1) j) x).symm
    · rw [transpose_mul, Matrix.mul_assoc, hB4', Matrix.mul_zero]
    · rw [hΔs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ ((M n)ᵀ * M n), hz1,
        Matrix.mul_zero, zero_add]
      exact transpose_mul_mul_mul_self (M (n + 1)) (B (n + 1)) (hB2 (n + 1))
    · rw [hΔs, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc _ (M n)ᵀ, hz2,
        Matrix.zero_mul, Matrix.zero_mul, zero_add, Matrix.mul_assoc, Matrix.mul_assoc, hB4',
        Matrix.mul_zero, Matrix.mul_zero]
    · rw [hΔs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ ((M n)ᵀ * M n), hz1,
        Matrix.mul_zero, zero_add, ← Matrix.mul_assoc (B n)ᵀ (M (n + 1)), hB4 n,
        Matrix.zero_mul, Matrix.zero_mul]
    · rw [hΔs, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (B n)ᵀ (M (n + 1)), hB4 n,
        Matrix.zero_mul, Matrix.zero_mul, add_zero, transpose_mul]
      simp only [Matrix.mul_assoc]
  -- the alternating products
  set br : ℕ → ℝ := fun q =>
    bracket (matrixBasis M hM e q) (juxtaposed (matrixComplex M hM) b z (q + 1) q) with hbr
  have hbrsq : ∀ q, br q ^ 2 = ((M q * B q)ᵀ * (M q * B q)).det := by
    intro q
    cases q with
    | zero => exact key0.1
    | succ n => exact (keys n).1
  have hβpos : ∀ q, 0 < |br q| := by
    intro q
    refine abs_pos.2 fun h => ?_
    have h1 := hbrsq q
    rw [h, zero_pow two_ne_zero] at h1
    exact (hGpos q).ne h1
  have hD : ∀ n, (Δ (n + 1)).det = |br (n + 1)| ^ 2 * |br n| ^ 2 := by
    intro n
    rw [sq_abs, sq_abs, hbrsq, hbrsq]
    exact (keys n).2
  have hlast : |br m| = 1 := by
    have hempty : IsEmpty (ι (m + 1)) := by
      have : IsEmpty (Fin (N (m + 1))) := by
        rw [hm (m + 1) (Nat.lt_succ_self m)]
        infer_instance
      exact (e (m + 1)).isEmpty
    have hr : IsEmpty (Fin (r' m)) := by
      refine ⟨fun j => ?_⟩
      have h1 := congrFun (congrFun (hB1 m) j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 : |br m| ^ 2 = 1 := by
      rw [sq_abs, hbrsq, Matrix.det_isEmpty]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h2
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC), torsion_eq_prod hs _ m hm,
    Finset.abs_prod,
    prod_rpow_eq_inv_prod_zpow (fun q => |br q|) (fun q => (Δ q).det) hβpos hD m, hlast,
    _root_.one_zpow, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [abs_zpow]

end Torsion
