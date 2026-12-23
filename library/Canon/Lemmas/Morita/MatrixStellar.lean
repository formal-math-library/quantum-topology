/-
The columns and rows as a 1-morphism of stellar algebras from the ground ring to the matrices.
-/
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.StellarExamples
import Canon.Lemmas.Morita.TensorTriple
import Canon.Morita.Transfer

/-!
# The transpose as the transfer of the stellar structure of the ground ring

Let `k` be a commutative ring and `ι` a finite type with a chosen element. The transfer of the
stellar structure of `k` along the Morita context of column and row vectors between `k` and the
matrix algebra `M_ι(k)` is the stellar structure of the transpose:

* `Morita.Stellar.transpose k ι`: the stellar structure of `M_ι(k)` given by the transpose;
* `Morita.Context.matrixTransferIso k ι`: the isomorphism of Morita contexts from the
  transferred context to the context of the transpose, `v ⊗ (a ⊗ v') ↦ a • vecMulVec v v'` on
  the first bimodule and `(w ⊗ b) ⊗ w' ↦ b • vecMulVec w w'` on the second;
* `Morita.Context.matrixTransferIso_comp_σ`: it respects the two structure isomorphisms.
-/

universe u

open CategoryTheory Bicategory MulOpposite Matrix

namespace Morita

variable (k : Type u) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]

namespace Stellar

/-- The stellar structure of the matrix algebra `M_ι(k)` given by the transpose. -/
def transpose : Stellar (Alg2.of k (Matrix ι ι k)) :=
  ofInvolution (A := Alg2.of k (Matrix ι ι k)) (Matrix.transposeAlgEquiv ι k k) fun _ => rfl

end Stellar

namespace Context

open Bimodule

/-- The `k`-trilinear map `(v, a, v') ↦ a • vecMulVec v v'`. -/
def smulVecMulVec : (ι → k) →ₗ[k] k →ₗ[k] (ι → k) →ₗ[k] Matrix ι ι k :=
  (LinearMap.toSpanSingleton k _ (vecMulVecBilin k k)).flip

/-- The ring `k` as a bimodule over `kᵒᵖ` and `k`: the first bimodule of the stellar structure
of `k`. -/
abbrev unitM : Bimodule k kᵐᵒᵖ k k :=
  (Stellar.unit k).s.M.str

/-- The ring `k` as a bimodule over `k` and `kᵒᵖ`: the second bimodule of the stellar structure
of `k`. -/
abbrev unitN : Bimodule k k kᵐᵒᵖ k :=
  (Stellar.unit k).s.N.str

/-- The map `v ⊗ (a ⊗ v') ↦ a • vecMulVec v v'` from the first bimodule of the transfer of the
stellar structure of `k` along the context of columns and rows to the matrices. -/
def matrixTransferMapM : Tensor (row k ι).flip ((unitM k).tensor (row k ι)) →ₗ[k] Matrix ι ι k :=
  Tensor.lift₃ (smulVecMulVec k ι)
    (fun b v a v' => by
      show (a : k) • vecMulVec (b.unop • v) v' = (b.unop * a) • vecMulVec v v'
      rw [Matrix.smul_vecMulVec, smul_smul, mul_comm])
    (fun c v a v' => by
      show (a * c) • vecMulVec v v' = a • vecMulVec v (c • v')
      rw [Matrix.vecMulVec_smul, smul_smul])

/-- The map `X ↦ ∑ i, e_i ⊗ (1 ⊗ (row i of X))` from the matrices to the first bimodule of the
transferred context. -/
def matrixTransferInvM : Matrix ι ι k →ₗ[k] Tensor (row k ι).flip ((unitM k).tensor (row k ι)) :=
  ∑ i, (tmul (row k ι).flip ((unitM k).tensor (row k ι)) (Pi.single i 1)).comp
    ((tmul (unitM k) (row k ι) 1).comp (LinearMap.proj i : Matrix ι ι k →ₗ[k] ι → k))

theorem matrixTransferMapM_invM (X : Matrix ι ι k) :
    matrixTransferMapM k ι (matrixTransferInvM k ι X) = X := by
  have h : matrixTransferMapM k ι (matrixTransferInvM k ι X) =
      ∑ i, (1 : k) • vecMulVec (Pi.single i (1 : k)) (X i) :=
    (congrArg (matrixTransferMapM k ι) (LinearMap.sum_apply _ _ X)).trans
      (map_sum (matrixTransferMapM k ι) _ _)
  rw [h]
  ext a b
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

theorem matrixTransferInvM_mapM (v : ι → k) (a : k) (v' : ι → k) :
    matrixTransferInvM k ι (a • vecMulVec v v') =
      tmul (row k ι).flip ((unitM k).tensor (row k ι)) v (tmul (unitM k) (row k ι) a v') := by
  have h : ∀ i : ι,
      tmul (row k ι).flip ((unitM k).tensor (row k ι)) (Pi.single i 1)
          (tmul (unitM k) (row k ι) 1 ((a • vecMulVec v v' : Matrix ι ι k) i)) =
        tmul (row k ι).flip ((unitM k).tensor (row k ι)) (Pi.single i (v i))
          (tmul (unitM k) (row k ι) a v') := fun i => by
    have h₁ : (a • vecMulVec v v' : Matrix ι ι k) i = (a * v i) • v' := by
      ext j
      simp [vecMulVec_apply, mul_assoc]
    have h₂ : (Pi.single i (v i) : ι → k) = v i • Pi.single i (1 : k) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have h₃ : tmul (unitM k) (row k ι) a v' = a • tmul (unitM k) (row k ι) 1 v' := by
      rw [← LinearMap.smul_apply, ← map_smul, smul_eq_mul, mul_one]
    rw [h₁, h₂, h₃]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  refine (LinearMap.sum_apply _ _ _).trans ((Finset.sum_congr rfl fun i _ => h i).trans ?_)
  rw [← LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single]

/-- The map `(w ⊗ b) ⊗ w' ↦ b • vecMulVec w w'` from the second bimodule of the transfer of the
stellar structure of `k` along the context of columns and rows to the matrices. -/
def matrixTransferMapN :
    Tensor ((column k ι).tensor (unitN k)) (column k ι).flip →ₗ[k] Matrix ι ι k :=
  Tensor.lift₃' (smulVecMulVec k ι)
    (fun b w a w' => by
      show (a : k) • vecMulVec (b • w) w' = (b * a) • vecMulVec w w'
      rw [Matrix.smul_vecMulVec, smul_smul, mul_comm])
    (fun c w a w' => by
      show (a * c.unop) • vecMulVec w w' = a • vecMulVec w (c.unop • w')
      rw [Matrix.vecMulVec_smul, smul_smul])

/-- The map `X ↦ ∑ j, ((column j of X) ⊗ 1) ⊗ e_j` from the matrices to the second bimodule of
the transferred context. -/
def matrixTransferInvN :
    Matrix ι ι k →ₗ[k] Tensor ((column k ι).tensor (unitN k)) (column k ι).flip :=
  ∑ j, ((tmul ((column k ι).tensor (unitN k)) (column k ι).flip).flip (Pi.single j 1)).comp
    (((tmul (column k ι) (unitN k)).flip 1).comp
      ((LinearMap.proj j : Matrix ι ι k →ₗ[k] ι → k).comp
        (Matrix.transposeLinearEquiv ι ι k k).toLinearMap))

theorem matrixTransferMapN_invN (X : Matrix ι ι k) :
    matrixTransferMapN k ι (matrixTransferInvN k ι X) = X := by
  have h : matrixTransferMapN k ι (matrixTransferInvN k ι X) =
      ∑ j, (1 : k) • vecMulVec (Xᵀ j) (Pi.single j (1 : k)) :=
    (congrArg (matrixTransferMapN k ι) (LinearMap.sum_apply _ _ X)).trans
      (map_sum (matrixTransferMapN k ι) _ _)
  rw [h]
  ext a b
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

theorem matrixTransferInvN_mapN (w : ι → k) (b : k) (w' : ι → k) :
    matrixTransferInvN k ι (b • vecMulVec w w') =
      tmul ((column k ι).tensor (unitN k)) (column k ι).flip (tmul (column k ι) (unitN k) w b)
        w' := by
  have h : ∀ j : ι,
      tmul ((column k ι).tensor (unitN k)) (column k ι).flip
          (tmul (column k ι) (unitN k) ((b • vecMulVec w w' : Matrix ι ι k)ᵀ j) 1)
          (Pi.single j 1) =
        tmul ((column k ι).tensor (unitN k)) (column k ι).flip
          (tmul (column k ι) (unitN k) w b) (Pi.single j (w' j)) := fun j => by
    have h₁ : (b • vecMulVec w w' : Matrix ι ι k)ᵀ j = (b * w' j) • w := by
      ext i
      simp only [transpose_apply, smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h₂ : (Pi.single j (w' j) : ι → k) = w' j • Pi.single j (1 : k) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have h₃ : tmul (column k ι) (unitN k) w b = b • tmul (column k ι) (unitN k) w 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h₁, h₂, h₃]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  refine (LinearMap.sum_apply _ _ _).trans ((Finset.sum_congr rfl fun j _ => h j).trans ?_)
  rw [← map_sum, Finset.univ_sum_single]

variable [Inhabited ι]

/-- The isomorphism `v ⊗ (a ⊗ v') ↦ a • vecMulVec v v'` of bimodules from the first bimodule of
the transfer of the stellar structure of `k` along the context of columns and rows to the first
bimodule of the stellar structure of the transpose. -/
def matrixTransferIsoM :
    (transfer (matrix k ι) (Stellar.unit k).s).M ≅ (Stellar.transpose k ι).s.M :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap (matrixTransferMapM k ι) (matrixTransferInvM k ι)
      (LinearMap.ext (matrixTransferMapM_invM k ι))
      (Tensor.ext₃ fun v a v' => matrixTransferInvM_mapM k ι v a v'))
    (Tensor.isHom_of_tmul₃
      (fun (X : (Matrix ι ι k)ᵐᵒᵖ) (v : ι → k) (a : k) (v' : ι → k) => by
        show a • vecMulVec (v ᵥ* X.unop) v' = X.unopᵀ * (a • vecMulVec v v')
        rw [Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.mulVec_transpose])
      (fun (X : (Matrix ι ι k)ᵐᵒᵖ) (v : ι → k) (a : k) (v' : ι → k) => by
        show a • vecMulVec v (v' ᵥ* X.unop) = (a • vecMulVec v v') * X.unop
        rw [Matrix.smul_mul, Matrix.vecMulVec_mul]))

/-- The isomorphism `(w ⊗ b) ⊗ w' ↦ b • vecMulVec w w'` of bimodules from the second bimodule
of the transfer of the stellar structure of `k` along the context of columns and rows to the
second bimodule of the stellar structure of the transpose. -/
def matrixTransferIsoN :
    (transfer (matrix k ι) (Stellar.unit k).s).N ≅ (Stellar.transpose k ι).s.N :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap (matrixTransferMapN k ι) (matrixTransferInvN k ι)
      (LinearMap.ext (matrixTransferMapN_invN k ι))
      (Tensor.ext₃' fun w b w' => matrixTransferInvN_mapN k ι w b w'))
    (Tensor.isHom_of_tmul₃'
      (fun (X : Matrix ι ι k) (w : ι → k) (b : k) (w' : ι → k) => by
        show b • vecMulVec (X *ᵥ w) w' = X * (b • vecMulVec w w')
        rw [Matrix.mul_smul, Matrix.mul_vecMulVec])
      (fun (X : (Matrix ι ι k)ᵐᵒᵖᵐᵒᵖ) (w : ι → k) (b : k) (w' : ι → k) => by
        show b • vecMulVec w (X.unop.unop *ᵥ w') = (b • vecMulVec w w') * X.unop.unopᵀ
        rw [Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]))

/-- The isomorphism of Morita contexts from the transfer of the Morita context of the stellar
structure of `k` along the context of columns and rows to the Morita context of the transpose:
`v ⊗ (a ⊗ v') ↦ a • vecMulVec v v'` on the first bimodule and
`(w ⊗ b) ⊗ w' ↦ b • vecMulVec w w'` on the second. -/
def matrixTransferIso :
    transfer (matrix k ι) (Stellar.unit k).s ≅ (Stellar.transpose k ι).s :=
  isoMk (matrixTransferIsoM k ι) (matrixTransferIsoN k ι)
    (Alg2.hom₂_ext₃₃ fun (n₁ : ι → k) (m : k) (n₂ : ι → k) (m₁ : ι → k) (n : k)
        (m₂ : ι → k) => by
      show (op ((m • vecMulVec n₁ n₂) * (n • vecMulVec m₁ m₂))ᵀ : (Matrix ι ι k)ᵐᵒᵖ) =
        op (vecMulVec ((m * ((n₂ ⬝ᵥ m₁) * n)) • m₂) n₁)
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
        smul_smul, smul_smul, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
        Matrix.smul_vecMulVec, mul_comm (n₂ ⬝ᵥ m₁) n, ← mul_assoc])
    (Alg2.hom₂_ext₃₃' fun (m₁ : ι → k) (n : k) (m₂ : ι → k) (n₁ : ι → k) (m : k)
        (n₂ : ι → k) => by
      show (n • vecMulVec m₁ m₂) * (m • vecMulVec n₁ n₂) =
        vecMulVec m₁ ((n * ((n₁ ⬝ᵥ m₂) * m)) • n₂)
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
        Matrix.vecMulVec_smul, smul_smul, smul_smul, dotProduct_comm m₂ n₁,
        mul_comm (n₁ ⬝ᵥ m₂) m, ← mul_assoc])

/-- The isomorphism from the transfer of the stellar structure of `k` along the context of
columns and rows to the stellar structure of the transpose respects the structure isomorphisms:
the transferred one exchanges the two outer factors, and the transpose of `vecMulVec v v'` is
`vecMulVec v' v`. -/
theorem matrixTransferIso_comp_σ :
    (matrixTransferIso k ι).hom ≫ (Stellar.transpose k ι).σ.hom =
      ((Stellar.unit k).transfer (matrix k ι)).σ.hom ≫ conjMap (matrixTransferIso k ι).hom :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (n₁ : ι → k) (m : k) (n₂ : ι → k) => by
      show (m • vecMulVec n₁ n₂)ᵀ = m • vecMulVec n₂ n₁
      rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec])
    (Alg2.hom₂_ext₃ fun (m₁ : ι → k) (n : k) (m₂ : ι → k) => by
      show (n • vecMulVec m₁ m₂)ᵀ = n • vecMulVec m₂ m₁
      rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec])

end Context

end Morita
