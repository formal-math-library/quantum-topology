/-
The Morita context between a commutative ring and a matrix algebra over it.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Canon.Lemmas.Morita.Pairing

/-!
# The Morita context between `k` and the matrices over `k`

Let `k` be a commutative ring and `ι` a finite type with a chosen element. The column vectors
`ι → k` form a bimodule over the matrix algebra `M_ι(k)` (on the left) and `k` (on the right),
the row vectors form a bimodule over `k` and `M_ι(k)`, and the two products `row · column` and
`column · row` identify `row ⊗ column` over `M_ι(k)` with `k` and `column ⊗ row` over `k` with
`M_ι(k)`. This is a Morita context `Morita.Context.matrix k ι` between `k` and `M_ι(k)`, whose
two pairings are `ε (v ⊗ w) = v ⬝ᵥ w` and `η⁻¹ (w ⊗ v) = vecMulVec w v`.
-/

universe u

open CategoryTheory Bicategory MulOpposite Matrix

namespace Morita

variable (k : Type u) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]

namespace Bimodule

/-- The column vectors `ι → k` as a bimodule: the matrices act on the left by `X *ᵥ w` and the
scalars on the right. -/
def column : Bimodule k (Matrix ι ι k) k (ι → k) where
  lsmul := (Matrix.toLinAlgEquiv' : Matrix ι ι k ≃ₐ[k] _).toAlgHom
  rsmul := (Algebra.lsmul k k (ι → k)).comp (AlgEquiv.toOpposite k k).symm.toAlgHom
  lsmul_rsmul X c w := Matrix.mulVec_smul X c.unop w

/-- The row vectors `ι → k` as a bimodule: the scalars act on the left and the matrices on the
right by `v ᵥ* X`. -/
def row : Bimodule k k (Matrix ι ι k) (ι → k) where
  lsmul := Algebra.lsmul k k (ι → k)
  rsmul := AlgHom.ofLinearMap
    { toFun := fun X => Matrix.vecMulLinear X.unop
      map_add' := fun X Y => LinearMap.ext fun v => Matrix.vecMul_add X.unop Y.unop v
      map_smul' := fun c X => LinearMap.ext fun v => Matrix.vecMul_smul v c X.unop }
    (LinearMap.ext fun v => Matrix.vecMul_one v)
    (fun X Y => LinearMap.ext fun v => (Matrix.vecMul_vecMul v Y.unop X.unop).symm)
  lsmul_rsmul c X v := (Matrix.smul_vecMul c v X.unop).symm

variable {k ι}

@[simp]
theorem column_lsmul_apply (X : Matrix ι ι k) (w : ι → k) : (column k ι).lsmul X w = X *ᵥ w :=
  rfl

@[simp]
theorem column_rsmul_apply (c : kᵐᵒᵖ) (w : ι → k) : (column k ι).rsmul c w = c.unop • w :=
  rfl

@[simp]
theorem row_lsmul_apply (c : k) (v : ι → k) : (row k ι).lsmul c v = c • v :=
  rfl

@[simp]
theorem row_rsmul_apply (X : (Matrix ι ι k)ᵐᵒᵖ) (v : ι → k) :
    (row k ι).rsmul X v = v ᵥ* X.unop :=
  rfl

end Bimodule

namespace Context

open Bimodule

/-- The product `column · row`, as a `k`-linear equivalence between `column ⊗ row` over `k` and
the matrix algebra. The inverse sends a matrix `X` to `∑ j, X e_j ⊗ e_j`. -/
def columnRowEquiv : Tensor (column k ι) (row k ι) ≃ₗ[k] Matrix ι ι k :=
  LinearEquiv.ofLinearMap
    (Tensor.lift (vecMulVecBilin k k) fun c w v => by
      simp only [vecMulVecBilin_apply_apply, column_rsmul_apply, row_lsmul_apply, unop_op,
        Matrix.smul_vecMulVec, Matrix.vecMulVec_smul])
    { toFun := fun X => ∑ j, tmul (column k ι) (row k ι) (X *ᵥ Pi.single j 1) (Pi.single j 1)
      map_add' := fun X Y => by
        simp only [Matrix.add_mulVec, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [Matrix.smul_mulVec, map_smul, LinearMap.smul_apply, Finset.smul_sum,
          RingHom.id_apply] }
    (LinearMap.ext fun X => by
      ext i j
      simp [Matrix.vecMulVec_apply, Matrix.sum_apply, Pi.single_apply])
    (Tensor.ext (LinearMap.ext fun w => LinearMap.ext fun v => by
      have h : ∀ j : ι, tmul (column k ι) (row k ι) (vecMulVec w v *ᵥ Pi.single j 1)
          (Pi.single j 1) = tmul (column k ι) (row k ι) w (Pi.single j (v j)) := fun j => by
        have h₁ := tmul_rsmul (s := column k ι) (t := row k ι) (v j) w (Pi.single j 1)
        simp only [column_rsmul_apply, unop_op, row_lsmul_apply] at h₁
        rw [Matrix.vecMulVec_mulVec, dotProduct_single_one, op_smul_eq_smul, h₁,
          ← Pi.single_smul, smul_eq_mul, mul_one]
      simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, Tensor.lift_tmul,
        vecMulVecBilin_apply_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, h]
      rw [← map_sum, Finset.univ_sum_single]))

@[simp]
theorem columnRowEquiv_tmul (w v : ι → k) :
    columnRowEquiv k ι (tmul (column k ι) (row k ι) w v) = vecMulVec w v :=
  rfl

theorem columnRowEquiv_symm_apply (X : Matrix ι ι k) :
    (columnRowEquiv k ι).symm X =
      ∑ j, tmul (column k ι) (row k ι) (X *ᵥ Pi.single j 1) (Pi.single j 1) :=
  rfl

variable [Inhabited ι]

/-- The product `row · column`, as a `k`-linear equivalence between `row ⊗ column` over the
matrix algebra and `k`. The inverse sends `1` to `e ⊗ e` for the basis vector `e` of the chosen
element of `ι`. -/
def rowColumnEquiv : Tensor (row k ι) (column k ι) ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (Tensor.lift (dotProductBilin k k) fun X v w => by
      simp only [dotProductBilin_apply_apply, row_rsmul_apply, column_lsmul_apply, unop_op,
        Matrix.dotProduct_mulVec])
    (LinearMap.toSpanSingleton k _
      (tmul (row k ι) (column k ι) (Pi.single default 1) (Pi.single default 1)))
    (LinearMap.ext_ring (by simp))
    (Tensor.ext (LinearMap.ext fun v => LinearMap.ext fun w => by
      have h := tmul_rsmul (s := row k ι) (t := column k ι)
        (vecMulVec (Pi.single default 1) v) (Pi.single default 1) w
      simp only [row_rsmul_apply, unop_op, column_lsmul_apply, Matrix.vecMul_vecMulVec,
        Matrix.vecMulVec_mulVec, dotProduct_single_one, Pi.single_eq_same, one_smul,
        op_smul_eq_smul] at h
      simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, Tensor.lift_tmul,
        dotProductBilin_apply_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
      rw [h, map_smul]))

@[simp]
theorem rowColumnEquiv_tmul (v w : ι → k) :
    rowColumnEquiv k ι (tmul (row k ι) (column k ι) v w) = v ⬝ᵥ w :=
  rfl

/-- The bimodule of row vectors, as a 1-cell of the Morita bicategory from `k` to `M_ι(k)`. -/
abbrev rowCell : Alg2.of k k ⟶ Alg2.of k (Matrix ι ι k) :=
  BimoduleCat.of (row k ι)

/-- The bimodule of column vectors, as a 1-cell of the Morita bicategory from `M_ι(k)` to
`k`. -/
abbrev columnCell : Alg2.of k (Matrix ι ι k) ⟶ Alg2.of k k :=
  BimoduleCat.of (column k ι)

/-- The isomorphism `row ⊗ column ≅ k` of bimodules, `v ⊗ w ↦ v ⬝ᵥ w`. -/
def matrixCounit : rowCell k ι ≫ columnCell k ι ≅ 𝟙 (Alg2.of k k) :=
  BimoduleCat.isoMk (rowColumnEquiv k ι)
    ⟨fun c z => by
      induction z using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul v w => exact smul_dotProduct c v w
      | add z z' hz hz' => simp only [map_add, hz, hz'],
    fun c z => by
      induction z using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul v w => exact (dotProduct_smul c.unop v w).trans (mul_comm _ _)
      | add z z' hz hz' => simp only [map_add, hz, hz']⟩

omit [Inhabited ι] in
/-- The isomorphism `column ⊗ row ≅ M_ι(k)` of bimodules, `w ⊗ v ↦ vecMulVec w v`. -/
def matrixUnitInv : columnCell k ι ≫ rowCell k ι ≅ 𝟙 (Alg2.of k (Matrix ι ι k)) :=
  BimoduleCat.isoMk (columnRowEquiv k ι)
    ⟨fun X z => by
      induction z using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul w v => exact (Matrix.mul_vecMulVec X w v).symm
      | add z z' hz hz' => simp only [map_add, hz, hz'],
    fun X z => by
      induction z using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul w v => exact (Matrix.vecMulVec_mul w v X.unop).symm
      | add z z' hz hz' => simp only [map_add, hz, hz']⟩

/-- The Morita context between `k` and the matrix algebra `M_ι(k)`: `M` is the bimodule of
column vectors, `N` the bimodule of row vectors, `ε (v ⊗ w) = v ⬝ᵥ w` and
`η⁻¹ (w ⊗ v) = vecMulVec w v`, the matrix with entries `w i * v j`. -/
def matrix : Context (Alg2.of k k) (Alg2.of k (Matrix ι ι k)) where
  M := columnCell k ι
  N := rowCell k ι
  counit := matrixCounit k ι
  unit := (matrixUnitInv k ι).symm
  left_triangle := by
    refine Alg2.hom₂_ext₂ fun (X : Matrix ι ι k) (w : ι → k) => ?_
    have key : ∀ z : Tensor (column k ι) (row k ι),
        (ρ_ (columnCell k ι)).hom ((columnCell k ι ◁ (matrixCounit k ι).hom)
          ((α_ (columnCell k ι) (rowCell k ι) (columnCell k ι)).hom
            (tmul ((column k ι).tensor (row k ι)) (column k ι) z w))) =
          columnRowEquiv k ι z *ᵥ w := fun z => by
      induction z using Tensor.induction_on with
      | zero =>
        simp only [map_zero, LinearMap.zero_apply, Matrix.zero_mulVec]
        exact (BimoduleCat.Hom.toLinearMap (ρ_ (columnCell k ι)).hom).map_zero
      | tmul w' v =>
        exact ((Matrix.vecMulVec_mulVec w' v w).trans (op_smul_eq_smul _ _)).symm
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, Matrix.add_mulVec, hz, hz']
    exact (key ((columnRowEquiv k ι).symm X)).trans
      (congrArg (· *ᵥ w) ((columnRowEquiv k ι).apply_symm_apply X))
  right_triangle := by
    refine Alg2.hom₂_ext₂ fun (v : ι → k) (X : Matrix ι ι k) => ?_
    have key : ∀ z : Tensor (column k ι) (row k ι),
        (λ_ (rowCell k ι)).hom (((matrixCounit k ι).hom ▷ rowCell k ι)
          ((α_ (rowCell k ι) (columnCell k ι) (rowCell k ι)).inv
            (tmul (row k ι) ((column k ι).tensor (row k ι)) v z))) =
          v ᵥ* columnRowEquiv k ι z := fun z => by
      induction z using Tensor.induction_on with
      | zero =>
        simp only [map_zero, Matrix.vecMul_zero]
        exact (BimoduleCat.Hom.toLinearMap (λ_ (rowCell k ι)).hom).map_zero
      | tmul w v' =>
        exact (Matrix.vecMul_vecMulVec v w v').symm
      | add z z' hz hz' => simp only [map_add, Matrix.vecMul_add, hz, hz']
    exact (key ((columnRowEquiv k ι).symm X)).trans
      (congrArg (v ᵥ* ·) ((columnRowEquiv k ι).apply_symm_apply X))

variable {k ι}

@[simp]
theorem matrix_pairA (v w : ι → k) : (matrix k ι).pairA v w = v ⬝ᵥ w :=
  rfl

@[simp]
theorem matrix_pairB (w v : ι → k) : (matrix k ι).pairB w v = vecMulVec w v :=
  rfl

/-- In the Morita context between `k` and `M_ι(k)`, `ε⁻¹ (1) = e ⊗ e` for the basis vector `e`
of the chosen element of `ι`. -/
theorem matrix_counit_inv_one :
    (matrix k ι).counit.inv (1 : k) =
      tmul (row k ι) (column k ι) (Pi.single default 1) (Pi.single default 1) :=
  one_smul k (tmul (row k ι) (column k ι) (Pi.single default 1) (Pi.single default 1))

omit [Inhabited ι] in
/-- Every matrix is the sum of the products `X e_j · e_j` of a column and a row. -/
theorem sum_vecMulVec_mulVec_single (X : Matrix ι ι k) :
    ∑ j, vecMulVec (X *ᵥ Pi.single j 1) (Pi.single j (1 : k)) = X := by
  have h := (columnRowEquiv k ι).apply_symm_apply X
  rwa [columnRowEquiv_symm_apply, map_sum] at h

end Context

end Morita
