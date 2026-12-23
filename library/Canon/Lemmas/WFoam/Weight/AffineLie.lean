import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# The affine Lie algebra of a representation by matrices

For a representation `σ` of the Lie algebra of matrices `L` by matrices, the pairs of an element
`X` and a block matrix with blocks `σ X`, `v`, `0`, `0` form the semidirect product of `L` and
the column vectors. It is realised as a Lie subalgebra of the product of two matrix algebras, and
the traces of products of adjoint operators of elements of `L` in it are those in `L` plus those
of the products of the `σ X`.

## Main definitions

* `WFoamB.affineLie σ hσ`: the semidirect product.

## Main results

* `WFoamB.trace_ad_affineLie`: it is unimodular when `σ` has trace zero.
* `WFoamB.trace_prod_ad_affineLie`: traces of products of adjoint operators.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b] (σ : Matrix a a K →ₗ[K] Matrix b b K)

omit [Fintype a] [DecidableEq a] in
theorem stdBasis_repr_eq_apply {c d : Type*} [Fintype c] [Fintype d] [DecidableEq c]
    [DecidableEq d] (M : Matrix c d K) (x : c × d) :
    (Matrix.stdBasis K c d).repr M x = M x.1 x.2 := by
  conv_rhs => rw [← (Matrix.stdBasis K c d).sum_repr M]
  simp [Matrix.stdBasis_eq_single, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.single_apply,
    ite_and]

omit [Fintype b] [DecidableEq b] in
/-- The adjoint operators of matrices have trace zero. -/
theorem trace_ad_matrix (x : Matrix a a K) :
    LinearMap.trace K _ (LieAlgebra.ad K (Matrix a a K) x) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K a a), Matrix.trace]
  simp [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, Matrix.mul_apply,
    Matrix.single_apply, LieRing.of_associative_ring_bracket, Fintype.sum_prod_type,
    stdBasis_repr_eq_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The linear map `(X, v) ↦ (X, (σ X, v; 0, 0))`. -/
def affineMap :
    (Matrix a a K × Matrix b Unit K) →ₗ[K] Matrix a a K × Matrix (b ⊕ Unit) (b ⊕ Unit) K where
  toFun p := (p.1, Matrix.fromBlocks (σ p.1) p.2 0 0)
  map_add' p q := by simp [Matrix.fromBlocks_add]
  map_smul' c p := by simp [Matrix.fromBlocks_smul]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem affineMap_injective : Function.Injective (affineMap σ) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ h
  exact Prod.ext h₁ (Matrix.fromBlocks_inj.1 h₂).2.1

variable (hσ : ∀ X Y, σ (X * Y - Y * X) = σ X * σ Y - σ Y * σ X)
include hσ

/-- The bracket of two elements. -/
theorem affineMap_lie (p q : Matrix a a K × Matrix b Unit K) :
    ⁅affineMap σ p, affineMap σ q⁆ =
      affineMap σ (p.1 * q.1 - q.1 * p.1, σ p.1 * q.2 - σ q.1 * p.2) := by
  simp only [affineMap, LinearMap.coe_mk, AddHom.coe_mk, LieRing.of_associative_ring_bracket]
  refine Prod.ext rfl ?_
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, sub_eq_add_neg]
  simpa [sub_eq_add_neg] using (hσ p.1 q.1).symm

/-- The semidirect product of the Lie algebra of matrices and the column vectors along a
representation. -/
def affineLie : LieSubalgebra K (Matrix a a K × Matrix (b ⊕ Unit) (b ⊕ Unit) K) where
  toSubmodule := LinearMap.range (affineMap σ)
  lie_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨_, (affineMap_lie σ hσ p q).symm⟩

/-- The coordinates on the semidirect product. -/
noncomputable def affineEquiv : (Matrix a a K × Matrix b Unit K) ≃ₗ[K] affineLie σ hσ :=
  LinearEquiv.ofInjective (affineMap σ) (affineMap_injective σ)

/-- The left multiplication of column vectors by a matrix. -/
noncomputable def mulColumn : Matrix b b K →ₗ[K] Module.End K (Matrix b Unit K) where
  toFun A :=
    { toFun := fun v => A * v
      map_add' := fun v w => Matrix.mul_add A v w
      map_smul' := fun c v => Matrix.mul_smul A c v }
  map_add' A B := by ext v : 1; exact Matrix.add_mul A B v
  map_smul' c A := by ext v : 1; exact Matrix.smul_mul c A v

omit [Fintype a] [DecidableEq a] hσ in
theorem trace_mulColumn (A : Matrix b b K) : LinearMap.trace K _ (mulColumn A) = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K b Unit), Matrix.trace, Matrix.trace]
  simp [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, mulColumn, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.single_apply, stdBasis_repr_eq_apply]

/-- The adjoint operator in coordinates. -/
theorem conj_ad_affineEquiv (p : Matrix a a K × Matrix b Unit K) :
    (affineEquiv σ hσ).symm.conj (LieAlgebra.ad K _ (affineEquiv σ hσ p)) =
      LinearMap.prodMap (LieAlgebra.ad K _ p.1) (mulColumn (σ p.1)) -
        LinearMap.inr K _ _ ∘ₗ (LinearMap.applyₗ p.2 ∘ₗ mulColumn ∘ₗ σ) ∘ₗ
          LinearMap.fst K _ _ := by
  refine LinearMap.ext fun q => (affineEquiv σ hσ).injective (Subtype.ext ?_)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  change ⁅affineMap σ p, affineMap σ q⁆ = affineMap σ _
  rw [affineMap_lie σ hσ]
  simp [mulColumn, LieRing.of_associative_ring_bracket, sub_eq_add_neg]

/-- The semidirect product is unimodular when the traces of `σ` vanish. -/
theorem trace_ad_affineLie (hz : ∀ X, (σ X).trace = 0) (x : affineLie σ hσ) :
    LinearMap.trace K _ (LieAlgebra.ad K (affineLie σ hσ) x) = 0 := by
  obtain ⟨p, rfl⟩ := (affineEquiv σ hσ).surjective x
  rw [← LinearMap.trace_conj' _ (affineEquiv σ hσ).symm, conj_ad_affineEquiv, map_sub,
    LinearMap.trace_prodMap', trace_mulColumn, hz, add_zero, LinearMap.trace_comp_comm']
  rw [trace_ad_matrix, LinearMap.comp_assoc, LinearMap.fst_comp_inr, LinearMap.comp_zero, map_zero, sub_zero]

/-- A product of adjoint operators of matrices: the traces on the two factors. -/
theorem trace_prod_ad_affineLie (l : List (Matrix a a K)) :
    LinearMap.trace K _
        ((l.map fun X => LieAlgebra.ad K (affineLie σ hσ) (affineEquiv σ hσ (X, 0))).prod) =
      LinearMap.trace K _ ((l.map (LieAlgebra.ad K (Matrix a a K))).prod) +
        ((l.map σ).prod).trace := by
  have h : (affineEquiv σ hσ).symm.conj
      ((l.map fun X => LieAlgebra.ad K (affineLie σ hσ) (affineEquiv σ hσ (X, 0))).prod) =
      LinearMap.prodMap ((l.map (LieAlgebra.ad K (Matrix a a K))).prod)
        (mulColumn (l.map σ).prod) := by
    induction l with
    | nil =>
      rw [List.map_nil, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, List.prod_nil,
        Module.End.one_eq_id, LinearEquiv.conj_id, Module.End.one_eq_id]
      exact LinearMap.ext fun q => Prod.ext rfl (Matrix.one_mul q.2).symm
    | cons X l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, LinearEquiv.conj_comp, ih,
        conj_ad_affineEquiv, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      refine LinearMap.ext fun q => ?_
      simp [mulColumn, Matrix.mul_assoc]
  rw [← LinearMap.trace_conj' _ (affineEquiv σ hσ).symm, h, LinearMap.trace_prodMap',
    trace_mulColumn]

end WFoamB
