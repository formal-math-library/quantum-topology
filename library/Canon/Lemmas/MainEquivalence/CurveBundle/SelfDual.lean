/-
The Euler characteristic of a self-dual vector bundle on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Self-dual bundles

A vector bundle on a curve that is its own dual for a bilinear form has degree zero, so its Euler
characteristic is that of a trivial bundle. Conversely, a bundle of degree zero is its own dual for
every regular form that is generically nondegenerate.

## Main definitions

* `CurveField.IsSelfDual`

## Main results

* `CurveField.IsSelfDual.chi_eq`
* `CurveField.isSelfDual_of_chi_eq`
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {B : LinearMap.BilinForm K V}

/-- A lattice family is its own dual under a bilinear form. -/
def IsSelfDual (L : Place k K → Submodule k V) (B : LinearMap.BilinForm K V) : Prop :=
  ∀ x v, v ∈ L x ↔ ∀ u ∈ L x, B v u ∈ x.ring

/-- A matrix of regular elements has a regular determinant. -/
theorem det_mem_ring {ι : Type*} [Fintype ι] [DecidableEq ι] {x : Place k K} {M : Matrix ι ι K}
    (hM : ∀ i j, M i j ∈ x.ring) : M.det ∈ x.ring := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => hM _ _) _

/-- The determinant of the form in a basis of the lattice at a place is a unit there. -/
theorem IsSelfDual.ord_det_toMatrix (h : IsSelfDual L B) (hB : B.Nondegenerate) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι K V) {x : Place k K} (hb : L x = basisLattice b x) :
    ord x (LinearMap.BilinForm.toMatrix b B).det = 0 := by
  have hmem (i : ι) : b i ∈ L x := hb ▸ self_mem_basisLattice b x i
  let c := B.dualBasis hB b
  have hc (i : ι) : c i ∈ L x := (h x _).2 fun u hu => by
    rw [← b.sum_repr u, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul]
    exact mul_mem (mem_basisLattice.1 (hb ▸ hu) j)
      (by split <;> [exact one_mem _; exact zero_mem _])
  have hmul : (b.toMatrix c).transpose * LinearMap.BilinForm.toMatrix b B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply, Basis.toMatrix_apply]
    have h1 := LinearMap.BilinForm.apply_dualBasis_left hB b i j
    rw [← b.sum_repr (B.dualBasis hB b i), map_sum, LinearMap.sum_apply] at h1
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [h1]
    exact if_congr eq_comm rfl rfl
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at h1
  have h2 : (LinearMap.BilinForm.toMatrix b B).det ∈ x.ring := det_mem_ring fun i j => by
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact (h x _).1 (hmem i) _ (hmem j)
  have h3 : (b.toMatrix c).det ∈ x.ring := det_mem_ring fun i j => by
    rw [Basis.toMatrix_apply]
    exact mem_basisLattice.1 (hb ▸ hc j) i
  have h4 := (mem_ring_iff x (right_ne_zero_of_mul_eq_one h1)).1 h2
  have h5 := (mem_ring_iff x (left_ne_zero_of_mul_eq_one h1)).1 h3
  have h6 := ord_mul x (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1)
  rw [h1, ord_one] at h6
  omega

omit [Module k V] [IsScalarTower k K V] in
/-- The determinant of a bilinear form in two bases. -/
theorem ord_det_toMatrix_eq_add (hB : B.Nondegenerate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι K V) (x : Place k K) :
    ord x (LinearMap.BilinForm.toMatrix c B).det =
      2 * ord x (b.det c) + ord x (LinearMap.BilinForm.toMatrix b B).det := by
  have h4 := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B)
  have h5 : (b.toMatrix c).det ≠ 0 := by
    rw [← b.det_apply]
    exact (b.isUnit_det c).ne_zero
  have h6 : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h4
  rw [← h4, ord_mul x (mul_ne_zero h5 h6) h5, ord_mul x h5 h6, ← b.det_apply]
  omega

variable [IsAlgClosed k] [IsCurveField k K]

/-- **The Euler characteristic of a self-dual bundle.** -/
theorem IsSelfDual.chi_eq (h : IsSelfDual L B) (hL : IsLatticeFamily L) (hB : B.Nondegenerate) :
    chi L = finrank K V * (1 - genus k K : ℤ) := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose c hc using hL.exists_basis
  obtain ⟨-, h1, h2⟩ := CurveField.chi_eq b c hc hb
  have h3 (x) : ord x (LinearMap.BilinForm.toMatrix b B).det = -(2 * ord x (b.det (c x))) := by
    have h4 := ord_det_toMatrix_eq_add hB b (c x) x
    rw [h.ord_det_toMatrix hB (c x) (hc x)] at h4
    omega
  rw [h2, Fintype.card_fin]
  have h5 := finsum_ord_eq_zero k (LinearMap.BilinForm.toMatrix b B).det
  rw [finsum_congr h3, finsum_neg_distrib, ← mul_finsum] at h5
  have h6 : ∑ᶠ x, ord x (b.det (c x)) = 0 := by omega
  rw [h6, sub_zero]

/-- **A bundle of degree zero with an integral nondegenerate form is its own dual.** -/
theorem isSelfDual_of_chi_eq (hL : IsLatticeFamily L) (hB : B.Nondegenerate)
    (hint : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, B u v ∈ x.ring)
    (hchi : chi L = finrank K V * (1 - genus k K : ℤ)) : IsSelfDual L B := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose c hc using hL.exists_basis
  obtain ⟨-, h1, h2⟩ := CurveField.chi_eq b c hc hb
  have hmem (x) (i) : c x i ∈ L x := hc x ▸ self_mem_basisLattice (c x) x i
  have hG (x) : (LinearMap.BilinForm.toMatrix (c x) B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (c x)).1 hB
  -- the determinants of the form are regular and have together no zeros
  have h3 (x) : 0 ≤ ord x (LinearMap.BilinForm.toMatrix (c x) B).det :=
    (mem_ring_iff x (hG x)).1 <| det_mem_ring fun i j => by
      rw [LinearMap.BilinForm.toMatrix_apply]
      exact hint x _ (hmem x i) _ (hmem x j)
  have h4 (x) := ord_det_toMatrix_eq_add hB b (c x) x
  have h5 : (Function.support fun x => ord x (LinearMap.BilinForm.toMatrix (c x) B).det).Finite :=
    (h1.union (finite_setOf_ord_ne_zero (LinearMap.BilinForm.toMatrix b B).det)).subset
      fun x hx => by
        by_contra h
        obtain ⟨h, h'⟩ := not_or.1 h
        exact hx ((h4 x).trans (by rw [Function.notMem_support.1 h, not_not.1 h']; rfl))
  have h6 : ∑ᶠ x, ord x (LinearMap.BilinForm.toMatrix (c x) B).det = 0 := by
    rw [finsum_congr h4, finsum_add_distrib (h1.subset fun x hx h => hx (by simp [h]))
      (finite_setOf_ord_ne_zero _), finsum_ord_eq_zero k, ← mul_finsum]
    rw [h2, Fintype.card_fin] at hchi
    linarith
  have h7 (x) : ord x (LinearMap.BilinForm.toMatrix (c x) B).det = 0 := by
    rw [finsum_eq_sum _ h5, Finset.sum_eq_zero_iff_of_nonneg fun x _ => h3 x] at h6
    by_contra h
    exact h (h6 x (h5.mem_toFinset.2 h))
  refine fun x v => ⟨fun hv u hu => hint x v hv u hu, fun hv => ?_⟩
  have h8 (i j) := LinearMap.BilinForm.toMatrix_apply (c x) B i j
  specialize hG x
  specialize h7 x
  generalize LinearMap.BilinForm.toMatrix (c x) B = G at h8 hG h7
  have h9 : Matrix.vecMul ((c x).repr v) G = fun j => B v (c x j) := funext fun j => by
    conv_rhs => rw [← (c x).sum_repr v, map_sum, LinearMap.sum_apply]
    change ∑ i, (c x).repr v i * G i j = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h8]
  have h10 := congrArg (Matrix.vecMul · G.adjugate) h9
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
    Matrix.vecMul_one] at h10
  rw [hc, mem_basisLattice]
  intro i
  have h11 : (c x).repr v i = G.det⁻¹ * ∑ j, B v (c x j) * G.adjugate j i := by
    rw [eq_inv_mul_iff_mul_eq₀ hG]
    exact congrFun h10 i
  have h12 : G.det⁻¹ ∈ x.ring := by
    rw [mem_ring_iff x (inv_ne_zero hG), ord_inv, h7, neg_zero]
  rw [h11]
  refine mul_mem h12 (sum_mem fun j _ => mul_mem (hv _ (hmem x j)) ?_)
  rw [Matrix.adjugate_apply]
  refine det_mem_ring fun a b => ?_
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split <;> [exact one_mem _; exact zero_mem _]
  · rw [h8]
    exact hint x _ (hmem x a) _ (hmem x b)

end CurveField
