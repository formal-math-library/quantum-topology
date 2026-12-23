import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Canon.Other.Proofs.Lemmas.StateSum.Resolution
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gauss sums and the relations of the modular group

When the S-matrix is invertible, the product of the two Gauss sums is the non-zero
dimension; this needs only that simple objects have scalar endomorphisms. Over an algebraically
closed field the S-matrix turns inversely twisted dimensions into twisted ones, and the relations
`(S T)³ = τ⁻ S²`, `S⁴ = dim² • 1` hold for the inverse twist matrix `T`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

section ScalarEnd

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

/-- Each class occurs in the products with a fixed object as often as its product of dimensions
says, the products being weighted by dimensions. -/
theorem sum_qdim_mul_finrank (i : SimpleClass C) (Y : C) :
    ∑ X : SimpleClass C, qdim k X.rep * (Module.finrank k (i.rep ⟶ X.rep ⊗ Y) : k) =
      qdim k i.rep * qdim k Y := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  rw [← qdim_rightDual (k := k) Y, ← qdim_tensor,
    (isCompleteSimpleFamily_rep k).qdim_eq_sum_finrank (i.rep ⊗ (Yᘁ : C))]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [StateSum.finrank_hom_comm,
    (HomFinrank.tensorRightLinearEquiv k X.rep Y Yᘁ i.rep).finrank_eq]

/-- The twisted dimensions against a column of the S-matrix, times the twist of that column, give
the dimension of the column times the Gauss sum. -/
theorem sum_twist_mul_qdim_mul_sMatrix (Y : SimpleClass C) :
    (∑ X : SimpleClass C, twistScalar k X.rep * qdim k X.rep * sMatrix k C X Y) *
      twistScalar k Y.rep = qdim k Y.rep * gaussSum k C := by
  classical
  have htr : ∀ X : SimpleClass C,
      twistScalar k X.rep * twistScalar k Y.rep * sMatrix k C X Y =
        ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X.rep ⊗ Y.rep) : k) *
          (twistScalar k i.rep * qdim k i.rep) := fun X => by
    obtain ⟨π, q, htot, hdual⟩ := (isSplittingFamily_simpleRep k).exists_total
      (X.rep ⊗ Y.rep)
      Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
    rw [sMatrix, Matrix.of_apply, ← endScalar_catTrace_twist_tensor,
      endScalar_catTrace_twist_eq_sum (fun p : Σ i : (Finset.univ : Finset (SimpleClass C)),
        Fin (Module.finrank k (i.1.rep ⟶ X.rep ⊗ Y.rep)) => p.1.1.rep) π q
        (fun ⟨i, b⟩ => by simpa using hdual i b b) htot, Fintype.sum_sigma]
    simp only [endScalar_catTrace_twist, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact Finset.sum_coe_sort Finset.univ fun i : SimpleClass C =>
      (Module.finrank k (i.rep ⟶ X.rep ⊗ Y.rep) : k) *
      (twistScalar k i.rep * qdim k i.rep)
  calc _ = ∑ X : SimpleClass C, qdim k X.rep *
        (twistScalar k X.rep * twistScalar k Y.rep * sMatrix k C X Y) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun X _ => by ring
    _ = ∑ i : SimpleClass C, twistScalar k i.rep * qdim k i.rep *
          ∑ X : SimpleClass C, qdim k X.rep *
            (Module.finrank k (i.rep ⟶ X.rep ⊗ Y.rep) : k) := by
        simp only [htr, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => by ring
    _ = _ := by
        simp only [sum_qdim_mul_finrank]
        rw [gaussSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

variable (hS : IsUnit (sMatrix k C))

include hS

/-- The product of the two Gauss sums is the dimension. -/
theorem gaussSum_mul_gaussSumInv : gaussSum k C * gaussSumInv k C = sphericalDim k C := by
  classical
  have := simple_unit k (C := C)
  obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ C)
  have hcol : ∀ X : SimpleClass C, X ≠ SimpleClass.mk (𝟙_ C) →
      ∑ Y : SimpleClass C, sMatrix k C X Y * qdim k Y.rep = 0 := fun X hX => by
    by_contra h
    obtain ⟨e'⟩ := hasTrivialMuegerCentre_iff_simple.1
      (hasTrivialMuegerCentre_of_isUnit_sMatrix k hS) X.rep inferInstance
      (muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero k X
        (by rwa [Finset.sum_congr rfl fun Y _ => by rw [sMatrix_comm X Y, mul_comm]] at h))
    exact hX (SimpleClass.eq_of_iso (e' ≪≫ e.symm))
  calc gaussSum k C * gaussSumInv k C
      = ∑ Y : SimpleClass C, (twistScalar k Y.rep)⁻¹ * qdim k Y.rep *
          (qdim k Y.rep * gaussSum k C) := by
        rw [gaussSumInv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ => by ring
    _ = ∑ X : SimpleClass C, twistScalar k X.rep * qdim k X.rep *
          ∑ Y, sMatrix k C X Y * qdim k Y.rep := by
        simp only [← sum_twist_mul_qdim_mul_sMatrix, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
        have := twistScalar_ne_zero (k := k) Y.rep
        field_simp
    _ = _ := by
        rw [Finset.sum_eq_single (SimpleClass.mk (𝟙_ C))
          (fun X _ hX => by rw [hcol X hX, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), qdim_congr (k := k) e, qdim_tensorUnit,
          twistScalar_congr e, twistScalar_tensorUnit, one_mul, one_mul, sphericalDim]
        refine Finset.sum_congr (by ext; simp) fun Y _ => ?_
        rw [sMatrix, Matrix.of_apply, hopfLinkScalar_congr e (Iso.refl _),
          hopfLinkScalar_unit_left, sq]

theorem gaussSum_ne_zero : gaussSum k C ≠ 0 := fun h =>
  ((isUnit_sMatrix_iff k).1 hS).1 <| by
    have := gaussSum_mul_gaussSumInv hS
    rw [h, zero_mul, sphericalDim] at this
    convert this.symm using 2

theorem gaussSumInv_ne_zero : gaussSumInv k C ≠ 0 := fun h =>
  ((isUnit_sMatrix_iff k).1 hS).1 <| by
    have := gaussSum_mul_gaussSumInv hS
    rw [h, mul_zero, sphericalDim] at this
    convert this.symm using 2

end ScalarEnd

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

open GrothendieckRing

omit [Finite (SimpleClass C)] in
lemma twistScalar_dualClass (s : SimpleClass C) :
    twistScalar k (dualClass k s).rep = twistScalar k s.rep := by
  have := simple_rightDual k s.rep
  obtain ⟨e⟩ := (dualClass_eq_iff k s (dualClass k s)).1 rfl
  rw [← twistScalar_congr e, twistScalar_rightDual]

omit [IsAlgClosed k] [Finite (SimpleClass C)] in
lemma twistScalar_unitClass [HasScalarEnd_o k (unitClass k C).rep] :
    twistScalar k (unitClass k C).rep = 1 := by
  rw [twistScalar_congr (nonempty_unitClass_iso (k := k)).some, twistScalar_tensorUnit]

lemma tMatrix_inv : (tMatrix k C)⁻¹ = Matrix.diagonal fun s => (twistScalar k s.rep)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [tMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun s => mul_inv_cancel₀ (twistScalar_ne_zero _))

section Modular

variable (hS : IsUnit (sMatrix k C))

include hS

/-- The S-matrix applied to the inversely twisted dimensions. -/
theorem sum_sMatrix_mul_inv_twist_qdim (Y : SimpleClass C) :
    ∑ V, sMatrix k C Y V * ((twistScalar k V.rep)⁻¹ * qdim k V.rep) =
      gaussSumInv k C * (twistScalar k Y.rep * qdim k Y.rep) := by
  classical
  refine mul_left_cancel₀ (gaussSum_ne_zero hS) ?_
  rw [← mul_assoc, gaussSum_mul_gaussSumInv hS, Finset.mul_sum]
  calc ∑ V, gaussSum k C * (sMatrix k C Y V * ((twistScalar k V.rep)⁻¹ * qdim k V.rep))
      = ∑ V, sMatrix k C Y V *
          ∑ X, sMatrix k C V X * (twistScalar k X.rep * qdim k X.rep) := by
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [show ∑ X, sMatrix k C V X * (twistScalar k X.rep * qdim k X.rep) =
            (twistScalar k V.rep)⁻¹ * qdim k V.rep * gaussSum k C from ?_]
        · ring
        rw [← sum_twist_qdim_mul_hopfLinkScalar]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [sMatrix, Matrix.of_apply, hopfLinkScalar_comm]
        ring
    _ = ∑ X, (∑ V, sMatrix k C Y V * sMatrix k C V X) *
          (twistScalar k X.rep * qdim k X.rep) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun V _ => by ring
    _ = _ := by
        simp only [sum_sMatrix_mul_sMatrix hS, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ,
          if_true]
        rw [qdim_dualClass, twistScalar_dualClass]

/-- The relation behind `(S T)³ = τ⁻ S²`. -/
theorem sMatrix_mul_inv_tMatrix_mul_sMatrix :
    sMatrix k C * (tMatrix k C)⁻¹ * sMatrix k C =
      gaussSumInv k C • (tMatrix k C * sMatrix k C * tMatrix k C) := by
  ext X Y
  rw [Matrix.mul_apply, tMatrix_inv, tMatrix, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  calc ∑ V,
        (sMatrix k C * Matrix.diagonal fun s : SimpleClass C => (twistScalar k s.rep)⁻¹) X V *
          sMatrix k C V Y
      = ∑ V : SimpleClass C, (twistScalar k V.rep)⁻¹ * (qdim k V.rep *
          ∑ W : SimpleClass C, (multiplicity k (X.rep ⊗ Y.rep) W : k) * sMatrix k C V W) := by
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [Matrix.mul_diagonal]
        simp only [sMatrix, Matrix.of_apply]
        rw [← hopfLinkScalar_mul_eq_sum, hopfLinkScalar_comm X.rep V.rep]
        ring
    _ = ∑ W : SimpleClass C, (multiplicity k (X.rep ⊗ Y.rep) W : k) *
          ∑ V, sMatrix k C W V * ((twistScalar k V.rep)⁻¹ * qdim k V.rep) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun V _ => ?_
        simp only [sMatrix, Matrix.of_apply, hopfLinkScalar_comm W.rep V.rep]
        ring
    _ = gaussSumInv k C * ∑ W : SimpleClass C,
          (multiplicity k (X.rep ⊗ Y.rep) W : k) * (twistScalar k W.rep * qdim k W.rep) := by
        simp only [sum_sMatrix_mul_inv_twist_qdim hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun W _ => by ring
    _ = _ := by
        rw [← twist_mul_twist_mul_hopfLinkScalar]
        simp only [sMatrix, Matrix.of_apply]
        ring

theorem tMatrix_comm_sMatrix_sq :
    tMatrix k C * sMatrix k C ^ 2 = sMatrix k C ^ 2 * tMatrix k C := by
  classical
  ext X Y
  rw [tMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, sq, Matrix.mul_apply,
    sum_sMatrix_mul_sMatrix hS]
  split_ifs with h
  · subst h
    rw [twistScalar_dualClass]
    ring
  · simp

/-- `(S T)³ = τ⁻ S²` for the matrix `T` of inverse twists. -/
theorem sMatrix_mul_inv_tMatrix_pow_three :
    (sMatrix k C * (tMatrix k C)⁻¹) ^ 3 = gaussSumInv k C • sMatrix k C ^ 2 := by
  set S := sMatrix k C
  set U := (tMatrix k C)⁻¹ with hU
  set T := tMatrix k C
  have hdet : IsUnit T.det := by
    rw [isUnit_iff_ne_zero]
    change (tMatrix k C).det ≠ 0
    rw [tMatrix, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun s _ => twistScalar_ne_zero _
  have hTU : T * U = 1 := Matrix.mul_nonsing_inv T hdet
  calc (S * U) ^ 3 = (S * U * S) * (U * S * U) := by simp only [pow_succ, pow_zero, one_mul,
        mul_assoc]
    _ = gaussSumInv k C • (T * S * T * (U * S * U)) := by
        rw [sMatrix_mul_inv_tMatrix_mul_sMatrix hS, smul_mul_assoc]
    _ = gaussSumInv k C • (T * S * (T * U) * S * U) := by simp only [mul_assoc]
    _ = gaussSumInv k C • ((T * S ^ 2) * U) := by rw [hTU, mul_one]; simp only [sq, mul_assoc]
    _ = _ := by rw [tMatrix_comm_sMatrix_sq hS, mul_assoc, hTU, mul_one]

/-- `S⁴ = dim² • 1`. -/
theorem sMatrix_pow_four : sMatrix k C ^ 4 = sphericalDim k C ^ 2 • 1 := by
  classical
  ext X Y
  rw [show 4 = 2 + 2 from rfl, pow_add, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [sq (sMatrix k C), Matrix.mul_apply, sum_sMatrix_mul_sMatrix hS, ite_mul, zero_mul,
    Finset.sum_ite_eq,
    Finset.mem_univ, if_true, dualClass_dualClass, Matrix.one_apply]
  split_ifs <;> ring

end Modular

end Canon
