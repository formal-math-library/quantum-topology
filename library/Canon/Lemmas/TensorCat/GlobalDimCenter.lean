/-
The global dimension of the Drinfeld centre of a fusion category is the square of the global
dimension of the category.
-/
import Canon.Lemmas.Center.InductionCount
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.GlobalDimSpherical

/-!
# The global dimension of the Drinfeld centre

* `TensorCat.globalDim_drinfeldCenter_eq_sq`: over an algebraically closed field of
  characteristic zero, the global dimension of the Drinfeld centre of a fusion category, a
  fusion category by `TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`, is the square
  of the global dimension of the category, for any choice of duals of the centre.  No pivotal
  structure is used: the squared norm of a simple object is the product of its left and right
  dimensions for any two-sided dual (`TensorCat.squaredNorm_eq_mul_of_exactPairing`), and the
  sum of these products over the simple objects of the centre is the square of their sum over
  the simple objects of the category
  (`CenterInduction.sum_leftTrace_mul_rightTrace_drinfeldCenter`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **The dimension of the Drinfeld centre.**  Let `C` be a fusion category over an
algebraically closed field of characteristic zero.  The global dimension of the Drinfeld centre
of `C`, computed with any choice of duals of the centre, is the square of the global dimension
of `C`. -/
theorem globalDim_drinfeldCenter_eq_sq (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [IsFusion k C]
    [RightRigidCategory (DrinfeldCenter C)] :
    globalDim k (DrinfeldCenter C) = globalDim k C ^ 2 := by
  classical
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hC : IsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have hunitZ : Function.Bijective (algebraMap k (End (𝟙_ (DrinfeldCenter C)))) := hZ.unit_end
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  -- the simple objects of `C` with their two-sided duals
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.out := fun a => exactPairingCongrRight (ψ a)
  have hL : ∀ a : SimpleClass C, Pivotal.leftTrace a.out (X' a) (𝟙 _) =
      endScalar k (quantumTraceB ((ψ a).invᘁ)) • 𝟙 _ := fun a => by
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hR : ∀ a : SimpleClass C, Pivotal.rightTrace a.out (X' a) (𝟙 _) =
      endScalar k (quantumTraceB (ψ a).hom) • 𝟙 _ := fun a => by
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hdR : ∀ a : SimpleClass C, endScalar k (quantumTraceB (ψ a).hom) ≠ 0 := fun a =>
    left_ne_zero_of_mul (endScalar_quantumTrace_mul_ne_zero k (ψ a))
  -- the simple objects of the centre with their two-sided duals
  let ψZ : ∀ a : SimpleClass (DrinfeldCenter C),
      a.out ≅ ((a.outᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  let Y' : SimpleClass (DrinfeldCenter C) → DrinfeldCenter C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass (DrinfeldCenter C), ExactPairing (Y' a) a.out := fun a =>
    exactPairingCongrRight (ψZ a)
  have hDL : ∀ a : SimpleClass (DrinfeldCenter C), Pivotal.leftTrace a.out (Y' a) (𝟙 _) =
      endScalar k (quantumTraceB ((ψZ a).invᘁ)) • 𝟙 _ := fun a => by
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunitZ _).symm
  have hDR : ∀ a : SimpleClass (DrinfeldCenter C), Pivotal.rightTrace a.out (Y' a) (𝟙 _) =
      endScalar k (quantumTraceB (ψZ a).hom) • 𝟙 _ := fun a => by
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunitZ _).symm
  -- the two global dimensions as sums of products of left and right dimensions
  have e : globalDim k C = ∑ a : SimpleClass C,
      endScalar k (quantumTraceB ((ψ a).invᘁ)) * endScalar k (quantumTraceB (ψ a).hom) := by
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ =>
      squaredNorm_eq_mul_of_exactPairing k a.out (X' a) (hL a) (hR a)
  have eZ : globalDim k (DrinfeldCenter C) = ∑ a : SimpleClass (DrinfeldCenter C),
      endScalar k (quantumTraceB ((ψZ a).invᘁ)) * endScalar k (quantumTraceB (ψZ a).hom) := by
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ =>
      squaredNorm_eq_mul_of_exactPairing k a.out (Y' a) (hDL a) (hDR a)
  rw [e, eZ]
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact CenterInduction.sum_leftTrace_mul_rightTrace_drinfeldCenter X'
    (isSplitSemisimple_out k hC) SimpleClass.id_out_ne_zero (id_nonzero _) _ _ hL hR hdR
    _ Y' (isSplitSemisimple_out k hZ) SimpleClass.id_out_ne_zero _ _ hDL hDR

end TensorCat
