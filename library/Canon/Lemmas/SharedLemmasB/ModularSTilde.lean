/-
A braided fusion category with a ribbon structure is modular when it is non-degenerate.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.STilde
import Canon.TensorCat.BraidedFusionNondegenerate
import Canon.TensorCat.ModularTensorCategory
import Mathlib.Algebra.Group.Pi.Units

/-!
# Modular tensor categories and non-degenerate braided fusion categories

The S-matrix of a ribbon structure and the matrix `S̃`, which needs none, differ by the invertible
diagonal matrix of the dimensions of the simple objects.  So one is invertible when the other is.

## Main results

* `SharedLemmasB.ModularSTilde.sMatrix_eq`: `S = d S̃ d` for the diagonal matrix `d` of dimensions.
* `SharedLemmasB.ModularSTilde.isModularTensorCategory_iff_isNondegenerate`: the two notions agree.
-/

namespace SharedLemmasB.ModularSTilde

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The S-matrix of a ribbon structure is `S̃`, with the rows and the columns multiplied by the
dimensions of the simple objects. -/
theorem sMatrix_eq [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) :
    sMatrix k θ = Matrix.diagonal (fun a : SimpleClass C => ribbonScalarDim k θ a.out) *
      sTildeMatrix k C * Matrix.diagonal fun a : SimpleClass C => ribbonScalarDim k θ a.out := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  let _ : ∀ X : C, ExactPairing (Xᘁ : C) X := fun X => twistedPairing θ X
  ext a b
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance (Pivotal.encircle b.out (b.outᘁ : C) a.out)
  have hs : sMatrix k θ a b = m * ribbonScalarDim k θ a.out := by
    change endScalar k (ribbonTrace θ ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom)) = _
    rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1]
    change endScalar k (ribbonTrace θ (Pivotal.encircle b.out (b.outᘁ : C) a.out)) = _
    rw [hm, ribbonTrace_smul, endScalar_smul hunit]
    rfl
  have hb : ribbonScalarDim k θ b.out ≠ 0 := ribbonScalarDim_ne_zero k θ b.out
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hs, sTildeMatrix_eq_div k a b (Iso.refl _) hm
    ((ribbonTrace_eq_rightTrace θ (𝟙 b.out)).symm.trans (endScalar_smul_id_eq hunit _).symm)]
  change _ = _ * (m / ribbonScalarDim k θ b.out) * _
  field_simp

/-- **A braided fusion category with a ribbon structure is a modular tensor category exactly when
it is non-degenerate.** -/
theorem isModularTensorCategory_iff_isNondegenerate {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) :
    IsModularTensorCategory k θ ↔ BraidedFusion.IsNondegenerate k C := by
  classical
  refine (and_iff_right (⟨inferInstance, hθ⟩ : IsPremodular k θ)).trans
    (exists_congr fun _ => ?_)
  have hd : IsUnit (Matrix.diagonal fun a : SimpleClass C => ribbonScalarDim k θ a.out) :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a =>
      isUnit_iff_ne_zero.2 (ribbonScalarDim_ne_zero k θ a.out))
  rw [sMatrix_eq k hθ, hd.mul_right_iff, hd.mul_left_iff]

end SharedLemmasB.ModularSTilde
