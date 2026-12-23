/-
The S-matrices of a braided fusion category with a ribbon structure determine each other.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.TopologicalSMatrix
import Canon.TensorCat.PivotalSMatrix
import Canon.TensorCat.TwistPivotal

/-!
# The S-matrices of a ribbon structure

A braided fusion category with a ribbon structure has several S-matrices.  The matrix of the
pivotal structure of the twist has the numbers `TensorCat.sPairing` as entries.  The topological
S-matrix, which is divided by the total quantum dimension, and the matrix `S̃`, which needs no
ribbon structure, differ by the dimensions of the simple objects.

## Main results

* `SharedLemmasB.SMatrices.pivotalSMatrix_apply`: the entries are the values of
  `TensorCat.sPairing`.
* `SharedLemmasB.SMatrices.topologicalSMatrix_eq`: `s_{a b} = D⁻¹ d_a d_b s̃_{a, b^*}`.
-/

namespace SharedLemmasB.SMatrices

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- The entries of the S-matrix of the pivotal structure of a twist `θ` are the numbers
`TensorCat.sPairing θ`, read as elements of the field. -/
theorem pivotalSMatrix_apply (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) (a b : SimpleClass C) :
    pivotalSMatrix k (twistPivotal θ h) a b = endScalar k (sPairing θ a.out b.out) :=
  rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [Fintype (SimpleClass C)]

/-- In a braided fusion category with a ribbon structure the entry of the topological S-matrix at
`a` and `b` is `D⁻¹ d_a d_b` times the entry of `S̃` at `a` and the dual of `b`, where `d` are the
dimensions and `D ≥ 0` is the real number with `D ^ 2 = ∑ d_c ^ 2`. -/
theorem topologicalSMatrix_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : (D : ℂ) ^ 2 = ∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2)
    (a b : SimpleClass C) :
    topologicalSMatrix θ a b =
      (D : ℂ)⁻¹ * (ribbonScalarDim ℂ θ a.out * ribbonScalarDim ℂ θ b.out *
        sTildeMatrix ℂ C a (SimpleClass.dual ℂ b)) := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  let _ : ∀ X : C, ExactPairing (Xᘁ : C) X := fun X => twistedPairing θ X
  have hdim : ∀ X : C, Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) =
      ribbonScalarDim ℂ θ X • 𝟙 (𝟙_ C) := fun X =>
    (ribbonTrace_eq_rightTrace θ (𝟙 X)).symm.trans (endScalar_smul_id_eq hunit _).symm
  rw [topologicalSMatrix_eq_inv_mul_sMatrix θ hD₀ hD, ← hθ.ribbonScalarDim_dual_out ℂ b]
  generalize SimpleClass.dual ℂ b = c
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance (Pivotal.encircle c.out (c.outᘁ : C) a.out)
  have hs : sMatrix ℂ θ a c = m * ribbonScalarDim ℂ θ a.out := by
    change endScalar ℂ (ribbonTrace θ ((β_ a.out c.out).hom ≫ (β_ c.out a.out).hom)) = _
    rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1]
    change endScalar ℂ (ribbonTrace θ (Pivotal.encircle c.out (c.outᘁ : C) a.out)) = _
    rw [hm, ribbonTrace_smul, endScalar_smul hunit]
    rfl
  have hc : ribbonScalarDim ℂ θ c.out ≠ 0 := ribbonScalarDim_ne_zero ℂ θ c.out
  rw [hs, sTildeMatrix_eq_div ℂ a c (Iso.refl _) hm (hdim c.out)]
  field_simp

end SharedLemmasB.SMatrices
