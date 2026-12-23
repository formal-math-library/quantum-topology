/-
Constant coordinate two-forms on the flat four-torus and their Hodge stars.
-/
import Canon.Lemmas.Manifold.CoordinateTwoForm
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.HodgeStarFour

/-!
# Coordinate two-forms on the flat four-torus

## Main definition

* `Manifold.FlatTorus.coordTwoForm i j`: the constant form `dxᵢ ∧ dxⱼ` on the four-torus.

## Main results

* `Manifold.FlatTorus.hodgeStar_coordTwoForm`: `⋆(dx₀ ∧ dx₁) = dx₂ ∧ dx₃` and conversely.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

/-- The constant two-form `dxᵢ ∧ dxⱼ` on the flat four-torus. -/
def coordTwoForm (i j : Fin 4) :
    (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ := fun _ =>
  (CoordinateForm.coordForm ℝ i j).compContinuousLinearMap
    (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

/-- The standard basis of a tangent space of the flat four-torus. -/
def coordBasis (q : FlatTorus 4) : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The standard basis is orthonormal. -/
theorem coordBasis_orthonormal (q : FlatTorus 4) (k l : Fin 4) :
    (metric 4).inner q (coordBasis q k) (coordBasis q l) = if k = l then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite k l

/-- The standard basis is positively oriented. -/
theorem coordBasis_orientation (q : FlatTorus 4) :
    ((coordBasis q).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (orientation 4).toFun q :=
  Basis.orientation_reindex _ _

/-- The values of a coordinate two-form on the standard basis. -/
theorem coordTwoForm_coordBasis (i j k l : Fin 4) (q : FlatTorus 4) :
    coordTwoForm i j q ![coordBasis q k, coordBasis q l] =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  change (CoordinateForm.coordForm ℝ i j) (fun t => EuclideanSpace.equiv (Fin 4) ℝ
    (![(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis k,
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis l] t)) = _
  rw [show (fun t => EuclideanSpace.equiv (Fin 4) ℝ
      (![(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis k,
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis l] t)) =
      ![Pi.single k (1 : ℝ), Pi.single l (1 : ℝ)] from funext fun t => by
        fin_cases t <;> simp <;> rfl,
    CoordinateForm.coordForm_apply]
  simp [Pi.single_apply]

/-- On the flat four-torus the Hodge star exchanges `dx₀ ∧ dx₁` and `dx₂ ∧ dx₃`. -/
theorem hodgeStar_coordTwoForm :
    hodgeStar (metric 4) (orientation 4) 2 (coordTwoForm 0 1) = coordTwoForm 2 3 ∧
      hodgeStar (metric 4) (orientation 4) 2 (coordTwoForm 2 3) = coordTwoForm 0 1 := by
  have key : hodgeStar (metric 4) (orientation 4) 2 (coordTwoForm 0 1) = coordTwoForm 2 3 := by
    funext q
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := hodgeStar_two_form_four_values (metric 4)
      (orientation 4) finrank_euclideanSpace_fin (coordBasis q) (coordBasis_orthonormal q)
      (coordBasis_orientation q) (coordTwoForm 0 1)
    refine ContinuousAlternatingMap.ext_pair_of_basis (coordBasis q) fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact a1.trans (by simp [coordTwoForm_coordBasis])
      | exact a2.trans (by simp [coordTwoForm_coordBasis])
      | exact a4.trans (by simp [coordTwoForm_coordBasis])
      | exact a5.trans (by simp [coordTwoForm_coordBasis])
      | exact a6.trans (by simp [coordTwoForm_coordBasis])
      | exact (ContinuousAlternatingMap.apply_pair_swap _ _ _).trans
          ((congrArg (-·) a3).trans (by simp [coordTwoForm_coordBasis]))
  exact ⟨key, by rw [← key, hodgeStar_hodgeStar_two_form_four _ _ finrank_euclideanSpace_fin]⟩

/-- The forms `dx₀ ∧ dx₁` and `dx₂ ∧ dx₃` on the flat four-torus differ by more than a sign. -/
theorem coordTwoForm_ne : coordTwoForm 2 3 ≠ coordTwoForm 0 1 ∧
    coordTwoForm 2 3 ≠ -coordTwoForm 0 1 := by
  constructor <;> intro h
  · have h' : coordTwoForm 2 3 0 ![coordBasis 0 0, coordBasis 0 1] =
        coordTwoForm 0 1 0 ![coordBasis 0 0, coordBasis 0 1] := by rw [h]
    simp [coordTwoForm_coordBasis] at h'
  · have h' : coordTwoForm 2 3 0 ![coordBasis 0 0, coordBasis 0 1] =
        -coordTwoForm 0 1 0 ![coordBasis 0 0, coordBasis 0 1] := by rw [h]; rfl
    simp [coordTwoForm_coordBasis] at h'

end Manifold.FlatTorus

end
