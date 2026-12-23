/-
The parts of two-forms across an exact field.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState

/-!
# Two-forms across a field

A two-form on the product of the line and a three-manifold has a part on the planes that are
orthogonal to an exact field. In holomorphic coordinates whose first coordinate contains the time,
it is the part of the two-form along the second coordinate.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.crossForm E τ`: this part.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.abs_det_boxMatrix_mul_crossForm`
-/

open Complex EmbeddedContact Manifold Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (E : ExactField o)
  (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)

/-- The part of the two-form `τ` on the planes orthogonal to the field. -/
def crossForm (x : ℝ × M) : ℝ :=
  E.field x.2 ⬝ᵥ fun k => τ x ![(0, E.frame (k + 1) x.2), (0, E.frame (k + 2) x.2)]

/-- **The part across the field** in holomorphic coordinates that contain the time. -/
theorem abs_det_boxMatrix_mul_crossForm {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ}
    (hΦ : ∀ u, boxDeriv Φ p (I • u) = leftMul E.isFrame E.field (Φ p).2 (boxDeriv Φ p u))
    (ht : ∀ u, (boxDeriv Φ p u).1 = u.1.im) :
    |(boxMatrix E.isFrame Φ p).det| * E.crossForm τ (Φ p) = boxForm Φ τ p ![(0, 1), (0, I)] := by
  set y := (Φ p).2
  set v := E.field y
  set Y := E.coord y (boxDeriv Φ p (1, 0)).2
  set X := E.coord y (boxDeriv Φ p (0, 1)).2
  have h1 : boxDeriv Φ p (I, 0) = (-(v ⬝ᵥ Y), E.vector (v ⨯₃ Y) y) := by
    have h2 := (hΦ (1, 0)).trans (E.leftMul_eq y _)
    rw [ht (1, 0)] at h2
    simpa using h2
  have h2 : boxDeriv Φ p (0, I) = (-(v ⬝ᵥ X), E.vector (v ⨯₃ X) y) := by
    have h2 := (hΦ (0, 1)).trans (E.leftMul_eq y _)
    rw [ht (0, 1)] at h2
    simpa using h2
  have hY : v ⬝ᵥ Y = -1 := by
    have h3 := (congrArg Prod.fst h1).symm.trans (ht (I, 0))
    simp only [I_im] at h3
    linarith
  have hX : v ⬝ᵥ X = 0 := by
    have h3 := (congrArg Prod.fst h2).symm.trans (ht (0, I))
    simpa using h3
  have hm : boxMatrix E.isFrame Φ p = Matrix.of ![![0, 1, 0, 0],
      ![Y 0, (v ⨯₃ Y) 0, X 0, (v ⨯₃ X) 0], ![Y 1, (v ⨯₃ Y) 1, X 1, (v ⨯₃ X) 1],
      ![Y 2, (v ⨯₃ Y) 2, X 2, (v ⨯₃ X) 2]] := by
    have h3 (u : ℂ × ℂ) (k : Fin 3) :
        boxForms E.isFrame Φ p k.succ u = E.coord y (boxDeriv Φ p u).2 k := rfl
    have h4 (u : ℂ × ℂ) : boxForms E.isFrame Φ p 0 u = (boxDeriv Φ p u).1 := rfl
    ext i j
    rw [boxMatrix, Matrix.of_apply, Matrix.of_apply, coe_boxBasis]
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [h4, ht]
      fin_cases j <;> simp
    · rw [h3]
      fin_cases j
      · fin_cases k <;> rfl
      · change E.coord y (boxDeriv Φ p (I, 0)).2 k = _
        rw [h1, E.coord_vector]
        fin_cases k <;> rfl
      · fin_cases k <;> rfl
      · change E.coord y (boxDeriv Φ p (0, I)).2 k = _
        rw [h2, E.coord_vector]
        fin_cases k <;> rfl
  have hd : (boxMatrix E.isFrame Φ p).det = X ⬝ᵥ X := by
    rw [hm, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_succ, Matrix.det_fin_three]
    simp [cross_apply, dotProduct, Fin.sum_univ_three, Fin.succAbove] at hY hX ⊢
    linear_combination (-(X 0 * X 0 + X 1 * X 1 + X 2 * X 2)) * hY +
      (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) * hX
  have h3 (a : Fin 3 → ℝ) : ((0, E.vector a y) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      ∑ k, a k • ((0, E.frame k y) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      rfl
  have h4 : boxDeriv Φ p (0, 1) = (0, E.vector X y) :=
    Prod.ext (by simpa using ht (0, 1)) (E.vector_coord y _).symm
  have h5 : 0 ≤ X ⬝ᵥ X := Finset.sum_nonneg fun k _ => mul_self_nonneg (X k)
  rw [hd, abs_of_nonneg h5, boxForm]
  have h6 : boxDeriv Φ p (0, I) = (0, E.vector (v ⨯₃ X) y) := h2.trans (by rw [hX, neg_zero])
  rw [comp_apply_pair, h4.trans (h3 X), h6.trans (h3 _), twoForm_sum_smul,
    cross_cross_eq_smul_sub_smul', hX, zero_smul, sub_zero, dotProduct_smul, smul_eq_mul]
  exact congrArg _ (dotProduct_comm _ _)

end SeibergWitten.HeegaardPlug.ExactField
