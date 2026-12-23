/-
The embedding of the complex projective plane in charts.
-/
import Canon.Lemmas.Kirby.ProjectivePlane

/-!
# The embedding of the complex projective plane in charts
-/

open Matrix Kirby Filter Set
open Kirby.ProjectivePlane (chartInv chartFun index affine pairing)
open Kirby.ProjectivePlane renaming vec → affVec
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold.PlaneProjection

/-- Four-space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The fibre of the trivial bundle. -/
private abbrev F₃ := Fin 3 → Fin 3 → ℂ

/-- The projection on the line of a point, as an array. -/
def embedding (x : ProjectivePlane) : F₃ :=
  fun a b => pairing x (a, b)

/-- The entries of the projection at a point of a chart. -/
theorem embedding_chartInv (i : Fin 3) (z : E₄) (a b : Fin 3) :
    embedding (chartInv i z) a b = affVec i (toR4.symm z) a * conj (affVec i (toR4.symm z) b) /
      ∑ l, affVec i (toR4.symm z) l * conj (affVec i (toR4.symm z) l) :=
  rfl

/-- The squared length of an affine vector is not zero. -/
theorem sum_vec_mul_conj_ne_zero (i : Fin 3) (z : E₄) :
    ∑ l, affVec i (toR4.symm z) l * conj (affVec i (toR4.symm z) l) ≠ 0 :=
  ProjectivePlane.sum_mul_conj_ne_zero ⟨_, ProjectivePlane.vec_ne_zero i _⟩

/-- The entries of an affine vector are smooth. -/
theorem contDiff_vec_toR4 (i k : Fin 3) : ContDiff ℝ ∞ fun z : E₄ => affVec i (toR4.symm z) k :=
  ((ProjectivePlane.contDiff_vec i k).restrict_scalars ℝ).comp toR4.symm.contDiff

/-- The projection is smooth in a chart. -/
theorem contDiff_embedding_chartInv (i : Fin 3) :
    ContDiff ℝ ∞ (embedding ∘ chartInv i) := by
  have hc : ∀ k, ContDiff ℝ ∞ fun z : E₄ => conj (affVec i (toR4.symm z) k) := fun k =>
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_vec_toR4 i k)
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  simp only [Function.comp_apply, embedding_chartInv]
  simp only [div_eq_mul_inv]
  exact ((contDiff_vec_toR4 i a).mul (hc b)).mul
    ((ContDiff.sum fun l _ => (contDiff_vec_toR4 i l).mul (hc l)).inv (sum_vec_mul_conj_ne_zero i))

end Manifold.PlaneProjection

end
