/-
The affine projection onto the extended simplex.
-/
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# The projection onto the extended simplex

The extended simplex is an affine hyperplane of the ambient space; the projection along the first
coordinate axis extends families over it to families over the ambient space.

## Main definitions

* `StableMappingClass.Classifying.simplexPoint`: the projection.
-/

open HigherBord
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {l : ℕ}

/-- The affine projection of the ambient space onto the extended simplex along the first
coordinate axis. -/
def simplexPoint (v : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨v + (1 - ∑ i, v i) • Pi.single 0 1, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]⟩

/-- The projection is smooth. -/
theorem contDiff_simplexPoint : ContDiff ℝ ∞ fun v : Fin (l + 1) → ℝ => (simplexPoint v).1 :=
  contDiff_id.add ((contDiff_const.sub
    (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)).smul contDiff_const)

/-- The projection fixes the extended simplex. -/
theorem simplexPoint_val (s : ExtSimplex l) : simplexPoint s.1 = s := by
  apply Subtype.ext
  simp [simplexPoint, s.2]

/-- The projection is continuous. -/
theorem continuous_simplexPoint : Continuous (simplexPoint (l := l)) :=
  contDiff_simplexPoint.continuous.subtype_mk _

end StableMappingClass.Classifying
