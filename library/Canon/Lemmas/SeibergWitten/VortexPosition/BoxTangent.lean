/-
Tangent vectors of a box.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature

/-!
# Tangent vectors of a box

The quaternion of a vector in a box is its tangent vector in the frame.
-/

open EmbeddedContact SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface (tangentVector)
open scoped ContDiff Manifold Quaternion

universe u

namespace SeibergWitten.VortexPosition

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

/-- The differential of coordinates in the frame. -/
theorem tangentVector_boxQuaternion (Φ : ℂ × ℂ → ℝ × Y) (p x : ℂ × ℂ) :
    tangentVector e (Φ p) (boxQuaternion he Φ p x) = boxDeriv Φ p x := by
  have h1 := (he.toBasisAt (mem_univ (Φ p).2)).sum_equivFun (boxDeriv Φ p x).2
  rw [Fin.sum_univ_three] at h1
  have h2 : boxQuaternion he Φ p x = ⟨boxComponent he Φ p none x, boxComponent he Φ p (some 0) x,
      boxComponent he Φ p (some 1) x, boxComponent he Φ p (some 2) x⟩ := by
    ext <;> simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three,
      SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  rw [h2]
  refine Prod.ext rfl (Eq.trans ?_ h1)
  simp only [he.toBasisAt_coe]
  rfl

end SeibergWitten.VortexPosition
