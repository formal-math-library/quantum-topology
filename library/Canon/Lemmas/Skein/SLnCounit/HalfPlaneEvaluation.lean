/-
The evaluation of the stated skein of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.Evaluation
import Canon.Lemmas.Skein.SLnCounit.InteriorRelations
import Canon.Lemmas.Skein.SLnCounit.StackValue
import Canon.Lemmas.Skein.SLnCounit.WallRelations

/-!
# The evaluation of the half-plane

The value of webs descends to an evaluation of the stated skein of the half-plane.

## Main results

* `Skein.SLnCounit.exists_isEvaluation`: the evaluation.
-/

open scoped Manifold

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein SLnTriangle

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ)

/-- **The evaluation of the half-plane**: a linear functional which is an evaluation and has at a
web the value of the web. -/
theorem exists_isEvaluation (hn : 2 ≤ n) :
    ∃ ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R, IsEvaluation ε ∧
      ∀ W, ε (StatedSLnSkein.mk halfPlaneOrientation R v W) = webVal v W := by
  obtain ⟨ε, hε, h1⟩ := exists_linearMap_eq_webVal v hn
    (fun _ => sum_webVal_eq_zero_of_mem_interiorRelators v hn)
    (fun _ => sum_webVal_eq_zero_of_mem_wallRelators v hn)
  exact ⟨ε, ⟨h1, exists_isValue v hε, isValue_sortedStack v hε⟩, hε⟩

end Skein.SLnCounit

end
