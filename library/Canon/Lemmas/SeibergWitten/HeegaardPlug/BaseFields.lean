/-
Exact fields with the one-form of one field and the frame of another one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField

/-!
# A field in the frame of another field

Two exact fields can be compared in one frame only. We write an exact field in the frame of another
one: the one-form stays, and the components are those of its differential in the other frame.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.inFrame`: the field in the other frame.
-/

open Manifold Matrix
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N G : ExactField o}

/-- **The field `N` in the frame of `G`**: the exact field with the frame of `G` and the one-form
of `N`. -/
def inFrame (N G : ExactField o) : ExactField o where
  frame := G.frame
  field x k := extDeriv (𝓡 3) N.form x ![G.frame (k + 1) x, G.frame (k + 2) x]
  form := N.form
  isPositiveFrame := G.isPositiveFrame
  contMDiff := contMDiff_pi_space.2 fun _ => N.isSmoothForm.extDeriv.contMDiff_apply_vectorFields
    (contMDiffOn_univ.1 (G.isFrame.contMDiffOn _)) (contMDiffOn_univ.1 (G.isFrame.contMDiffOn _))
  isSmoothForm := N.isSmoothForm
  extDeriv_apply x := twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) _ fun k => G.frame k x

/-- In its own frame the field stays the same. -/
theorem inFrame_eq_self (h : G.frame = N.frame) : N.inFrame G = N :=
  eq_of_form_eq h rfl

/-- Where the frames agree, the components stay the same. -/
theorem inFrame_field_eq {x : M} (h : ∀ k, G.frame k x = N.frame k x) :
    (N.inFrame G).field x = N.field x := by
  funext k
  rw [field_apply, field_apply]
  exact congrArg₂ (fun v w => extDeriv (𝓡 3) N.form x ![v, w]) (h _) (h _)

end SeibergWitten.HeegaardPlug.ExactField
