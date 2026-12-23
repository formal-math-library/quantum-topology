/-
Every metric has a frame in each homotopy class of frames, joined to a given one by interpolating
data.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.FrameMatrixOfSum
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame

/-!
# The frame with a given transition matrix

* `FarTopology.InstantonClosed.exists_orientedFrame_transition`: the frame with a given matrix: a
  smooth field of matrices of positive determinant is the transition from a given oriented frame to
  another one.
-/

open scoped Manifold ContDiff Matrix ComplexOrder
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The frame with a given matrix**: a smooth field of matrices of positive determinant is the
transition from a given oriented frame to another one. -/
theorem exists_orientedFrame_transition (e : OrientedFrame o) {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (hdet : ∀ x, 0 < (T x).det) :
    ∃ f : OrientedFrame o, e.transition f = T := by
  have hf := SeibergWitten.isLocalFrameOn_sum_smul e.isFrame hT fun x => (hdet x).ne'.isUnit
  have hM : ∀ x, Manifold.frameMatrix e.isFrame
      (fun a y => ∑ b, T y a b • e.toFun b y) x = T x := fun x =>
    SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul e.isFrame fun _ => rfl
  refine ⟨⟨fun a y => ∑ b, T y a b • e.toFun b y, hf, fun x => ?_⟩, funext hM⟩
  rw [← e.positive x]
  exact Manifold.orientation_eq_of_det_frameMatrix_pos _ e.isFrame hf (by rw [hM]; exact hdet x)

end FarTopology.InstantonClosed
