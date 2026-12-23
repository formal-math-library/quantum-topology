/-
Exact fields in the frames of a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildFrames

/-!
# Exact fields in moving frames

The frames of a family of data keep their orientation. So an exact field can be read in all of them,
if this holds for one of them.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_forall_frame_eq`: **the field in the opposite
  frames** of the data.
-/

open Manifold Matrix FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The field `N` in the frames of data**, read in the opposite way, if the frame at `v₀` is
opposite to that of `N`. -/
theorem ExactField.exists_forall_frame_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} (N : ExactField o) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : DataPath M V} {v₀ : V} (h : ∀ k x, Q.frame v₀ k x = -N.frame k x) :
    ∃ G : V → ExactField o, ∀ v, (G v).form = N.form ∧ Q.frame v = fun k y => -(G v).frame k y := by
  suffices h0 : ∀ v, IsPositiveFrame o fun k y => -Q.frame v k y by
    choose G hG hG' using fun v => exists_exactField (h0 v) N.isSmoothForm
    exact ⟨G, fun v => ⟨hG' v, funext₂ fun k y => by rw [hG, neg_neg]⟩⟩
  intro v
  have h1 (v : V) (x : M) : frameMatrix (Q.isLocalFrameOn 0) (Q.frame v) x *
      frameMatrix N.isFrame (Q.frame 0) x = frameMatrix N.isFrame (Q.frame v) x :=
    frameMatrix_mul N.isFrame (Q.isLocalFrameOn 0) x
  have h2 (x : M) : frameMatrix N.isFrame (Q.frame v₀) x = -1 :=
    frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun k => by simp [h, Matrix.one_apply]
  -- the determinants do not change their signs
  have h3 (x : M) (v : V) : 0 < (frameMatrix (Q.isLocalFrameOn 0) (Q.frame v) x).det := by
    have h4 : Continuous fun v => frameMatrix (Q.isLocalFrameOn 0) (Q.frame v) x := by
      refine continuous_matrix fun i j => ?_
      have h5 := (Q.contMDiff_frame i j).continuous
      have h6 : Continuous fun v : V => (v, x) := by fun_prop
      have h7 := h5.comp h6
      exact h7
    by_contra h5
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge h4.matrix_det ⟨v, not_lt.1 h5⟩
      ⟨0, by rw [frameMatrix_self, det_one]; exact zero_le_one⟩
    exact (isUnit_det_frameMatrix (Q.isLocalFrameOn 0) (Q.isLocalFrameOn w) x).ne_zero hw
  have h4 (x : M) : 0 < (-frameMatrix N.isFrame (Q.frame v) x).det := by
    have h5 := congrArg det (h1 v₀ x)
    have h6 := congrArg det (h1 v x)
    rw [det_mul] at h5 h6
    rw [h2, det_neg, Fintype.card_fin, det_one] at h5
    rw [det_neg, Fintype.card_fin, ← h6]
    nlinarith [h3 x v, h3 x v₀]
  convert N.isPositiveFrame.sum_smul (R := fun x => -frameMatrix N.isFrame (Q.frame v) x) ?_ h4
    using 3 with k x
  · simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, sum_frameMatrix_smul]
  · exact fun i j => (contMDiff_frameMatrix N.isFrame (Q.isLocalFrameOn v) i j).neg

end SeibergWitten.HeegaardPlug
