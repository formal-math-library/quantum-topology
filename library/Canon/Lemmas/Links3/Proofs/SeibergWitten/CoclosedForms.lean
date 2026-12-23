import Canon.Lemmas.Links2.Proofs.Manifold.FrameCodifferential
import Canon.Lemmas.SeibergWitten.Generic.Perturbations
import Canon.Published3.Manifold.CoclosedForm

/-!
# Co-closed one-forms in the frame

The perturbations of the Seiberg-Witten equations in the proofs are one-forms given by their
components in a frame.  For the metric and the orientation in which the frame is orthonormal and
positive they are the official co-closed one-forms.

## Main results

* `mem_coclosedForms_iff`: the components belong to the space of the proofs exactly if the one-form
  is co-closed.
-/

open scoped Manifold ContDiff
open Module Set Manifold

namespace Published3.Links.CoclosedForms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : _root_.Manifold.Orientation (𝓡 3) M)

/-- **The co-closed one-forms** of the proofs, which are given by their components in an orthonormal
frame, are the official ones. -/
theorem mem_coclosedForms_iff
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) {a : M → Fin 3 → ℝ} :
    a ∈ SeibergWitten.coclosedForms he ↔ IsCoclosedForm g o (ofFrame he fun i x => a x i) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a ↔
      IsSmoothForm (𝓡 3) (ofFrame he fun i x => a x i) := by
    refine ⟨fun h => isSmoothForm_ofFrame he (contMDiff_pi_space.1 h),
      fun h => contMDiff_pi_space.2 fun i => ?_⟩
    have := h.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
    simpa only [ofFrame_apply_frame] using this
  rw [IsCoclosedForm, ← hs]
  refine and_congr_right fun ha => ?_
  have h := Published2.Links.Manifold.codifferential_ofFrame he g o hg ho (contMDiff_pi_space.1 ha)
  refine ⟨fun h0 => funext fun x => ContinuousAlternatingMap.ext fun v => ?_, fun h0 x => ?_⟩
  · rw [Subsingleton.elim v ![]]
    exact (h x).trans (neg_eq_zero.2 (h0 x))
  · refine neg_eq_zero.1 ((h x).symm.trans ?_)
    rw [h0]
    rfl

end Published3.Links.CoclosedForms
