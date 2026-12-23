/-
Maps without fixed points do not carry an embedded ball into itself.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Manifold3.IrreducibleCovering

/-!
# Maps without fixed points and embedded balls

By Brouwer's theorem a continuous map without fixed points does not carry the open part of an
embedded closed ball into itself.

## Main results

* `Manifold3.not_image_subset_of_forall_ne`
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]
  {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z}

/-- A map without fixed points does not carry an embedded open ball into itself. -/
theorem not_image_subset_of_forall_ne (hf : IsEmbedding f) {d : Z → Z} (hd : Continuous d)
    (hfree : ∀ z, d z ≠ z) :
    ¬ d '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ⊆
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  intro h
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hmem : ∀ x, d (f x) ∈ range f := fun x =>
    hK.closure_subset_iff.2 ((h.trans (image_subset_range _ _)))
      (image_closure_subset_closure_image hd
        (mem_image_of_mem d (range_subset_closure_image hf.continuous (mem_range_self x))))
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x => hf.toHomeomorph.symm ⟨d (f x), hmem x⟩
  have hg : Continuous g :=
    hf.toHomeomorph.symm.continuous.comp ((hd.comp hf.continuous).subtype_mk _)
  classical
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => if hx : x ∈ closedBall 0 1 then g ⟨x, hx⟩ else x
  have hF : ContinuousOn F (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hg).congr fun x => by simp [F, mem_closedBall_zero_iff.1 x.2])
  obtain ⟨x, hx, hfix⟩ := Brouwer.exists_fixedPoint_closedBall hF fun x hx => by
    simp only [F, dif_pos hx]
    exact (g ⟨x, hx⟩).2
  have hgx : g ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((dif_pos hx).symm.trans hfix)
  exact hfree (f ⟨x, hx⟩)
    (congrArg Subtype.val ((hf.toHomeomorph.symm_apply_eq).1 hgx))

end Manifold3

end
