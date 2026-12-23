/-
Charts of a subset that a chart of the space straightens.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Slice charts

If in a chart of a space a subset is the part over the image of a split injection of a smaller
model, the subset has a chart to that model.

## Main results

* `OpenPartialHomeomorph.exists_sliceChart`
-/

open Set Topology

namespace OpenPartialHomeomorph

variable {N H V : Type*} [TopologicalSpace N] [TopologicalSpace H] [TopologicalSpace V]

/-- A subset that a chart maps onto the image of a split injection `A` of a model has a chart to
the model, the chart followed by the splitting `B`. -/
theorem exists_sliceChart (e : OpenPartialHomeomorph N H) {S : Set N} (A : C(V, H)) (B : C(H, V))
    (hBA : ∀ t, B (A t) = t) (hS : ∀ y ∈ e.source, y ∈ S ↔ A (B (e y)) = e y) {x : S}
    (hx : (x : N) ∈ e.source) :
    ∃ c : OpenPartialHomeomorph S V, x ∈ c.source ∧
      ∀ y ∈ c.source, (y : N) ∈ e.source ∧ A (c y) = e y := by
  classical
  have hmem : ∀ t, A t ∈ e.target → e.symm (A t) ∈ S := fun t ht => by
    rw [hS _ (e.map_target ht), e.right_inv ht, hBA]
  let c : OpenPartialHomeomorph S V :=
    { toFun := fun y => B (e y)
      invFun := fun t => if ht : A t ∈ e.target then ⟨e.symm (A t), hmem t ht⟩ else x
      source := Subtype.val ⁻¹' e.source
      target := A ⁻¹' e.target
      map_source' := fun y hy => by
        show A (B (e y)) ∈ e.target
        rw [(hS _ hy).1 y.2]
        exact e.map_source hy
      map_target' := fun t ht => by
        show (if ht : A t ∈ e.target then _ else _ : S).1 ∈ e.source
        rw [dif_pos (show A t ∈ e.target from ht)]
        exact e.map_target ht
      left_inv' := fun y hy => by
        have h := (hS _ hy).1 y.2
        refine Subtype.ext ?_
        rw [dif_pos (by rw [h]; exact e.map_source hy)]
        show e.symm (A (B (e y))) = y
        rw [h, e.left_inv hy]
      right_inv' := fun t ht => by
        rw [dif_pos (show A t ∈ e.target from ht)]
        show B (e (e.symm (A t))) = t
        rw [e.right_inv ht, hBA]
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage A.continuous
      continuousOn_toFun := B.continuous.comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine ((e.continuousOn_symm.comp A.continuous.continuousOn fun t ht => ht)).congr
          fun t ht => ?_
        show (if ht : A t ∈ e.target then _ else _ : S).1 = _
        rw [dif_pos (show A t ∈ e.target from ht)]
        rfl }
  exact ⟨c, hx, fun y hy => ⟨hy, (hS _ hy).1 y.2⟩⟩

end OpenPartialHomeomorph
