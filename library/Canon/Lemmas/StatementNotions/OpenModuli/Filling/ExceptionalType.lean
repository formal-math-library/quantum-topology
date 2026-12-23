/-
The surfaces whose capped surfaces are exceptional.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Exceptional

/-!
# Surfaces whose capped surfaces are exceptional

Removing half discs at the boundary does not change the homotopy type. So a surface whose capped
surface is a disc with at most two free arcs is a disc with at most two ends, and a surface whose
capped surface is an annulus without half discs is an annulus.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.simplyConnectedSpace_or_annulus`.
-/

open Set Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli.CappedSurface

variable {ι : Type} [Finite ι] {M : CappedSurface ι} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {j : S → M.carrier}

/-- There are at most as many half discs as components of the free boundary. -/
theorem card_le_card_components : Nat.card ι ≤ Nat.card (ConnectedComponents M.free) := by
  have := M.finite_connectedComponents_free
  exact Nat.card_le_card_of_injective _ M.arcs.injective_mk_finish

/-- A surface whose capped surface is a disc with at most two half discs or an annulus is a disc
with at most two ends or an annulus. -/
theorem simplyConnectedSpace_or_annulus (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjr : range j = M.opened)
    (hM : SimplyConnectedSpace M.carrier ∧ Nat.card (ConnectedComponents M.free) ≤ 2 ∨
      Surface.IsOfType M.carrier 0 2 0 ∧ M.free = (𝓡∂ 2).boundary M.carrier) :
    SimplyConnectedSpace S ∧ Nat.card ι ≤ 2 ∨ Nonempty (S ≃ₜ Circle × I) := by
  have e : S ≃ₜ M.opened :=
    (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding.toHomeomorph.trans
      (.setCongr hjr)
  refine hM.imp (fun ⟨h1, h2⟩ => ⟨?_, M.card_le_card_components.trans h2⟩) fun ⟨h1, h2⟩ => ?_
  · obtain ⟨f⟩ := M.nonempty_homotopyEquiv_opened (W := univ) fun i y z _ _ _ => mem_univ _
    exact (((e.trans (.setCongr (inter_univ _).symm)).toHomotopyEquiv.trans f).trans
      (Homeomorph.Set.univ _).toHomotopyEquiv).simplyConnectedSpace
  · obtain ⟨f⟩ := Surface.nonempty_homeomorph_of_isOfType h1 Surface.isOfType_cylinder
    refine ⟨(e.trans ((Homeomorph.setCongr (eq_univ_of_forall fun x hx => ?_)).trans
      (Homeomorph.Set.univ _))).trans f⟩
    obtain ⟨i, y, -, rfl⟩ := mem_iUnion.1 hx
    have h3 : M.cap i (edgePoint 0) ∈ M.free := h2 ▸ (by
      rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
        HalfSpace.mem_boundary_iff]
      simp [edgePoint])
    exact h3.2 i 0 (by norm_num) rfl

end StatementNotions.OpenModuli.CappedSurface
