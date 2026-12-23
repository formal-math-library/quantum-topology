import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InteriorPush
import Mathlib.Topology.Homotopy.Basic

/-!
# Maps moved off the boundary

A map of a compact space into a 3-manifold is homotopic to one into the interior: finitely many
pushes up the first coordinate of a chart carry a compact set off the boundary.
-/

open Set Filter Topology
open scoped Manifold unitInterval

noncomputable section

namespace Canon.SphereTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]

/-- A push of the manifold into itself carries a given compact set into the interior. -/
theorem exists_push_interior {C : Set M} (hC : IsCompact C) :
    ∃ F, IsSurfacePush (∅ : Set M) F ∧ ∀ x ∈ C, F (1, x) ∈ (𝓡∂ 3).interior M := by
  refine hC.induction_on
    (p := fun A ↦ ∃ F, IsSurfacePush (∅ : Set M) F ∧ ∀ x ∈ A, F (1, x) ∈ (𝓡∂ 3).interior M)
    ⟨ContinuousMap.snd, ⟨fun _ ↦ rfl, fun _ _ h ↦ h, fun _ _ ↦ .inl rfl⟩, fun x h ↦ h.elim⟩
    (fun A B hAB ⟨F, hF, hA⟩ ↦ ⟨F, hF, fun x hx ↦ hA x (hAB hx)⟩)
    (fun A B ⟨F, hF, hA⟩ ⟨G, hG, hB⟩ ↦
      ⟨G.comp (ContinuousMap.fst.prodMk F), hF.comp hG, fun x hx ↦ ?_⟩) fun x _ ↦ ?_
  · show G (1, F (1, x)) ∈ _
    rcases hx with hx | hx
    · exact hG.mem_interior 1 (hA x hx)
    · rcases hF.eq_or_mem 1 x with h | h
      · rw [h]
        exact hB x hx
      · exact hG.mem_interior 1 h
  · obtain ⟨N, hN, F, hF, h⟩ := exists_surfacePush_nhds (S := (∅ : Set M))
      (chartAt (EuclideanHalfSpace 3) x) (mem_chart_source _ x) fun _ _ _ _ _ h ↦ h.elim
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, F, hF, h⟩

/-- A continuous map of a compact space into a 3-manifold is homotopic to one which avoids the
boundary. -/
theorem exists_homotopic_off_boundary {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y, M)) :
    ∃ g : C(Y, M), f.Homotopic g ∧ Disjoint (range g) ((𝓡∂ 3).boundary M) := by
  obtain ⟨F, hF, h⟩ := exists_push_interior (isCompact_range f.continuous)
  refine ⟨⟨fun y ↦ F (1, f y), by fun_prop⟩,
    ⟨{ toFun := fun q ↦ F (q.1, f q.2)
       map_zero_left := fun y ↦ hF.apply_zero (f y)
       map_one_left := fun _ ↦ rfl }⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨y, rfl⟩ hb
  have := h (f y) (mem_range_self y)
  rw [← ModelWithCorners.compl_boundary] at this
  exact this hb

end Canon.SphereTheorem
