/-
Fresh points in every component of a closed surface.
-/
import Canon.Lemmas.Bordism.ComponentOrthogonal

/-!
# Fresh points in every component

A closed surface has finitely many components, each open and infinite, so outside a finite set
there are finitely many points which meet all of them.

## Main results

* `FarTopology.ConformalBlocks.exists_embedding_meeting_components`.
-/

open BordismB Set
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Fresh points in every component**: outside a finite set finitely many distinct points meet
every component. -/
theorem exists_embedding_meeting_components (S : BordismB.ClosedOrientedManifold 2)
    {F : Set S.carrier} (hF : F.Finite) :
    ∃ (n : ℕ) (x : Fin n ↪ S.carrier), (∀ k, x k ∉ F) ∧ ∀ y, ∃ k, x k ∈ connectedComponent y := by
  classical
  have := S.finite_connectedComponents
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : Fintype (ConnectedComponents S.carrier) := Fintype.ofFinite _
  have hfree : ∀ K : ConnectedComponents S.carrier, ∃ x, ConnectedComponents.mk x = K ∧ x ∉ F := by
    intro K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    let e := chartAt (EuclideanSpace ℝ (Fin 2)) y
    have hinf : (e '' (e.source ∩ connectedComponent y)).Infinite :=
      infinite_of_mem_nhds (e y) ((e.isOpen_image_source_inter
        isOpen_connectedComponent).mem_nhds ⟨y, ⟨mem_chart_source _ y, mem_connectedComponent⟩,
          rfl⟩)
    obtain ⟨x, hx, hx'⟩ := (hinf.of_image e).exists_notMem_finite hF
    exact ⟨x, ConnectedComponents.coe_eq_coe'.2 hx.2, hx'⟩
  choose x hx hxF using hfree
  let e := (Fintype.equivFin (ConnectedComponents S.carrier)).symm
  refine ⟨_, ⟨x ∘ e, fun i j h => e.injective
    ((hx _).symm.trans ((congrArg _ h).trans (hx _)))⟩, fun k => hxF _, fun y =>
    ⟨e.symm (ConnectedComponents.mk y), ConnectedComponents.coe_eq_coe'.1 ?_⟩⟩
  show ConnectedComponents.mk (x (e (e.symm _))) = _
  rw [e.apply_symm_apply, hx]

end FarTopology.ConformalBlocks

end
