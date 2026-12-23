/-
Boundary parts from sets with flat frontier.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Codimension zero parts of the boundary

A manifold embedded in the boundary of another with flat frontier is a codimension zero part of
it: the rest is the closure of the complement.

## Main results

* `BlobComplex.BoundaryPart.exists_of_flatSide`: the part.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {m : ℕ} {M : Manifold (m + 2)} {Y : Manifold (m + 1)}

/-- **A manifold with flat frontier in the boundary is a part of the boundary**, its rest being
the closure of the complement. -/
theorem BoundaryPart.exists_of_flatSide (j : C(Y, M.boundary)) (hj : Function.Injective j)
    (h : ∀ x ∈ frontier (range j), TopManifold.IsFlatSideAt m (range j) x) :
    ∃ p : BoundaryPart M Y, p.incl = j := by
  have hN : ∀ x : M.boundary, ∃ φ : OpenPartialHomeomorph M.boundary
      (EuclideanSpace ℝ (Fin (m + 1))), x ∈ φ.source := TopManifold.exists_chart_boundary
  set P := range j with hPdef
  have hP : IsClosed P := (isCompact_range j.continuous).isClosed
  have hfr : frontier (closure Pᶜ) = frontier P := by
    refine Subset.antisymm ((frontier_closure_subset).trans (frontier_compl P).subset) fun x hx => ?_
    exact (h x hx).closure_compl.mem_frontier
  have hR : ∀ x ∈ frontier (closure Pᶜ), TopManifold.IsFlatSideAt m (closure Pᶜ) x :=
    fun x hx => (h x (hfr ▸ hx)).closure_compl
  have hmeet : closure Pᶜ ∩ P = frontier P := by
    rw [frontier_eq_closure_inter_closure, hP.closure_eq, inter_comm]
  have : CompactSpace ↥(closure Pᶜ) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let R : Manifold (m + 1) :=
    { carrier := ↥(closure Pᶜ)
      isTopologicalManifold := TopManifold.isTopologicalManifold_of_flatSide hN hR }
  have hrim : ∀ y : Y, y ∈ Y.rim ↔ j y ∈ frontier P := fun y => by
    let e : Y ≃ₜ P := (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
    show y ∈ TopManifold.boundary (m + 1) Y ↔ _
    rw [← TopManifold.preimage_boundary e, TopManifold.boundary_of_flatSide hN h]
    rfl
  refine ⟨{
    incl := j
    incl_injective := hj
    rest := R
    restIncl := ⟨Subtype.val, continuous_subtype_val⟩
    restIncl_injective := Subtype.val_injective
    mem_range_or := fun x => ?_
    incl_mem_range_restIncl_iff := fun y => ?_
    restIncl_mem_range_incl_iff := fun a => ?_ }, rfl⟩
  · exact (em (x ∈ P)).imp_right fun hx => ⟨⟨x, subset_closure hx⟩, rfl⟩
  · rw [hrim, ← hmeet]
    exact ⟨fun ⟨a, ha⟩ => ⟨(show a.1 = j y from ha) ▸ a.2, mem_range_self y⟩,
      fun hy => ⟨⟨j y, hy.1⟩, rfl⟩⟩
  · show a.1 ∈ P ↔ a ∈ TopManifold.boundary (m + 1) ↥(closure Pᶜ)
    rw [TopManifold.boundary_of_flatSide hN hR, mem_preimage, hfr, ← hmeet]
    exact ⟨fun ha => ⟨a.2, ha⟩, fun ha => ha.2⟩

end BlobComplex

end
