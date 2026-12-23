/-
The first cut of a Haken manifold, followed by a plan.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Manifold3.Hierarchy.Proofs.First.ClosedSurface
import Canon.Manifold3.Hierarchy.Proofs.First.CompressibleDisc
import Canon.Manifold3.Hierarchy.Proofs.First.CutPlan
import Canon.Manifold3.Hierarchy.Proofs.First.SeamFree
import Canon.Manifold3.Hierarchy.Proofs.First.SeamFreeSurface

/-!
# The first cut

A Haken manifold has a connected witness that is flat in its list with the members of four labels:
a surface of injective coordinates in the gluing when it is closed, or in the double when its
boundary is injective, and a normal disc when its boundary compresses.  What is left after the cut
has boundary in every component, so it has a plan.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_firstCut`.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

variable {test : ℕ × List (List ℕ) → List ℕ → Bool}

/-- **The first cut of a Haken manifold is followed by a plan.** -/
theorem exists_firstCut (hexact : IsExactTest test) (c : ℕ × List (List ℕ))
    (hH : IsTopologicalHaken (tetrahedraSpace c)) :
    ∃ l, test (quadList c) l = true ∧
      HasPlan (IsStageStep test) (tetrahedraSpace (cutList (quadList c) l)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_quadList hH.2.2.1
  set d := quadList c
  have hd : IsTetrahedronList d := isTetrahedronList_quadList
  obtain ⟨hcpt, hcon, hM, ⟨o⟩, hirr, W, hW⟩ := hH
  have := e.symm.compactSpace
  have : ConnectedSpace (tetrahedraSpace d) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hMd := hM.of_homeomorph e.symm
  have hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d) :=
    (isOrientableManifold_of_orientation hM o).of_homeomorph e.symm
  have hi : Manifold3.IsIrreducible (tetrahedraSpace d) :=
    hirr.of_isOpenEmbedding_of_isClosed_range e.isOpenEmbedding e.isClosedEmbedding.isClosed_range
  have hW' := isWitness_image_of_isOpenEmbedding hW e.symm.isOpenEmbedding
    e.symm.isClosedEmbedding.isClosed_range hMd
  have hHd : IsTopologicalHaken (tetrahedraSpace d) :=
    ⟨inferInstance, inferInstance, hMd, (nonempty_orientation_congr e).2 ⟨o⟩, hi, _, hW'⟩
  suffices h : ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ IsTopologicalHaken.IsWitness (flatSet V y) ∧
      IsConnected (flatSet V y) by
    obtain ⟨V, y, hlab, hy, hw, hconn⟩ := h
    exact ⟨_, hasPlan_cutList hexact hd hX hi hlab hy hw hconn⟩
  rcases eq_empty_or_nonempty (TopManifold.boundary 3 (tetrahedraSpace d)) with hb | hb
  · exact exists_first_surface_of_closed hd hHd hb
  have hsph : ∀ x ∈ TopManifold.boundary 3 (tetrahedraSpace d),
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 (tetrahedraSpace d)) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun φ =>
    let ⟨f⟩ := nonempty_homeomorph_closedBall_of_boundary_sphere hMd hX hi hx φ
    not_isTopologicalHaken_of_homeomorph_closedBall f hHd⟩
  by_cases hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 (tetrahedraSpace d))
  · obtain ⟨V, hlab, -⟩ := exists_memberLabels hd
    obtain ⟨g, fold, i₀, i₁, y, hcl, -, -, hfold, hsec, hfi, hcov, hglue, hy, hyc, hyo, hyn,
      hyi, hfree⟩ := exists_seamFree_coordinates hd hX hi hb hinj hsph hlab
    obtain ⟨x, hx, hw, hconn⟩ := exists_first_surface_of_seamFree hd hX hlab hcl hfold hsec
      hfi hcov hglue hy hyc hyo hyn hyi hfree
    exact ⟨V, x, hlab, hx, hw, hconn⟩
  · obtain ⟨V, y, S, hlab, hy, hS, hw, hconn⟩ := exists_first_disc hd hX hinj
    obtain rfl : S = flatSet V y := by
      ext p
      rw [← Subtype.val_injective.mem_set_image (s := S), hS]
      simp only [mem_iUnion, mem_image, flatSet, mem_ofPred_eq]
    exact ⟨V, y, hlab, hy, hw, hconn⟩

end NormalSurfaces.Haken.Hierarchy
