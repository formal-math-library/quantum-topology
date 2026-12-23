/-
Trivial corner arcs.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Essential
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Path
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArcShape

/-!
# Trivial corner arcs

A corner arc of a marked surface lies over the half circle of a chart. If it can be pushed into the
boundary, this curve cuts off a half disc.

## Main results

* `Links5.image_range_arcPath`: the curve under a corner arc.
* `Links5.isTrivialArc_range_arcPath`: the curve under a trivial corner arc cuts off a half disc.
-/

noncomputable section

open Set Function Skein
open Canon.Skein (IsCornerChart framedPointInSurface halfPlanePoint cornerModel)
open scoped Manifold ContDiff unitInterval

namespace Links5

variable {S : Canon.MarkedSurface} {p : S.carrier} {φ : EuclideanHalfSpace 2 → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {k : Fin α.numArcs} {ε ε' : ℤˣ}

/-- The curve under a corner arc. -/
theorem image_range_arcPath (hl : α.numLoops = 0) (ha : α.numArcs = 1)
    (h : framedPointInSurface S '' α.support =
      (fun q => ((φ (halfPlanePoint q), q 2), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))) ''
        cornerModel) :
    Subtype.val '' range (arcPath α.toTangle k) = φ '' {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨q, hq, e⟩ := h.subset (mem_image_of_mem _
      (Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ t.2⟩)))
    refine ⟨halfPlanePoint q, ?_, congrArg (fun v => v.1.1) e⟩
    show max (q 0) 0 ^ 2 + q 1 ^ 2 = 1 / 4
    rw [max_eq_left hq.1]
    exact hq.2.1
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x.1 0 := x.2
    obtain ⟨a, ha', e⟩ := h.superset (mem_image_of_mem _
      (show !₂[x.1 0, x.1 1, 1 / 2 + x.1 1 / 2] ∈ cornerModel from ⟨hx0, hx, rfl⟩))
    rcases ha' with h' | h'
    · obtain ⟨i, -⟩ := mem_iUnion.1 h'
      exact absurd i.isLt (by omega)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h'
      obtain rfl : i = k := Fin.ext (by omega)
      refine ⟨_, ⟨⟨t, ht⟩, rfl⟩, (congrArg (fun v => v.1.1) e).trans (congrArg φ ?_)⟩
      exact PuncturedHalfPlane.ext_val (max_eq_left hx0) rfl

/-- **Trivial corner arcs cut off a half disc.** -/
theorem isTrivialArc_range_arcPath (h : Canon.Skein.IsCornerArc S p ε ε' α)
    (ht : α.toTangle.IsTrivialArc k) : IsTrivialArc (𝓡∂ 2) (range (arcPath α.toTangle k)) := by
  have := secondCountableTopology_punctured S
  obtain ⟨hl, ha⟩ := h.numLoops_eq_zero_and_numArcs_eq_one
  obtain ⟨ρ, hρ, hh⟩ := (isTrivialArc_iff hl ha).1 ht
  have hi : ∀ s t : I, arcPath α.toTangle k s = arcPath α.toTangle k t → s = t := fun s t e =>
    Subtype.ext (h.isEmbeddedDiagram.2.2.2.2 k k s s.2 t t.2 e).2
  have h0 : arcPath α.toTangle k 0 ∈ (𝓡∂ 2).boundary S.punctured :=
    α.isTangleBand.end_boundary k false
  have h1 : arcPath α.toTangle k 1 ∈ (𝓡∂ 2).boundary S.punctured :=
    α.isTangleBand.end_boundary k true
  obtain ⟨hp, φ, hφ, hφ0, hφm, hsupp, -⟩ := h
  obtain ⟨y, -, hy⟩ := (image_range_arcPath hl ha hsupp).subset (mem_image_of_mem _ ⟨(0 : I), rfl⟩)
  have hpb : p ∈ connectedComponentIn S.boundary (arcPath α.toTangle k 0 : S.carrier) := by
    have h0' : φ y ∈ S.boundary := by
      rw [hy]
      exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 h0
    rw [← hy]
    exact mem_connectedComponentIn_chart ⟨hp, hφ, hφ0, hφm⟩ h0'
  obtain ⟨β, hβ, hβb, hr⟩ := Export.exists_boundaryLine (puncturedOrientation S) h0
    (Export.not_isCompact_edge (puncturedOrientation S) h0 ⟨p, hpb, not_not.2 hp⟩)
  refine isTrivialArc_of_homotopic_boundary (fun s t => hi s t) (fun t => ⟨fun hb => ?_, ?_⟩)
    hβ hβb ?_ hh
  · by_contra! hne
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.arc_interior k t
      ⟨t.2.1.lt_of_ne fun h => hne.1 (Subtype.ext h.symm),
        t.2.2.lt_of_ne fun h => hne.2 (Subtype.ext h)⟩) hb
  · rintro (rfl | rfl)
    exacts [h0, h1]
  · rw [hr]
    exact (isPreconnected_range ρ.continuous).subset_connectedComponentIn
      ⟨0, ρ.source.trans (arcPath α.toTangle k).source.symm⟩ (range_subset_iff.2 hρ)

end Links5
