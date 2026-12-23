/-
Curves in a slot cross the boundary transversally, and the ends of a tangle of cores.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.InnerCores
import Canon.Lemmas.Links5.Proofs.StatedBoundary.RibbonSlot

/-!
# Curves in a slot at the boundary

A curve in a slot, given by its coordinates, meets the boundary transversally when its distance from
the edge has a derivative there.  The points of a tangle over the boundary are its ends.

## Main results

* `Links5.arcVelocity_ne_zero_of_slot`
* `Links5.isHeightGap_of_noEndBetween`
-/

open Set Filter Skein
open Canon.Skein (FramedPoint arcVelocity endTime thickeningModel IsHeightGap SameBoundaryEdge)
open Canon.Skein.Splitting (Slot)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}

/-- A curve that starts or ends as a curve of a slot crosses the boundary transversally there when
its distance from the edge changes. -/
theorem arcVelocity_ne_zero_of_slot (W : Slot o) {γ : ℝ → F × ℝ} {g : ℝ → ℝ × ℝ × ℝ}
    {g' : ℝ × ℝ × ℝ} {b : Bool} (hγ : γ =ᶠ[𝓝[Icc 0 1] endTime b] fun t => W.point (g t))
    (hg : HasDerivWithinAt g g' (Icc 0 1) (endTime b)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (g t).1)
    (hz : (g (endTime b)).1 = 0) (hne : g'.1 ≠ 0) : (arcVelocity γ (endTime b)).1 0 ≠ 0 := by
  have hb := Canon.Skein.endTime_mem b
  obtain ⟨v, hv, hv1⟩ := W.hasMFDerivWithinAt_point hb hg h0
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) (endTime b) :=
    (uniqueDiffOn_Icc_zero_one _ hb).uniqueMDiffWithinAt
  have e : arcVelocity γ (endTime b) = v 1 := by
    rw [arcVelocity, hγ.mfderivWithin_eq (hγ.eq_of_nhdsWithin hb), hv.mfderivWithin hu]
    rfl
  rw [e, hv1]
  exact W.positive.differential_ne_zero (Canon.Skein.planeCoords_zero hz.ge |>.trans hz)
    (by simpa using hne)

/-- The points of a tangle over the boundary are its ends. -/
theorem exists_end_of_mem_support {α : Canon.Skein.StatedTangle F} {x : FramedPoint F}
    (hx : x ∈ α.support) (hb : x.proj.1 ∈ (𝓡∂ 2).boundary F) :
    ∃ e ∈ α.statedEnds, e.1 = x.proj := by
  rcases hx with hx | hx
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact absurd hb ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
      (α.isTangleBand.loop_interior i t))
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    have key : t = 0 ∨ t = 1 := by
      by_contra h
      push Not at h
      exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
        (α.isTangleBand.arc_interior j t ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩) hb
    rcases key with rfl | rfl
    · exact ⟨_, ⟨(j, false), rfl⟩, rfl⟩
    · exact ⟨_, ⟨(j, true), rfl⟩, rfl⟩

/-- Ends that do not lie between those of the standard pictures leave a gap of heights. -/
theorem isHeightGap_of_noEndBetween {ψ : EuclideanHalfSpace 2 → F} {B : Set (F × ℝ)}
    (h : NoEndBetween (𝓡∂ 2) B (ψ 0) (Prod.map ψ slotHeight '' lowerEnd)
      (Prod.map ψ slotHeight '' upperEnd)) {α : Canon.Skein.StatedTangle F}
    (hB : ∀ e ∈ α.statedEnds, e.1 ∈ B) : IsHeightGap (ψ 0) (17 / 32) (3 / 64) α.support := by
  intro k hk hs hkI
  have hb : k.proj.1 ∈ (𝓡∂ 2).boundary F := connectedComponentIn_subset _ _ hs
  obtain ⟨e, he, hek⟩ := exists_end_of_mem_support hk hb
  have hl : (ψ (halfPlanePt 0 1), slotHeight (-1 / 4)) ∈ Prod.map ψ slotHeight '' lowerEnd :=
    ⟨(halfPlanePt 0 1, -1 / 4), ⟨by simp [halfPlanePt_val_zero], halfPlanePt_val_one _ _,
      by norm_num⟩, rfl⟩
  have hu : (ψ (halfPlanePt 0 (-1)), slotHeight (5 / 4)) ∈ Prod.map ψ slotHeight '' upperEnd :=
    ⟨(halfPlanePt 0 (-1), 5 / 4), ⟨by simp [halfPlanePt_val_zero], halfPlanePt_val_one _ _,
      by norm_num⟩, rfl⟩
  refine h k.proj (hek ▸ hB e he) hb (connectedComponentIn_eq hs).symm _ hl _ hu ?_
  have h1 : k.height = k.proj.2 := rfl
  simp only [slotHeight]
  constructor <;> linarith [hkI.1, hkI.2]

end Links5
