/-
The coordinates of the rectangles of fingers.
-/
import Canon.Lemmas.Sutured.NotTaut.FingerSystem

/-!
# Coordinates of finger rectangles

The inverse of a rectangle of a finger push is continuous, the closed fingers are compact and the
ends of the segments lie in the rectangles.

## Main results

* `Sutured.FingerPush.isCompact_closedStrip`: the closed fingers are compact.
* `Sutured.FingerPush.continuousOn_coordinate`: the coordinates are continuous.
* `Sutured.FingerPush.edgePoint_mem_fingerBox`: the ends of segments.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.FingerPush

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerPush E Pl Pu)

/-- The closed finger of a piece is compact. -/
theorem isCompact_closedStrip (C : Fin F.count) :
    IsCompact (F.chart C '' closedFingerStrip) :=
  Sutured.isCompact_closedStrip.image_of_continuousOn
    ((F.isDisc C).contMDiffOn.continuousOn.mono closedStrip_subset_fingerBox)

/-- The closed finger is closed. -/
theorem isClosed_closedStrip (C : Fin F.count) : IsClosed (F.chart C '' closedFingerStrip) :=
  (F.isCompact_closedStrip C).isClosed


/-- The coordinate of a finger rectangle. -/
theorem leftInvOn_coordinate (C : Fin F.count) :
    LeftInvOn (Function.invFunOn (F.chart C) fingerBox) (F.chart C) fingerBox :=
  (F.isDisc C).injOn.leftInvOn_invFunOn

/-- The coordinate of a finger rectangle is continuous. -/
theorem continuousOn_coordinate (C : Fin F.count) :
    ContinuousOn (Function.invFunOn (F.chart C) fingerBox) (F.chart C '' fingerBox) := by
  refine (continuousOn_open_iff ((F.isDisc C).isOpen_image isOpen_fingerBox subset_rfl)).2
    fun t ht => ?_
  have he : F.chart C '' fingerBox ∩ Function.invFunOn (F.chart C) fingerBox ⁻¹' t =
      F.chart C '' (fingerBox ∩ t) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzt⟩
      exact ⟨z, ⟨hz, by simpa only [mem_preimage, F.leftInvOn_coordinate C hz] using hzt⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by simpa only [mem_preimage, F.leftInvOn_coordinate C hz] using hzt⟩
  rw [he]
  exact (F.isDisc C).isOpen_image (isOpen_fingerBox.inter ht) inter_subset_left

/-- A segment of a finger ends in the rectangle. -/
theorem edgePoint_mem_fingerBox {C : Fin F.count} {t : ℝ} (ht : t ∈ F.levels C) (b : Bool) :
    (⟨t, if b then -fingerHeight t else fingerHeight t⟩ : ℂ) ∈ fingerBox := by
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  obtain ⟨⟨hh0, hh1⟩, -⟩ := fingerHeight_spec (c := t) ⟨h0, by linarith⟩
  refine ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, ?_⟩
  cases b <;> constructor <;> simp <;> linarith

end Sutured.FingerPush

end
