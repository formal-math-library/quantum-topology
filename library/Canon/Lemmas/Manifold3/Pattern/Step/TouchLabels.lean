/-
Parent faces at one new face follow each other along the rim.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionTree

/-!
# Parent faces at one new face of a cut region

A face on the subdivided boundary touches the labels of the two edges at it, and they differ only
in the middle between two positions.  So two parent faces that touch one new face are the labels
of two consecutive positions, and two consecutive parent faces touch one new face on each side.
Hence what is known of consecutive labels is known of kept faces at one new face.

## Main results

* `Manifold3.Pattern.CutRegion.exists_next_of_touch`: two faces at one new face are consecutive.
* `Manifold3.Pattern.CutRegion.exists_touch_of_next`: consecutive faces are at one new face.

This file contains auxiliary lemmas only.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- **Two parent faces at one new face are consecutive labels.** -/
theorem exists_next_of_touch {u u' : F} {n : S.New} (h : S.Touch u n) (h' : S.Touch u' n)
    (hne : u ≠ u') : ∃ y, (S.label y = .inl u ∧ S.label (S.region.next y) = .inl u') ∨
      (S.label y = .inl u' ∧ S.label (S.region.next y) = .inl u) := by
  obtain ⟨q, hq, x, hx, ht⟩ := h
  obtain ⟨q', hq', x', hx', ht'⟩ := h'
  obtain rfl : q = q' := Sum.inr_injective (hq.symm.trans hq')
  obtain rfl : x = x' := (doublePerm S.region.fineRegion.next).injective
    (fineBoundary_injective S.region.fineRegion.isBoundary (hx.trans hx'.symm))
  have hne' : (Sum.inl u : F ⊕ L) ≠ .inl u' := fun e => hne (Sum.inl_injective e)
  obtain ⟨⟨⟨y, _ | _⟩, _ | _⟩, _ | _⟩ := x
  all_goals first
    | exact absurd ((ht.elim id id).trans (ht'.elim id id).symm) hne'
    | exact ⟨y, ht.elim
        (fun e => .inl ⟨e.symm, (ht'.resolve_left fun e' => hne' (e.trans e'.symm)).symm⟩)
        fun e => .inr ⟨(ht'.resolve_right fun e' => hne' (e.trans e'.symm)).symm, e.symm⟩⟩

/-- **Two consecutive parent faces touch one new face** on either side of their surface. -/
theorem exists_touch_of_next {u u' : F} {y : S.region.Pos} (h : S.label y = .inl u)
    (h' : S.label (S.region.next y) = .inl u') {x z : V}
    (he : S.plane (S.region.bd y) = (x, z) ∨ S.plane (S.region.bd y) = (z, x)) :
    ∃ n, S.newEdge n = (x, z) ∧ S.Touch u n ∧ S.Touch u' n := by
  let x₀ : S.region.fineRegion.Pos × Bool := (((y, false), true), true)
  have key : ∀ s, sideEdge (S.plane (S.region.bd y)) s = (x, z) →
      ∃ n, S.newEdge n = (x, z) ∧ S.Touch u n ∧ S.Touch u' n := fun s hs =>
    ⟨(.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x₀)), s), by
      rw [← hs]
      simp only [newEdge, surfaceLevel, Sum.elim_inr]
      rw [S.region.faceLevel_faceBoundary S.isLevel]
      exact congrArg (sideEdge · s)
        (S.isLevel _ (S.region.isBoundary.edge_mem y) _ (by simp [x₀]; tauto) _ (by simp)),
      ⟨_, rfl, x₀, rfl, .inl h.symm⟩, ⟨_, rfl, x₀, rfl, .inr h'.symm⟩⟩
  rcases he with he | he
  · exact key false he
  · exact key true (by rw [he]; rfl)

end CutRegion

end Manifold3.Pattern

end
