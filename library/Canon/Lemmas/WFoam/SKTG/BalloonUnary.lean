import Canon.Lemmas.WFoam.SKTG.BalloonSwitchUnzip
import Canon.Lemmas.WFoam.SKTG.OpenedUnary

/-!
# The operations with one input along the zigzag

Acting on arrows as an operation with one input depends only on the skeleton of the graph, so
maps for the kinds of the zigzag act on its filled frames as the switch and the unzips.

## Main results

* `WFoamB.SKTG.ActsOnArrows.of_quot_eq`: the dependence on the skeleton.
* `WFoamB.SKTG.zigzag_unary`: the five equations.
-/

namespace WFoamB

open Diagram ArrowSpace SKTG
open IsFoamOf (toFoam foamType)

namespace SKTG

variable {K : Type*} [Field K]

/-- Graphs without crossings of one skeleton differ only in the lists of their edges. -/
theorem relisted_of_quot_eq {g g' : Diagram Unit} (hg : IsGraph g)
    (h : (Quot.mk _ g : Skeleton) = Quot.mk _ g') : Relisted g g' := by
  have key : ∀ a b, Relation.EqvGen SameSkeleton a b →
      (IsGraph a ↔ IsGraph b) ∧ (IsGraph a → Relisted a b) := fun a b hab => by
    induction hab with
    | rel x y h => exact ⟨iff_of_true h.1 h.isGraph_right, fun _ => h.2⟩
    | refl x => exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, rfl⟩⟩
    | symm x y _ ih =>
      refine ⟨ih.1.symm, fun hy => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih.2 (ih.1.2 hy)
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm⟩
    | trans x y z _ _ i1 i2 =>
      refine ⟨i1.1.trans i2.1, fun hx => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := i1.2 hx
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := i2.2 (i1.1.1 hx)
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
  exact (key g g' (Quot.eqvGen_exact h)).2 hg

/-- Acting on arrows as a switch or an unzip depends only on the skeleton. -/
theorem ActsOnArrows.of_quot_eq {U : Opened K →ₗ[K] Opened K} {i : Op₁} {g g' : Diagram Unit}
    (hg' : IsGraph g') (hm : g'.marks = []) (h : (Quot.mk _ g' : Skeleton) = Quot.mk _ g)
    (hU : ActsOnArrows U i g) : ActsOnArrows U i g' := by
  have hs' : SameEdges g g' := sameEdges_of_quot_eq h.symm
  have hr := relisted_of_quot_eq hg' h
  rcases i with (ε | k) | ε
  · intro hε D hD hw hDg
    rw [hs'.foamType_eq]
    exact hU (by rw [← hs'.isSome_strandAt]; exact hε) D hD hw (hs'.toFoam.openLoops.trans hDg)
  · trivial
  · intro v v' w he hs hu hl D hD hw hDg
    subst he
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => List.not_mem_nil
      (a := z) (hm ▸ mem_marks_of_mem_words (List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)) hz)
    have hk := fun ε => find_eq hg'.1.1 hr.2.2.2.2.1 ε
    have hsg : g.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.leg v' 0) :=
      (hk _).2.1.trans hs
    have hug : Unzippable v v' g := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
      exact ⟨h1, by rw [hr.2.1]; exact h2, by rw [← hs'.isOut_eq]; exact h3,
        by rw [← hs'.isOut_eq]; exact h4, by rw [← hs'.isSome_strandFrom]; exact h5,
        by rw [← hs'.isSome_strandFrom]; exact h6⟩
    have hz := relisted_graphUnzipFrom hg' hr v
    unfold graphUnzipFrom at hz
    simp only [hs, hsg, true_and, if_pos hu, if_pos hug] at hz
    refine hU v v' [] rfl hsg hug ?_ D hD hw (hs'.toFoam.openLoops.trans hDg)
    have e := congrArg List.length hz.2.2.2.2.2
    simp at e
    rw [e, hl, hs'.2.2.2.2]

variable {U : Op₁ × Kind → Opened K →ₗ[K] Opened K}
  (hU : ∀ i : Op₁ × Kind, ∃ g : Diagram Unit, (Quot.mk _ g : Skeleton) = i.2.1 ∧
    ActsOnArrows (U i) i.1 g)

include hU in
/-- A map for the kind of a planar diagram acts on arrows on its skeleton. -/
theorem actsOnArrows_ofDiagram {d : Diagram Bool} (hd : IsDiagram d)
    (hm : (d.skeleton : Diagram Unit).marks = []) (i : Op₁) :
    ActsOnArrows (U (i, (ofDiagram d hd).1)) i (d.skeleton : Diagram Unit) := by
  obtain ⟨g, hg, ha⟩ := hU (i, (ofDiagram d hd).1)
  have e : (Quot.mk _ (d.skeleton : Diagram Unit) : Skeleton) = skeletonOf d :=
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq hd.1)).symm
  exact ha.of_quot_eq (isGraph_skeleton hd.1) hm (e.trans hg.symm)

include hU in
/-- **The switch and the four unzips** of the zigzag act on its frames as those of foams. -/
theorem zigzag_unary (x : ArrowAlgebra K 1) :
    U (Sum.inl (Sum.inl (End.leg 0 2)), (ofDiagram _ isDiagram_bubbleAt_balloon).1)
        (toOpened K (fill K true (toFoam bubbleSlot) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inl (End.leg 0 2)))
        (fill K true (toFoam bubbleSlot) x)) ∧
    U (Sum.inr (End.leg 3 0), (ofDiagram _ isDiagram_zigzag₀).1)
        (toOpened K (fill K true (toFoam zigzagSlot₀) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 3 0))))
        (fill K true (toFoam zigzagSlot₀) x)) ∧
    U (Sum.inr (End.leg 9 0), (ofDiagram _ isDiagram_zigzag₁).1)
        (toOpened K (fill K true (toFoam zigzagSlot₁) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 9 0))))
        (fill K true (toFoam zigzagSlot₁) x)) ∧
    U (Sum.inr (End.leg 0 0), (ofDiagram _ isDiagram_zigzag₂).1)
        (toOpened K (fill K true (toFoam zigzagSlot₂) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (fill K true (toFoam zigzagSlot₂) x)) ∧
    U (Sum.inr (End.leg 5 0), (ofDiagram _ isDiagram_zigzag₃).1)
        (toOpened K (fill K true (toFoam zigzagSlot₃) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 5 0))))
        (fill K true (toFoam zigzagSlot₃) x)) := by
  refine ⟨bubbleSlot_switch (actsOnArrows_ofDiagram hU isDiagram_bubbleAt_balloon (by decide +kernel)
      (Sum.inl (Sum.inl (End.leg 0 2))) (by decide +kernel)) x, ?_, ?_, ?_, ?_⟩
  · exact zigzagSlot_unzip (actsOnArrows_ofDiagram hU isDiagram_zigzag₀ (by decide +kernel) (Sum.inr (End.leg 3 0))
      3 8 [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)) (Or.inl ⟨rfl, rfl⟩) x
  · exact zigzagSlot_unzip (actsOnArrows_ofDiagram hU isDiagram_zigzag₁ (by decide +kernel) (Sum.inr (End.leg 9 0))
      9 6 [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) x
  · exact zigzagSlot_unzip (actsOnArrows_ofDiagram hU isDiagram_zigzag₂ (by decide +kernel) (Sum.inr (End.leg 0 0))
      0 6 [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) x
  · exact zigzagSlot_unzip (actsOnArrows_ofDiagram hU isDiagram_zigzag₃ (by decide +kernel) (Sum.inr (End.leg 5 0))
      5 2 [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) x

end SKTG

end WFoamB
