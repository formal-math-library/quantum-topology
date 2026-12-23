import Canon.Lemmas.WFoam.SKTG.BalloonAgree
import Canon.Lemmas.WFoam.SKTG.FillMap
import Canon.Lemmas.WFoam.SKTG.OpenedDegreeZero

/-!
# The switch and the unzips of the zigzag on filled frames

Maps that act on the diagrams on the skeleton of a graph as the switch and the unzip of arrow
diagrams do act so on the frames of the zigzag. The values of degree zero of the zigzag are the
skeleta read as foams.

## Main results

* `WFoamB.SKTG.bubbleSlot_switch`, `WFoamB.SKTG.zigzagSlot_unzip`: the unary equations of
  `WFoamB.SKTG.ActsAlongZigzag`.
* `WFoamB.ArrowSpace.openedValue_zero_skeleton`: the value of degree zero.
-/

namespace WFoamB

open Diagram ArrowSpace SKTG
open IsFoamOf (toFoam foamType)

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The value of degree zero is the skeleton read as a foam and cut open. -/
theorem openedValue_zero_skeleton [CharZero K] {W : ℕ → ArrowAlgebra.Series K 2}
    {C : ArrowAlgebra.Series K 1}
    (hW : ∀ v, GradedCompletion.component (ArrowAlgebra.degreePart K 2) 0 (W v) = 1)
    (hC : GradedCompletion.component (ArrowAlgebra.degreePart K 1) 0 C = 1)
    {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree) (hg : (d.skeleton : Diagram Unit).Valid)
    (hgm : (d.skeleton : Diagram Unit).marks = []) :
    openedValue K (BoxValues.standard W C) d 0 =
      toOpened K (of K true (openLoops (toFoam (d.skeleton : Diagram Unit)))) := by
  obtain ⟨D, hD, hDw, hDe, hDc, e⟩ := exists_value_standard_zero hW hC
    (valid_openLoops_toFoam hd) (wenFree_openLoops (wenFree_toFoam hw))
  have hgw : (openLoops (toFoam (d.skeleton : Diagram Unit))).WenFree :=
    wenFree_openLoops (wenFree_toFoam fun h => List.not_mem_nil (hgm ▸ h))
  unfold openedValue
  rw [e]
  refine congrArg (toOpened K) (of_eq_of_same K true hD (valid_openLoops_toFoam hg)
    (SameEdges.same_of_chords (hDe.symm.trans (sameEdges_skeleton d).toFoam.openLoops) hD hDw hDc
      (valid_openLoops_toFoam hg) hgw rfl (List.eq_nil_of_length_eq_zero ?_)))
  exact hDe.2.2.2.2.trans rfl

/-- A map that acts on the diagrams on one skeleton as a linear map of arrow diagrams does so
on a filled frame on it. -/
theorem map_toOpened_fill {U : Opened K →ₗ[K] Opened K} {f : Raw K true →ₗ[K] Raw K true}
    {G : Diagram Unit} (hU : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges G D →
      U (toOpened K (of K true D)) = toOpened K (f (of K true D)))
    {n : ℕ} {X : Diagram Unit} (hX : X.IsFrame n) (hXw : X.WenFree) (hGX : SameEdges G X)
    (x : ArrowAlgebra K n) :
    U (toOpened K (fill K true X x)) = toOpened K (f (fill K true X x)) :=
  map_fill hX hXw x (f := U ∘ₗ toOpened K) (g := toOpened K ∘ₗ f)
    fun D hD hw h => hU D hD hw (hGX.trans h)

end ArrowSpace

namespace SKTG

variable {K : Type*} [Field K] {U : Opened K →ₗ[K] Opened K}

/-- The switch of one half of the loop. -/
theorem bubbleSlot_switch
    (hU : ∀ D : Diagram Unit, D.Valid → D.WenFree →
      SameEdges (openLoops (toFoam ((bubbleAt (End.leg 0 1) balloonDiagram).skeleton :
        Diagram Unit))) D →
      U (toOpened K (of K true D)) = toOpened K (aux K true (Sum.inl (Sum.inl
        (flipEnd (foamType ((bubbleAt (End.leg 0 1) balloonDiagram).skeleton : Diagram Unit))
          (End.leg 0 2)))) (of K true D)))
    (x : ArrowAlgebra K 1) :
    U (toOpened K (fill K true (toFoam bubbleSlot) x)) =
      toOpened K (aux K true (Sum.inl (Sum.inl (End.leg 0 2)))
        (fill K true (toFoam bubbleSlot) x)) := by
  have he : flipEnd (foamType ((bubbleAt (End.leg 0 1) balloonDiagram).skeleton : Diagram Unit))
      (End.leg 0 2) = End.leg 0 2 := by decide +kernel
  rw [he] at hU
  refine map_toOpened_fill hU ?_ (wenFree_toFoam (by decide +kernel)) ?_ x
  · exact ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-- An unzip along the zigzag. -/
theorem zigzagSlot_unzip {z : Diagram Bool} {S : Diagram Unit} {v : ℕ}
    (hU : ∀ D : Diagram Unit, D.Valid → D.WenFree →
      SameEdges (openLoops (toFoam (z.skeleton : Diagram Unit))) D →
      U (toOpened K (of K true D)) = toOpened K
        (aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (of K true D)))
    (h : z = zigzag₀ ∧ S = zigzagSlot₀ ∨ z = zigzag₁ ∧ S = zigzagSlot₁ ∨
      z = zigzag₂ ∧ S = zigzagSlot₂ ∨ z = zigzag₃ ∧ S = zigzagSlot₃)
    (x : ArrowAlgebra K 1) :
    U (toOpened K (fill K true (toFoam S) x)) =
      toOpened K (aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (fill K true (toFoam S) x)) := by
  refine map_toOpened_fill hU ?_ (wenFree_toFoam ?_) ?_ x
  · rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      exact ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
  · rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide +kernel
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩

end SKTG

end WFoamB
