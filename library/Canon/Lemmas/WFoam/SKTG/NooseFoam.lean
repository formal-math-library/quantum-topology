import Canon.Lemmas.WFoam.SKTG.AssociatorValue
import Canon.Lemmas.WFoam.SKTG.FoldVertex

/-!
# The value of an expansion on the noose read as a foam

The noose read as a foam is a merging vertex whose branches are joined by a loop, the outer
branch running backwards. So the value of an expansion on it is the fold of the series of the
vertex, drawn on the loop.

## Main results

* `WFoamB.ArrowSpace.value_toFoam_nooseDiagram`: the value on the noose.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace StrandDiagram
open IsFoamOf (toFoam)

namespace SKTG

/-- The noose read as a foam, with a slot on its loop. -/
def nooseFrame : Diagram Unit :=
  Diagram.mk 1 [true] 0
    [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, [Mark.over 0], End.leg 0 1)] [] [()]

theorem isFrame_nooseFrame : nooseFrame.IsFrame 1 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K] [CharZero K] (o : Bool)

/-- **The value on the noose**: the fold of the series of the vertex. -/
theorem value_toFoam_nooseDiagram (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (SKTG.nooseDiagram : Diagram Bool)) =
      fillSeries K o SKTG.nooseFrame (foldSeries K V) := by
  let d : Diagram Bool := toFoam SKTG.nooseDiagram
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 2 :=
    ((Equiv.sumEmpty _ _).trans ((Equiv.emptySum _ _).prodCongr (Equiv.refl _))).trans
      (finProdFinEquiv.trans (finCongr rfl))
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      {Sum.inl (Sum.inr ⟨0, by decide⟩)} := by
    decide
  have hX : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨0, by decide⟩) =
      switchSeries K ![true, false] V := by
    have h : d.isOut (End.leg 0 1) = true ∧ d.isOut (End.leg 0 2) = false := by decide
    change vertexSeries K V true (!d.isOut (End.leg 0 1)) (!d.isOut (End.leg 0 2)) = _
    rw [h.1, h.2, vertexSeries, if_pos rfl]
    rfl
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) = switchSeries K ![true, false] V := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_singleton]
    simp only [boxTerm, hX]
    exact (placeSeries_congr (f' := fun i : Fin 2 => i) _
      (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _).trans (placeSeries_id (fun _ _ h => h) _)
  rw [hp, show (d.frameWith fun x => (d.slotAt x).map e) =
      SKTG.nooseFrame.regroup (![[0, 1]] : Fin 1 → List (Fin 2)) from rfl,
    fillSeries_regroup K o SKTG.isFrame_nooseFrame isRewiring_foldRewire]
  refine congrArg _ (GradedCompletion.ext fun k => ?_)
  rw [component_rewordSeries, component_switchSeries, component_foldSeries]
  rfl

end ArrowSpace

end WFoamB
