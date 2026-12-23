import Canon.Lemmas.WFoam.SKTG.AssociatorValue

/-!
# The value of an expansion on the bubble of foams

The bubble read as a foam has two middle edges, each from a leg of the splitting vertex to the
same leg of the merging vertex. For the boxes of an expansion its value is `V' V = 1` on them,
for the series `V` of the merging and `V'` of the splitting vertex.

## Main results

* `WFoamB.ArrowSpace.value_toFoam_bubbleDiagram`: the value is the bubble without arrows.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace
open IsFoamOf (toFoam)

namespace SKTG

/-- The bubble: a negative vertex below a positive one, the leg `1` of the one joined to the leg
`2` of the other. -/
def bubbleDiagram {σ : Type} : Diagram σ :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 1),
      (End.leg 0 1, [], End.leg 1 2), (End.leg 1 0, [], End.tangle 1)] [] []

/-- The bubble read as a foam, with a slot on each of its middle edges, first the outer one. -/
def bubbleFrame : Diagram Unit :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [Mark.over 0], End.leg 1 2),
      (End.leg 0 1, [Mark.over 1], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] []
    (List.replicate 2 ())

/-- The frame has the skeleton of the bubble read as a foam: reading exchanges the legs `1` and `2`
of the merging vertex. -/
theorem skeleton_toFoam_bubbleDiagram {σ τ : Type} :
    (toFoam (bubbleDiagram : Diagram σ)).skeleton = (bubbleFrame.skeleton : Diagram τ) := rfl

theorem isFrame_bubbleFrame : bubbleFrame.IsFrame 2 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K] [CharZero K] (o : Bool)

/-- **The value on the bubble** is the empty series on its middle edges. -/
theorem value_toFoam_bubbleDiagram {V : Series K 2} (hV : IsVertexSeries V) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (SKTG.bubbleDiagram : Diagram Bool)) =
      fillSeries K o SKTG.bubbleFrame (1 : Series K 2) := by
  let d : Diagram Bool := toFoam SKTG.bubbleDiagram
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin (2 + 2) :=
    (((Equiv.sumEmpty _ _).trans ((Equiv.emptySum _ _).prodCongr (Equiv.refl _))).trans
      finProdFinEquiv).trans (finCongr rfl)
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      Insert.insert (Sum.inl (Sum.inr ⟨0, Nat.two_pos⟩))
        {Sum.inl (Sum.inr ⟨1, Nat.one_lt_two⟩)} := by
    decide
  have hs : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨0, Nat.two_pos⟩) =
      vertexSeries K V false true true := rfl
  have hm : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨1, Nat.one_lt_two⟩) = V := by
    have h : d.isOut (End.leg 1 1) = true ∧ d.isOut (End.leg 1 2) = true := by decide
    change vertexSeries K V true (!d.isOut _) (!d.isOut _) = _
    rw [h.1, h.2, vertexSeries, if_pos rfl,
      show (![!true, !true] : Fin 2 → Bool) = fun _ => false by decide, switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) =
      tensorSeries (vertexSeries K V false true true) V := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
    simp only [boxTerm, hs, hm, tensorSeries]
    refine congrArg₂ (· * ·) ?_ ?_ <;>
      exact placeSeries_congr _ (funext <| Fin.forall_fin_two.2 ⟨by rfl, by rfl⟩) _
  have h1 : V * vertexSeries K V false true true = 1 := by
    rw [vertexSeries, if_neg Bool.false_ne_true,
      show (![true, true] : Fin 2 → Bool) = fun _ => true by decide]
    exact hV.unitary
  have hu' : vertexSeries K V false true true * V = 1 := by
    obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one _ hV.component_zero
    generalize vertexSeries K V false true true = W at h1 ⊢
    rw [← hu] at h1 ⊢
    rw [Units.eq_inv_of_mul_eq_one_left h1, Units.inv_mul]
  have hg : IsRewiring (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 + 2))) := by
    unfold IsRewiring; decide
  rw [hp, show (d.frameWith fun x => (d.slotAt x).map e) =
      SKTG.bubbleFrame.regroup (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 + 2))) from rfl,
    fillSeries_regroup K o SKTG.isFrame_bubbleFrame hg,
    rewordSeries_tensor_two (fun i => i) Function.injective_id (fun i => i) Function.injective_id
      hg (by decide), placeSeries_id, placeSeries_id, hu']

end ArrowSpace

end WFoamB
