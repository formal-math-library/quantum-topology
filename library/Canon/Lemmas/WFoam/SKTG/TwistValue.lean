import Canon.Lemmas.WFoam.SKTG.AssociatorValue

/-!
# The values of an expansion on the two twisted bubbles of foams

The twisted bubble read as a foam has two middle edges that cross. For the boxes of an expansion
its value is the series `V' R V²¹` on them, for the series `V` of the merging vertex, `V'` of
the splitting vertex and the series `R` of the crossing, and this series is determined by it. So
the equation `V e^{t/2} = R V²¹` says that the two twisted bubbles have the values `e^{±t/2}`.

## Main results

* `WFoamB.ArrowSpace.value_toFoam_twistDiagram`: the values.
* `WFoamB.ArrowSpace.value_toFoam_twistDiagram_eq_iff`, `value_toFoam_twistDiagram_mirror`:
  the twist equation.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace StrandsPush StrandDiagram
open IsFoamOf (toFoam)

namespace SKTG

/-- A twisted bubble: the vertices joined leg `1` to leg `1`, the edge between the legs `2`
passing over when `up`, the crossing of sign `up`. -/
def twistDiagram (up : Bool) : Diagram Bool :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0),
      (End.leg 0 1, [if up then Mark.under 0 else Mark.over 0], End.leg 1 1),
      (End.leg 0 2, [if up then Mark.over 0 else Mark.under 0], End.leg 1 2),
      (End.leg 1 0, [], End.tangle 1)] [] [up]

/-- The twisted bubble read as a foam, with a slot on each of its middle edges, first the one
that leaves the lower vertex as its outer edge. -/
def twistFrame : Diagram Unit :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [Mark.over 1], End.leg 1 2),
      (End.leg 0 2, [Mark.over 0], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] []
    (List.replicate 2 ())

theorem isFrame_twistFrame : twistFrame.IsFrame 2 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K] [CharZero K] (o : Bool)

/-- **The values on the twisted bubbles**: `V' R V²¹`, with the inverse crossing from the second
strand to the first when the twist is the other one. -/
theorem value_toFoam_twistDiagram (up : Bool) (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (SKTG.twistDiagram up)) =
      fillSeries K o SKTG.twistFrame
        (vertexSeries K V false true true *
            placeSeries K (if up then ![0, 1] else ![1, 0]) (by cases up <;> decide)
              (crossingSeries K up) *
          placeSeries K ![1, 0] (by decide) V) := by
  let d : Diagram Bool := toFoam (SKTG.twistDiagram up)
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃
      Fin (2 + 2 + 2) :=
    ((Equiv.sumEmpty _ _).trans ((finSumFinEquiv.trans
      (Equiv.swap (0 : Fin (1 + 2)) 1)).prodCongr (Equiv.refl _))).trans
      (finProdFinEquiv.trans (finCongr rfl))
  have hd : d.Valid := by cases up <;> decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      Insert.insert (Sum.inl (Sum.inr ⟨0, Nat.two_pos⟩))
        (Insert.insert (Sum.inl (Sum.inl ⟨0, Nat.one_pos⟩))
          {Sum.inl (Sum.inr ⟨1, Nat.one_lt_two⟩)}) := by
    cases up <;> decide
  have hc : (BoxValues.standard (fun _ => V) C).two d (Sum.inl ⟨0, Nat.one_pos⟩) =
      crossingSeries K up := rfl
  have hs : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨0, Nat.two_pos⟩) =
      vertexSeries K V false true true := by
    cases up <;> rfl
  have hm : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨1, Nat.one_lt_two⟩) = V := by
    have h : d.isOut (End.leg 1 1) = true ∧ d.isOut (End.leg 1 2) = true := by cases up <;> decide
    change vertexSeries K V true (!d.isOut _) (!d.isOut _) = _
    rw [h.1, h.2, vertexSeries, if_pos rfl,
      show (![!true, !true] : Fin 2 → Bool) = fun _ => false by decide, switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) =
      tensorSeries (tensorSeries (vertexSeries K V false true true) (crossingSeries K up)) V := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by cases up <;> decide),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (by cases up <;> decide),
      Finset.noncommProd_singleton]
    simp only [boxTerm, hc, hs, hm, tensorSeries, map_mul, placeSeries_placeSeries, mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_) <;>
      exact placeSeries_congr _ (funext <| Fin.forall_fin_two.2
        ⟨by cases up <;> rfl, by cases up <;> rfl⟩) _
  rw [hp]
  set g : Fin 2 → List (Fin (2 + 2 + 2)) :=
    if up then ![[0, 2, 5], [1, 3, 4]] else ![[0, 3, 5], [1, 2, 4]] with hgdef
  have hg : IsRewiring g := by rw [hgdef]; cases up <;> (unfold IsRewiring; decide)
  rw [show (d.frameWith fun x => (d.slotAt x).map e) = SKTG.twistFrame.regroup g by
      rw [hgdef]; cases up <;> rfl,
    fillSeries_regroup K o SKTG.isFrame_twistFrame hg,
    rewordSeries_tensor_three (fun i => i) (if up then ![0, 1] else ![1, 0]) ![1, 0]
      Function.injective_id (by cases up <;> decide) (by decide)
      (g₀₁ := if up then ![[0, 2], [1, 3]] else ![[0, 3], [1, 2]])
      (by cases up <;> (unfold IsRewiring; decide)) (by cases up <;> decide) hg
      (by rw [hgdef]; cases up <;> decide),
    placeSeries_id]

omit [CharZero K] in
/-- **A series on the middle edges of a twisted bubble is determined by its value.** -/
theorem fill_twistFrame_injective : Function.Injective (fill K o (n := 2) SKTG.twistFrame) := by
  let G₀ : Diagram Unit := Diagram.mk 4 [true, false] 0
    [(End.tangle 1, [Mark.over 1], End.leg 0 2), (End.tangle 0, [Mark.over 0], End.leg 0 1),
      (End.leg 0 0, [], End.leg 1 0), (End.leg 1 1, [], End.tangle 2),
      (End.leg 1 2, [], End.tangle 3)] [] (List.replicate 2 ())
  have hG₀ : G₀.IsFrame 2 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hP : (parallel false 2).frame.IsFrame 2 := (parallel false 2).isFrame_frame (by decide)
  intro x y h
  refine injective_placeMap_strands K o ?_
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  have key : ∀ z, openPair K o outerWiring 2 0 (fill K o SKTG.twistFrame z) =
      fill K o (parallel false 2).frame z := fun z => by
    rw [openPair_fill o outerWiring (v' := 0) (w' := 1) (G₀ := G₀)
        (G := (parallel false 2).frame) SKTG.isFrame_twistFrame
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hP (by decide +kernel)]
  rw [← key, ← key, h]

omit [CharZero K] in
/-- The same for series. -/
theorem fillSeries_twistFrame_injective :
    Function.Injective (fillSeries K o (n := 2) SKTG.twistFrame) := fun _ _ h =>
  GradedCompletion.ext fun d => fill_twistFrame_injective o (congrFun h d)

/-- **The twist equation**: the value on the twisted bubble is `e^{t/2}` exactly when
`V e^{t/2} = R V²¹`. -/
theorem value_toFoam_twistDiagram_eq_iff {V : Series K 2} (hV : IsVertexSeries V)
    (C : Series K 1) (E : Series K 2) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (SKTG.twistDiagram true)) =
        fillSeries K o SKTG.twistFrame E ↔
      V * E = crossingSeries K true * placeSeries K ![1, 0] (by decide) V := by
  have h1 : V * vertexSeries K V false true true = 1 := by
    rw [vertexSeries, if_neg Bool.false_ne_true,
      show (![true, true] : Fin 2 → Bool) = fun _ => true by decide]
    exact hV.unitary
  have hu := GradedCompletion.isUnit_of_component_zero_eq_one _ hV.component_zero
  rw [value_toFoam_twistDiagram, (fillSeries_twistFrame_injective o).eq_iff, ← hu.mul_right_inj,
    ← mul_assoc, ← mul_assoc, h1, one_mul]
  simp only [if_true]
  rw [(placeSeries_congr (f := ![(0 : Fin 2), 1]) (by decide) (by decide) _).trans
    (placeSeries_id (fun _ _ h => h) _), eq_comm]

/-- When the twist equation holds, the other twisted bubble has the inverse value. -/
theorem value_toFoam_twistDiagram_mirror {V : Series K 2} (hV : IsVertexSeries V)
    (C : Series K 1) {E E' : Series K 2} (hE : placeSeries K ![1, 0] (by decide) E = E)
    (hEE' : E * E' = 1)
    (h : V * E = crossingSeries K true * placeSeries K ![1, 0] (by decide) V) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (SKTG.twistDiagram false)) =
      fillSeries K o SKTG.twistFrame E' := by
  rw [value_toFoam_twistDiagram]
  refine congrArg _ ?_
  set W := vertexSeries K V false true true with hW
  have h1 : V * W = 1 := by
    rw [hW, vertexSeries, if_neg Bool.false_ne_true,
      show (![true, true] : Fin 2 → Bool) = fun _ => true by decide]
    exact hV.unitary
  have h2 : W * V = 1 := by
    obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one _ hV.component_zero
    rw [← hu] at h1 ⊢
    rw [Units.eq_inv_of_mul_eq_one_left h1, Units.inv_mul]
  have hsw : ∀ X : Series K 2, placeSeries K ![1, 0] (by decide)
      (placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) X) = X := fun X => by
    rw [placeSeries_placeSeries]
    exact (placeSeries_congr _ (by decide) X).trans (placeSeries_id (fun _ _ h => h) X)
  have hsw' := congrArg (placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide)) h
  rw [map_mul, map_mul, hsw, hE] at hsw'
  -- `V²¹ E = R²¹ V`
  have hR : placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) (crossingSeries K false) *
      placeSeries K ![1, 0] (by decide) (crossingSeries K true) = 1 := by
    rw [← map_mul, show crossingSeries K true = crossingSeries K (!false) from rfl,
      crossing_mul_crossing_not, map_one]
  have key : placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) (crossingSeries K false) *
      placeSeries K ![1, 0] (by decide) V * E = V := by
    rw [mul_assoc, hsw', ← mul_assoc, hR, one_mul]
  simp only [Bool.false_eq_true, if_false]
  calc W * placeSeries K ![1, 0] (by decide) (crossingSeries K false) *
        placeSeries K ![1, 0] (by decide) V
      = W * (placeSeries K ![1, 0] (by decide) (crossingSeries K false) *
          placeSeries K ![1, 0] (by decide) V * (E * E')) := by rw [hEE', mul_one, mul_assoc]
    _ = W * (V * E') := by rw [← mul_assoc _ E E', key]
    _ = E' := by rw [← mul_assoc, h2, one_mul]

end ArrowSpace

end WFoamB
