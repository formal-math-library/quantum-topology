import Canon.Lemmas.WFoam.SKTG.StandardValue
import Canon.Lemmas.WFoam.Eval.VertexSlide
import Canon.Lemmas.WFoam.Unique.VertexEquation
import Canon.WFoam.Compatible

/-!
# The value of an expansion on the right associator of foams

The right associator read as a foam has three middle edges, and by VI every series on its edges
is a series on these three strands. For the boxes of an expansion this series is the product
`V'₍₁₂₎₃ V'₁₂ V₂₃ V₁₍₂₃₎` of four cabled and placed copies of the series `V` of the vertex at
which edges merge and `V'` of the vertex at which they split. A series on the three strands is
determined by the element that it gives on the associator, as the four vertices unzip against
further vertices to three strands.

## Main results

* `WFoamB.ArrowSpace.value_toFoam_associatorDiagram`: the value on the right associator.
* `WFoamB.ArrowSpace.fillSeries_associatorFrame_injective`: the three strands determine it.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace StrandsPush StrandDiagram
open IsFoamOf (toFoam)
open SKTG (associatorDiagram)

namespace SKTG

/-- The right associator read as a foam, with slots on its three middle edges, numbered as its
strands. -/
def associatorFrame : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [Mark.over 2], End.leg 2 1), (End.leg 1 2, [Mark.over 0], End.leg 3 2),
      (End.leg 1 1, [Mark.over 1], End.leg 2 2), (End.leg 2 0, [], End.leg 3 1),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate 3 ())

theorem isFrame_associatorFrame : associatorFrame.IsFrame 3 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

/-- The right associator read as a foam, with slots `0, …, 7` at the outer and inner edge of
each of its vertices, without the slot on the edge between the two vertices that split. -/
def associatorSlots : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [Mark.over 1, Mark.over 5], End.leg 2 1),
      (End.leg 1 2, [Mark.over 2, Mark.over 6], End.leg 3 2),
      (End.leg 1 1, [Mark.over 3, Mark.over 4], End.leg 2 2),
      (End.leg 2 0, [Mark.over 7], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] []
    (List.replicate 8 ())

/-- The slots after one slide, without the slot on the edge between the two vertices that
merge. -/
def associatorSlid : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [Mark.over 2, Mark.over 6], End.leg 2 1),
      (End.leg 1 2, [Mark.over 0, Mark.over 3, Mark.over 7], End.leg 3 2),
      (End.leg 1 1, [Mark.over 1, Mark.over 4, Mark.over 5], End.leg 2 2),
      (End.leg 2 0, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] []
    (List.replicate 9 ())

end SKTG

namespace ArrowAlgebra

variable {K : Type*} [Field K]

/-- Four series side by side, joined to three strands as the slots on the edges of the right
associator. -/
theorem rewordSeries_associator (A D : Series K 3) (B C : Series K 2)
    (hg : IsRewiring (![[0, 3, 7], [1, 4, 5, 8], [2, 6, 9]] : Fin 3 → List (Fin (3 + 2 + 2 + 3)))) :
    rewordSeries K _ hg (tensorSeries (tensorSeries (tensorSeries A B) C) D) =
      A * placeSeries K ![0, 1] (by decide) B * placeSeries K ![1, 2] (by decide) C * D := by
  have hid : ∀ X : Series K 3,
      rewordSeries K (collect fun i : Fin 3 => i) (isRewiring_collect _) X = X := fun X =>
    (placeSeries_eq_rewordSeries _ (fun _ _ h => h) X).symm.trans (placeSeries_id _ X)
  conv_rhs =>
    rw [← hid A, ← hid D, placeSeries_eq_rewordSeries ![(0 : Fin 3), 1],
      placeSeries_eq_rewordSeries ![(1 : Fin 3), 2]]
    rw [rewordSeries_mul_rewordSeries _ _
        (G := (![[0, 3], [1, 4], [2]] : Fin 3 → List (Fin (3 + 2))))
        (by unfold IsRewiring; decide) (by decide),
      rewordSeries_mul_rewordSeries _ _
        (G := (![[0, 3], [1, 4, 5], [2, 6]] : Fin 3 → List (Fin (3 + 2 + 2))))
        (by unfold IsRewiring; decide) (by decide),
      rewordSeries_mul_rewordSeries _ _ hg (by decide)]

end ArrowAlgebra

namespace ArrowSpace

variable {K : Type*} [Field K] [CharZero K] (o : Bool)

/-- The boxes of the four vertices of the right associator, each on its two slots. -/
theorem value_toFoam_associatorDiagram_slots (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (associatorDiagram : Diagram Bool)) =
      fillSeries K o
        (insertAt (End.leg 1 0) (Mark.over (0 : Fin (2 + 2 + 2 + 2)).1) SKTG.associatorSlots)
        (tensorSeries (tensorSeries (tensorSeries (vertexSeries K V false true true)
          (vertexSeries K V false true true)) V) V) := by
  let d : Diagram Bool := toFoam associatorDiagram
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃
      Fin (2 + 2 + 2 + 2) :=
    (((Equiv.sumEmpty _ _).trans ((Equiv.emptySum _ _).prodCongr (Equiv.refl _))).trans
      finProdFinEquiv).trans (finCongr rfl)
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      insert (Sum.inl (Sum.inr ⟨0, by decide⟩)) (insert (Sum.inl (Sum.inr ⟨1, by decide⟩))
        (insert (Sum.inl (Sum.inr ⟨2, by decide⟩)) {Sum.inl (Sum.inr ⟨3, by decide⟩)})) := by
    decide
  have hs : ∀ i : Fin d.vertices.length, i.1 < 2 →
      (BoxValues.standard (fun _ => V) C).two d (Sum.inr i) = vertexSeries K V false true true := by
    intro i hi
    have h : d.vertices[i.1] = false ∧ d.isOut (End.leg i.1 1) = false ∧
        d.isOut (End.leg i.1 2) = false := by
      revert i; decide
    change vertexSeries K V _ (!d.isOut _) (!d.isOut _) = _
    rw [h.1, h.2.1, h.2.2]
    rfl
  have hm : ∀ i : Fin d.vertices.length, 2 ≤ i.1 →
      (BoxValues.standard (fun _ => V) C).two d (Sum.inr i) = V := by
    intro i hi
    have h : d.vertices[i.1] = true ∧ d.isOut (End.leg i.1 1) = true ∧
        d.isOut (End.leg i.1 2) = true := by
      revert i; decide
    change vertexSeries K V _ (!d.isOut _) (!d.isOut _) = _
    rw [h.1, h.2.1, h.2.2, vertexSeries, if_pos rfl,
      show (![!true, !true] : Fin 2 → Bool) = fun _ => false by decide, switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) =
      tensorSeries (tensorSeries (tensorSeries (vertexSeries K V false true true)
        (vertexSeries K V false true true)) V) V := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
    simp only [boxTerm, hs ⟨0, by decide⟩ (by decide), hs ⟨1, by decide⟩ (by decide),
      hm ⟨2, by decide⟩ le_rfl, hm ⟨3, by decide⟩ (by decide), tensorSeries, map_mul,
      placeSeries_placeSeries, mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)) <;>
      exact placeSeries_congr _ (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _
  rw [hp]
  rfl

/-- **The value on the right associator**: the product `V'₍₁₂₎₃ V'₁₂ V₂₃ V₁₍₂₃₎` on its three
middle edges. -/
theorem value_toFoam_associatorDiagram (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (toFoam (associatorDiagram : Diagram Bool)) =
      fillSeries K o SKTG.associatorFrame
        (cableSeries K ![0, 0, 1] (vertexSeries K V false true true) *
            placeSeries K ![0, 1] (by decide) (vertexSeries K V false true true) *
          placeSeries K ![1, 2] (by decide) V * cableSeries K ![0, 1, 1] V) := by
  rw [value_toFoam_associatorDiagram_slots,
    fillSeries_vertexSlide K o (m := 9) (f := ![0, 0, 1, 2, 3, 4, 5, 6, 7])
      (c₀ := ![1, 2, 3, 4, 5, 6, 7, 8]) (c₁ := ![0, 2, 3, 4, 5, 6, 7, 8]) (by decide)
      ⟨by unfold HasSkeleton; decide, by decide, by decide⟩ (by decide) (by decide) (by decide),
    show slideSwitch SKTG.associatorSlots 1
        ((![1, 2, 3, 4, 5, 6, 7, 8] : Fin (2 + 2 + 2 + 2) → Fin 9) 0)
        ((![0, 2, 3, 4, 5, 6, 7, 8] : Fin (2 + 2 + 2 + 2) → Fin 9) 0) =
      fun _ => false by decide,
    switchSeries_false,
    show slideFrame SKTG.associatorSlots 1 (![1, 2, 3, 4, 5, 6, 7, 8] : Fin 8 → Fin 9)
        ((![1, 2, 3, 4, 5, 6, 7, 8] : Fin (2 + 2 + 2 + 2) → Fin 9) 0)
        ((![0, 2, 3, 4, 5, 6, 7, 8] : Fin (2 + 2 + 2 + 2) → Fin 9) 0) =
      insertAt (End.leg 2 0) (Mark.over (8 : Fin 9).1) SKTG.associatorSlid by decide +kernel,
    fillSeries_vertexSlide K o (m := 3 + 2 + 2 + 3) (f := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 8])
      (c₀ := ![0, 1, 2, 3, 4, 5, 6, 7, 9]) (c₁ := ![0, 1, 2, 3, 4, 5, 6, 7, 8]) (by decide)
      ⟨by unfold HasSkeleton; decide, by decide, by decide⟩ (by decide) (by decide) (by decide),
    show slideSwitch SKTG.associatorSlid 2
        ((![0, 1, 2, 3, 4, 5, 6, 7, 9] : Fin 9 → Fin (3 + 2 + 2 + 3)) 8)
        ((![0, 1, 2, 3, 4, 5, 6, 7, 8] : Fin 9 → Fin (3 + 2 + 2 + 3)) 8) =
      fun _ => false by decide,
    switchSeries_false, cableSeries_cableSeries]
  have hg : IsRewiring
      (![[0, 3, 7], [1, 4, 5, 8], [2, 6, 9]] : Fin 3 → List (Fin (3 + 2 + 2 + 3))) := by
    unfold IsRewiring; decide
  rw [show slideFrame SKTG.associatorSlid 2
        (![0, 1, 2, 3, 4, 5, 6, 7, 9] : Fin 9 → Fin (3 + 2 + 2 + 3))
        ((![0, 1, 2, 3, 4, 5, 6, 7, 9] : Fin 9 → Fin (3 + 2 + 2 + 3)) 8)
        ((![0, 1, 2, 3, 4, 5, 6, 7, 8] : Fin 9 → Fin (3 + 2 + 2 + 3)) 8) =
      SKTG.associatorFrame.regroup
        (![[0, 3, 7], [1, 4, 5, 8], [2, 6, 9]] : Fin 3 → List (Fin (3 + 2 + 2 + 3)))
      by decide +kernel,
    fillSeries_regroup K o SKTG.isFrame_associatorFrame hg,
    show (![0, 0, 1, 2, 3, 4, 5, 6, 7] : Fin 9 → Fin (2 + 2 + 2 + 2)) ∘
        (![0, 1, 2, 3, 4, 5, 6, 7, 8, 8] : Fin (3 + 2 + 2 + 3) → Fin 9) =
      Fin.addCases (motive := fun _ => Fin (2 + 2 + 2 + 2)) (fun i => Fin.castAdd 2
        (Fin.addCases (motive := fun _ => Fin (2 + 2 + 2)) (fun i => Fin.castAdd 2
          (Fin.addCases (motive := fun _ => Fin (2 + 2))
            (fun i => Fin.castAdd 2 ((![0, 0, 1] : Fin 3 → Fin 2) i))
            (fun i => Fin.natAdd 2 ((fun i : Fin 2 => i) i)) i))
          (fun i => Fin.natAdd (2 + 2) ((fun i : Fin 2 => i) i)) i))
        (fun i => Fin.natAdd (2 + 2 + 2) ((![0, 1, 1] : Fin 3 → Fin 2) i)) by decide,
    cableSeries_tensorSeries, cableSeries_tensorSeries, cableSeries_tensorSeries,
    cableSeries_id, cableSeries_id, rewordSeries_associator]

/-- A merging vertex beside a splitting one. -/
def vertexPair : Diagram Unit :=
  Diagram.juxt (vertexOf true true false false) (vertexOf false false true true)

/-- The right associator continued by a vertex at each end. -/
def outerWiring : WiringDiagram [[false, true], [false, false, true], [false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [6, 7, 10, 11, 8, 9, 0, 1, 4, 5, 2, 3] 0 (by decide)

/-- The two inner vertices of the right associator, with a vertex below the one and above the
other. -/
def innerWiring : WiringDiagram
    [[false, false, true, true], [false, false, true], [false, true, true]]
    [false, false, false, true, true, true] :=
  WiringDiagram.ofList [10, 11, 7, 9, 15, 14, 12, 2, 13, 3, 0, 1, 6, 8, 5, 4] 0 (by decide)

variable (K) in
/-- Two vertices are wired to a diagram and two edges are unzipped. -/
noncomputable def openPair {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (v w : ℕ) : Raw K o →ₗ[K] Raw K o :=
  (aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg w 0))))).comp
    ((aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))).comp
      ((rewire K o W).comp ((juxt K o).flip (of K o vertexPair))))

omit [CharZero K] in
/-- Opening edges without slots keeps the element in the slots. -/
theorem openPair_fill {n : ℕ} {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {v v' w w' : ℕ} {F G₀ G : Diagram Unit} (hF : F.IsFrame n)
    (hW : (Diagram.rewire W (Diagram.juxt F vertexPair)).IsFrame n)
    (hs : (Diagram.rewire W (Diagram.juxt F vertexPair)).strandFrom (End.leg v 0) =
      some (End.leg v 0, [], End.leg v' 0))
    (hu : EdgeUnzippable v v' (Diagram.rewire W (Diagram.juxt F vertexPair)))
    (h₀ : (edgeUnzipWith v v' [] [] ((Diagram.rewire W (Diagram.juxt F vertexPair)).reword
      (fun u => u.flatMap (renameSlots fun i : Fin n => i)) (List.replicate n ()))).IsFrame n)
    (hG₀ : G₀.IsFrame n)
    (e₀ : Same (edgeUnzipWith v v' [] [] ((Diagram.rewire W (Diagram.juxt F vertexPair)).reword
      (fun u => u.flatMap (renameSlots fun i : Fin n => i)) (List.replicate n ()))) G₀)
    (hs₀ : G₀.strandFrom (End.leg w 0) = some (End.leg w 0, [], End.leg w' 0))
    (hu₀ : EdgeUnzippable w w' G₀)
    (h₁ : (edgeUnzipWith w w' [] [] (G₀.reword
      (fun u => u.flatMap (renameSlots fun i : Fin n => i)) (List.replicate n ()))).IsFrame n)
    (hG : G.IsFrame n)
    (e₁ : Same (edgeUnzipWith w w' [] [] (G₀.reword
      (fun u => u.flatMap (renameSlots fun i : Fin n => i)) (List.replicate n ()))) G)
    (x : ArrowAlgebra K n) :
    openPair K o W v w (fill K o F x) = fill K o G x := by
  have hP : vertexPair.IsFrame 0 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have h1 : fill K o vertexPair (1 : ArrowAlgebra K 0) = of K o vertexPair := by
    rw [show (1 : ArrowAlgebra K 0) = ArrowAlgebra.of K (1 : StrandDiagram 0) from
      (map_one (ArrowAlgebra.mk K 0)).symm, fill_of K o hP]
    exact congrArg _ (by decide +kernel)
  have ht : ArrowAlgebra.tensor K x (1 : ArrowAlgebra K 0) = x := by
    change ArrowAlgebra.placeHom K (Fin.castAdd 0) (Fin.castAdd_injective n 0) x *
      ArrowAlgebra.placeHom K (Fin.natAdd n) (Fin.natAdd_injective 0 n) 1 = x
    rw [map_one, mul_one]
    exact ArrowAlgebra.placeHom_id Function.injective_id x
  unfold openPair
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    ← h1, ← fill_juxt K o hF hP, ht, ← fill_rewire K o (isFrame_juxt hF hP),
    aux_unzip_fill K o hW hs hu (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
      (fun i j => by simp) (fun i h => absurd h List.not_mem_nil) (fun i _ => rfl) h₀,
    cable_id]
  simp only [List.flatMap_nil]
  rw [fill_eq_of_same K o h₀ hG₀ e₀,
    aux_unzip_fill K o hG₀ hs₀ hu₀ (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
      (fun i j => by simp) (fun i h => absurd h List.not_mem_nil) (fun i _ => rfl) h₁,
    cable_id]
  simp only [List.flatMap_nil]
  exact fill_eq_of_same K o h₁ hG e₁ x

omit [CharZero K] in
/-- **A series on the middle edges of the right associator is determined by its value.** -/
theorem fill_associatorFrame_injective :
    Function.Injective (fill K o (n := 3) SKTG.associatorFrame) := by
  let G₀ : Diagram Unit := Diagram.mk 4 [false, true, true, false] 0
    [(End.tangle 0, [], End.leg 0 0), (End.tangle 1, [Mark.over 2], End.leg 1 1),
      (End.leg 0 2, [Mark.over 0], End.leg 2 2), (End.leg 0 1, [Mark.over 1], End.leg 1 2),
      (End.leg 1 0, [], End.leg 2 1), (End.leg 2 0, [], End.leg 3 0),
      (End.leg 3 1, [], End.tangle 2), (End.leg 3 2, [], End.tangle 3)] []
    (List.replicate 3 ())
  let G₁ : Diagram Unit := Diagram.mk 4 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.tangle 1, [Mark.over 2], End.leg 1 1),
      (End.leg 0 2, [Mark.over 0], End.tangle 3), (End.leg 0 1, [Mark.over 1], End.leg 1 2),
      (End.leg 1 0, [], End.tangle 2)] [] (List.replicate 3 ())
  let H₀ : Diagram Unit := Diagram.mk 6 [true, false] 0
    [(End.tangle 0, [Mark.over 0], End.tangle 3), (End.tangle 1, [Mark.over 1], End.leg 0 2),
      (End.tangle 2, [Mark.over 2], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
      (End.leg 1 1, [], End.tangle 5), (End.leg 1 2, [], End.tangle 4)] []
    (List.replicate 3 ())
  have hG₀ : G₀.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hG₁ : G₁.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hH₀ : H₀.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hP : (parallel false 3).frame.IsFrame 3 := (parallel false 3).isFrame_frame (by decide)
  intro x y h
  refine injective_placeMap_strands K o ?_
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  have key : ∀ z, openPair K o innerWiring 2 0 (openPair K o outerWiring 4 2
      (fill K o SKTG.associatorFrame z)) = fill K o (parallel false 3).frame z := fun z => by
    rw [openPair_fill o outerWiring (v' := 0) (w' := 3) (G₀ := G₀) (G := G₁)
        SKTG.isFrame_associatorFrame
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₁ (by decide +kernel),
      openPair_fill o innerWiring (v' := 0) (w' := 1) (G₀ := H₀)
        (G := (parallel false 3).frame) hG₁
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hH₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hP (by decide +kernel)]
  rw [← key, ← key, h]

omit [CharZero K] in
/-- The same for series. -/
theorem fillSeries_associatorFrame_injective :
    Function.Injective (fillSeries K o (n := 3) SKTG.associatorFrame) := fun _ _ h =>
  GradedCompletion.ext fun d => fill_associatorFrame_injective o (congrFun h d)

end ArrowSpace

end WFoamB
