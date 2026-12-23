import Canon.Lemmas.WFoam.SKTG.Drawn
import Canon.Lemmas.WFoam.SKTG.OneChordSteps
import Canon.Lemmas.WFoam.SKTG.TwistFill

/-!
# The series on the bubble and the twisted bubbles, joined

Let a homomorphic expansion be drawn on the middle edges of the bubble and of the twisted
bubbles. Two bubbles joined make a bubble, so the series on the bubble is `1`. The two twisted
bubbles joined are isotopic to the bubble, so their series are inverse to each other, one of
them turned over. The frames of the two sides of the hexagon and of the bubble determine the
series in their slots.

## Main definitions

* `WFoamB.SKTG.hexagonFrame`: the frame of the two sides of the hexagon.

## Main results

* `WFoamB.SKTG.isDrawn_bubbleDiagram`, `WFoamB.SKTG.IsDrawn.join_twist`.
* `WFoamB.SKTG.IsDrawn.component_zero`, `WFoamB.SKTG.exists_isDrawn`.
* `WFoamB.ArrowSpace.fill_hexagonFrame_injective`.
-/

namespace WFoamB

open Diagram StrandDiagram StrandsPush
open IsFoamOf (toFoam)
open GradedCompletion (component)
open ArrowAlgebra (Series placeSeries cableSeries tensorSeries rewordSeries)

namespace SKTG

/-- The frame of both sides of the hexagon, read as a foam, with a slot on each middle edge. -/
def hexagonFrame : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [Mark.over 2], End.leg 2 2), (End.leg 1 2, [Mark.over 0], End.leg 2 1),
      (End.leg 1 1, [Mark.over 1], End.leg 3 2), (End.leg 2 0, [], End.leg 3 1),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate 3 ())

theorem isFrame_hexagonFrame : hexagonFrame.IsFrame 3 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

end SKTG

namespace ArrowSpace

/-- The two inner vertices of the sides of the hexagon, with a vertex below the one and above
the other. -/
def hexagonWiring : WiringDiagram
    [[false, false, true, true], [false, false, true], [false, true, true]]
    [false, false, false, true, true, true] :=
  WiringDiagram.ofList [10, 11, 7, 14, 9, 15, 12, 2, 13, 4, 0, 1, 6, 8, 3, 5] 0 (by decide)

/-- The bubble continued by a vertex at each end. -/
def middleBubbleWiring : WiringDiagram [[false, true], [false, false, true], [false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [6, 7, 11, 10, 8, 9, 0, 1, 4, 5, 3, 2] 0 (by decide)

variable {K : Type*} [Field K] (o : Bool)

/-- **An element on the middle edges of the sides of the hexagon is determined by its value.** -/
theorem fill_hexagonFrame_injective :
    Function.Injective (fill K o (n := 3) SKTG.hexagonFrame) := by
  let G₀ : Diagram Unit := Diagram.mk 4 [false, true, true, false] 0
    [(End.tangle 0, [], End.leg 0 0), (End.tangle 1, [Mark.over 2], End.leg 1 2),
      (End.leg 0 2, [Mark.over 0], End.leg 1 1), (End.leg 0 1, [Mark.over 1], End.leg 2 2),
      (End.leg 1 0, [], End.leg 2 1), (End.leg 2 0, [], End.leg 3 0),
      (End.leg 3 1, [], End.tangle 2), (End.leg 3 2, [], End.tangle 3)] []
    (List.replicate 3 ())
  let G₁ : Diagram Unit := Diagram.mk 4 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.tangle 1, [Mark.over 2], End.leg 1 2),
      (End.leg 0 2, [Mark.over 0], End.leg 1 1), (End.leg 0 1, [Mark.over 1], End.tangle 3),
      (End.leg 1 0, [], End.tangle 2)] [] (List.replicate 3 ())
  let H₀ : Diagram Unit := Diagram.mk 6 [true, false] 0
    [(End.tangle 0, [Mark.over 0], End.leg 0 1), (End.tangle 1, [Mark.over 1], End.tangle 4),
      (End.tangle 2, [Mark.over 2], End.leg 0 2), (End.leg 0 0, [], End.leg 1 0),
      (End.leg 1 1, [], End.tangle 3), (End.leg 1 2, [], End.tangle 5)] []
    (List.replicate 3 ())
  have hG₀ : G₀.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hG₁ : G₁.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hH₀ : H₀.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hP : (parallel false 3).frame.IsFrame 3 := (parallel false 3).isFrame_frame (by decide)
  intro x y h
  refine injective_placeMap_strands K o ?_
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  have key : ∀ z, openPair K o hexagonWiring 2 0 (openPair K o outerWiring 4 2
      (fill K o SKTG.hexagonFrame z)) = fill K o (parallel false 3).frame z := fun z => by
    rw [openPair_fill o outerWiring (v' := 0) (w' := 3) (G₀ := G₀) (G := G₁)
        SKTG.isFrame_hexagonFrame
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₁ (by decide +kernel),
      openPair_fill o hexagonWiring (v' := 0) (w' := 1) (G₀ := H₀)
        (G := (parallel false 3).frame) hG₁
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hH₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hP (by decide +kernel)]
  rw [← key, ← key, h]

/-- **An element on the middle edges of the bubble is determined by its value.** -/
theorem fill_toFoam_middleFrame_injective :
    Function.Injective (fill K o (n := 2) (toFoam (SKTG.middleFrame 1 2))) := by
  let G₀ : Diagram Unit := Diagram.mk 4 [true, false] 0
    [(End.tangle 1, [Mark.over 1], End.leg 0 1), (End.tangle 0, [Mark.over 0], End.leg 0 2),
      (End.leg 0 0, [], End.leg 1 0), (End.leg 1 1, [], End.tangle 3),
      (End.leg 1 2, [], End.tangle 2)] [] (List.replicate 2 ())
  have hG₀ : G₀.IsFrame 2 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hP : (parallel false 2).frame.IsFrame 2 := (parallel false 2).isFrame_frame (by decide)
  intro x y h
  refine injective_placeMap_strands K o ?_
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  have key : ∀ z,
      openPair K o middleBubbleWiring 2 0 (fill K o (toFoam (SKTG.middleFrame 1 2)) z) =
      fill K o (parallel false 2).frame z := fun z => by
    rw [openPair_fill o middleBubbleWiring (v' := 0) (w' := 1) (G₀ := G₀)
        (G := (parallel false 2).frame)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hP (by decide +kernel)]
  rw [← key, ← key, h]

end ArrowSpace

namespace SKTG

open IsHomomorphicExpansionU (resolve chords Singular resolution)

/-- Two tangles with two ends joined, and the edge between them unzipped. -/
abbrev joinDiagram (a b : Diagram Bool) : Diagram Bool :=
  gaussUnary (Sum.inr (End.leg 1 0)) (glue (Sum.inl (Sum.inl (End.tangle 1))) a b)

theorem resolve_twistDiagram (up : Bool) (T : Finset ℕ) :
    ∃ b, resolve (twistDiagram up) T = twistDiagram b := by
  by_cases h : 0 ∈ T
  · exact ⟨!up, by cases up <;> simp [resolve, twistDiagram, Diagram.mapMarks, setStrands,
      setLoops, setChords, flipMark, h]⟩
  · exact ⟨up, by cases up <;> simp [resolve, twistDiagram, Diagram.mapMarks, setStrands,
      setLoops, setChords, flipMark, h]⟩

theorem resolve_bubbleDiagram (T : Finset ℕ) :
    resolve (bubbleDiagram : Diagram Bool) T = bubbleDiagram := by
  simp [resolve, bubbleDiagram, Diagram.mapMarks, setStrands, setLoops, setChords]

/-- A diagram with the chosen crossings as double points, from the diagrams that it resolves to. -/
def singularOf {d : Diagram Bool} (hd : IsDiagram d) {k : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.range d.chords.length) (hk : S.card = k)
    (h : ∀ T, IsDiagram (resolve d T) ∧
      ((resolve d T).skeleton : Diagram Unit) = (d.skeleton : Diagram Unit)) :
    Singular k (ofDiagram d hd).1.1 :=
  ⟨(d, S), hd.1, hS, hk, fun T => ⟨(ofDiagram _ (h T).1).2.2.1, by
    change Quot.mk _ ((resolve d T).proper.skeleton : Diagram Unit) =
      Quot.mk _ (d.proper.skeleton : Diagram Unit)
    rw [proper_eq (h T).1.1, proper_eq hd.1, (h T).2]⟩⟩

theorem quot_skeleton_twistDiagram (up : Bool) :
    (ofDiagram _ (isDiagram_twistDiagram up)).1.1 =
      Quot.mk _ ((middleFrame 2 1).skeleton : Diagram Unit) := by
  change Quot.mk _ ((twistDiagram up).proper.skeleton : Diagram Unit) = _
  rw [proper_eq (isDiagram_twistDiagram up).1, skeleton_twistDiagram]

theorem quot_skeleton_bubbleDiagram :
    (ofDiagram _ isDiagram_bubbleDiagram).1.1 =
      Quot.mk _ ((middleFrame 1 2).skeleton : Diagram Unit) := by
  change Quot.mk _ ((bubbleDiagram : Diagram Bool).proper.skeleton : Diagram Unit) = _
  rw [proper_eq isDiagram_bubbleDiagram.1]
  exact Quot.sound ⟨⟨by decide, by decide⟩, by decide⟩

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

omit [CharZero K] in
/-- The term of degree zero of a series on two middle edges. -/
theorem IsDrawn.component_zero (hZ : IsHomomorphicExpansionU K Z) {d : Diagram Bool}
    (hd : IsDiagram d) {x y : Leg} (hxy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) {E : Series K 2}
    (hE : IsDrawn Z d (middleFrame x y) E) (h' : (toFoam (middleFrame x y)).IsFrame 2)
    (hinj : Function.Injective (ArrowSpace.fill K true (n := 2) (toFoam (middleFrame x y))))
    (h : ∀ T, IsDiagram (resolve d T) ∧
      ((resolve d T).skeleton : Diagram Unit) = (d.skeleton : Diagram Unit))
    (hc : ChordSpace.of K (chords d ∅) =
      ChordSpace.of K ((1 : StrandDiagram 2).fillIn (middleFrame x y))) :
    component (ArrowAlgebra.degreePart K 2) 0 E = 1 := by
  have h1 : ChordSpace.sumDirs K (Finsupp.single (1 : StrandDiagram 2) (1 : K)) =
      (1 : ArrowAlgebra K 2) := by
    rw [ChordSpace.sumDirs, Finsupp.linearCombination_single, one_smul,
      show (1 : StrandDiagram 2).degree = 0 by decide, Finset.range_zero, Finset.powerset_empty,
      Finset.sum_singleton, show flipDirs ∅ (1 : StrandDiagram 2) = 1 by decide,
      ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one]
  let g := singularOf hd (k := 0) ∅ (Finset.empty_subset _) Finset.card_empty h
  have hz := extend_resolution hZ (α := (ofDiagram d hd).1) g
  have hr : resolution K 0 (ofDiagram d hd).1.1 g =
      Finsupp.single (ofDiagram d hd).2 (1 : K) := by
    refine (Finset.sum_singleton _ _).trans ?_
    congr 1
    exact Subtype.ext (congrArg (Quot.mk _) (IsHomomorphicExpansionU.resolve_empty d))
  rw [hr] at hz
  simp [AlgStructure.extend] at hz
  refine hinj ((hE.fill_component (ChordSpace.isChordFrame_middleFrame hxy) h'
    (y := (ofDiagram d hd).2) rfl (d := 0) (x := Finsupp.single (1 : StrandDiagram 2) 1)
    (by rw [h1]; exact SetLike.one_mem_graded _) ?_).trans (by rw [h1]))
  rw [hz.trans hc, ChordSpace.fillChord, Finsupp.linearCombination_single, one_smul]

omit [CharZero K] in
/-- A series on the middle edges of a graph, with the form of its term of degree one. -/
theorem exists_isDrawn {d : Diagram Bool} (hd : IsDiagram d) {x y : Leg}
    (hxy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))
    (hs : (ofDiagram d hd).1.1 = Quot.mk _ ((middleFrame x y).skeleton : Diagram Unit)) :
    ∃ E : Series K 2, IsDrawn Z d (middleFrame x y) E ∧
      component (ArrowAlgebra.degreePart K 2) 1 E ∈
        LinearMap.range (ArrowAlgebra.placeHom K ![(0 : Fin 2)] (by decide)).toLinearMap ⊔
          LinearMap.range (ArrowAlgebra.placeHom K ![(1 : Fin 2)] (by decide)).toLinearMap ⊔
            Submodule.span K {ArrowAlgebra.of K (arrow (0 : Fin 2) 1) +
              ArrowAlgebra.of K (arrow (1 : Fin 2) 0)} := by
  obtain ⟨E, hE, h1⟩ := ChordSpace.exists_hasSeries hxy hs (Z _ (ofDiagram d hd).2)
  refine ⟨E, fun α z hz m => ?_, h1⟩
  obtain ⟨c, hc, hc'⟩ := hE m
  exact ⟨c, (coe_apply_eq z (ofDiagram d hd).2 hz m).trans hc, hc'⟩

/-- Two twisted bubbles joined. -/
theorem IsDrawn.join_twist {r t : Bool} {c : Diagram Bool} (hZ : IsHomomorphicExpansionU K Z)
    {X Y E : Series K 2} (hX : IsDrawn Z (twistDiagram r) (middleFrame 2 1) X)
    (hY : IsDrawn Z (twistDiagram t) (middleFrame 2 1) Y) (hE : IsDrawn Z c (middleFrame 1 2) E)
    (hc : (Quot.mk _ c : Class) =
      Quot.mk _ (joinDiagram (twistDiagram r) (twistDiagram t)))
    (hcd : IsDiagram c) :
    E = X * placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) Y := by
  have hG := ChordSpace.isChordFrame_middleFrame (x := 2) (y := 1) (Or.inr ⟨rfl, rfl⟩)
  have h₁ := hX.insert hZ hY (End.tangle 1)
    (c := glue (Sum.inl (Sum.inl (End.tangle 1))) (twistDiagram r) (twistDiagram t))
    (isDiagram_twistDiagram r) (isDiagram_twistDiagram t)
    (show (_ : Prop) ∧ _ from ⟨by cases r <;> decide, by cases t <;> decide⟩)
    (by cases r <;> cases t <;> decide +kernel) hG hG (by decide) (by decide) rfl
  have h₂ := h₁.unzip hZ (v := 1) (v' := 2) (w := [])
    (c := joinDiagram (twistDiagram r) (twistDiagram t))
    (by cases r <;> cases t <;> decide +kernel) (by cases r <;> cases t <;> decide +kernel)
    ⟨⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel,
      by decide +kernel, Or.inr (by decide +kernel)⟩
    (by decide +kernel) (by decide +kernel) (f := fun i => i) (fun i => i) (fun i => i)
    (by simp [eq_comm]) (by simp) (fun _ _ => rfl) rfl
  rw [ArrowAlgebra.cableSeries_id] at h₂
  have e := (h₂.congr hc.symm).fillSeries_eq hE hcd
    ⟨⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel,
      by decide +kernel, Or.inr (by decide +kernel)⟩
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
    (ChordSpace.isChordFrame_middleFrame (Or.inl ⟨rfl, rfl⟩))
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
  have hF : (toFoam (middleFrame 1 2)).IsFrame 2 :=
    ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hg : IsRewiring (![[0, 3], [1, 2]] : Fin 2 → List (Fin (2 + 2))) := by
    unfold IsRewiring; decide
  rw [← ArrowAlgebra.placeSeries_id (fun _ _ h => h) X,
    ← ArrowAlgebra.rewordSeries_tensor_two (fun i => i) (fun _ _ h => h)
      ![1, 0] (by decide) hg (by decide)]
  refine GradedCompletion.ext fun d => ArrowSpace.fill_toFoam_middleFrame_injective true ?_
  refine ((congrFun e d).symm.trans ?_).trans
    (congrFun (ArrowSpace.fillSeries_regroup K true hF hg (tensorSeries X Y)) d)
  exact ArrowSpace.fill_eq_of_same K true
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) _

/-- Two bubbles joined. -/
theorem IsDrawn.join_bubble {c : Diagram Bool} (hZ : IsHomomorphicExpansionU K Z)
    {X Y E : Series K 2} (hX : IsDrawn Z bubbleDiagram (middleFrame 1 2) X)
    (hY : IsDrawn Z bubbleDiagram (middleFrame 1 2) Y) (hE : IsDrawn Z c (middleFrame 1 2) E)
    (hc : (Quot.mk _ c : Class) =
      Quot.mk _ (joinDiagram bubbleDiagram bubbleDiagram))
    (hcd : IsDiagram c) :
    E = X * Y := by
  have hG := ChordSpace.isChordFrame_middleFrame (x := 1) (y := 2) (Or.inl ⟨rfl, rfl⟩)
  have h₁ := hX.insert hZ hY (End.tangle 1)
    (c := glue (Sum.inl (Sum.inl (End.tangle 1))) bubbleDiagram bubbleDiagram)
    isDiagram_bubbleDiagram isDiagram_bubbleDiagram
    (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩)
    (by decide +kernel) hG hG (by decide) (by decide) rfl
  have h₂ := h₁.unzip hZ (v := 1) (v' := 2) (w := [])
    (c := joinDiagram bubbleDiagram bubbleDiagram)
    (by decide +kernel) (by decide +kernel)
    ⟨⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel,
      by decide +kernel, Or.inr (by decide +kernel)⟩
    (by decide +kernel) (by decide +kernel) (f := fun i => i) (fun i => i) (fun i => i)
    (by simp [eq_comm]) (by simp) (fun _ _ => rfl) rfl
  rw [ArrowAlgebra.cableSeries_id] at h₂
  have e := (h₂.congr hc.symm).fillSeries_eq hE hcd
    ⟨⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel,
      by decide +kernel, Or.inr (by decide +kernel)⟩
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
    (ChordSpace.isChordFrame_middleFrame (Or.inl ⟨rfl, rfl⟩))
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
  have hF : (toFoam (middleFrame 1 2)).IsFrame 2 :=
    ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hg : IsRewiring (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 + 2))) := by
    unfold IsRewiring; decide
  rw [← ArrowAlgebra.placeSeries_id (fun _ _ h => h) X,
    ← ArrowAlgebra.placeSeries_id (fun _ _ h => h) Y,
    ← ArrowAlgebra.rewordSeries_tensor_two (fun i => i) (fun _ _ h => h)
      (fun i => i) (fun _ _ h => h) hg (by decide)]
  refine GradedCompletion.ext fun d => ArrowSpace.fill_toFoam_middleFrame_injective true ?_
  refine ((congrFun e d).symm.trans ?_).trans
    (congrFun (ArrowSpace.fillSeries_regroup K true hF hg (tensorSeries X Y)) d)
  exact ArrowSpace.fill_eq_of_same K true
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) _

/-- The two twisted bubbles joined are isotopic to the bubble. -/
theorem isotopic_twist_twist :
    Isotopic (bubbleDiagram : Diagram Bool)
      (joinDiagram (twistDiagram true) (twistDiagram false)) :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _
    ((joinDiagram (twistDiagram true) (twistDiagram false)).removeChords
      [0, 1]) _ (Relation.EqvGen.rel _ _ (by decide +kernel))
    (Relation.EqvGen.rel _ _ (by decide +kernel)))

/-- The series of the bubble is `1`. -/
theorem isDrawn_bubbleDiagram (hZ : IsHomomorphicExpansionU K Z) :
    IsDrawn Z bubbleDiagram (middleFrame 1 2) (1 : Series K 2) := by
  obtain ⟨E, hE, -⟩ := exists_isDrawn (Z := Z) isDiagram_bubbleDiagram (Or.inl ⟨rfl, rfl⟩)
    quot_skeleton_bubbleDiagram
  have h0 := hE.component_zero hZ isDiagram_bubbleDiagram (Or.inl ⟨rfl, rfl⟩)
    ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
    (ArrowSpace.fill_toFoam_middleFrame_injective true)
    (fun T => by rw [resolve_bubbleDiagram]; exact ⟨isDiagram_bubbleDiagram, rfl⟩)
    (ChordRel.cls_relisted (by decide +kernel))
  have e := IsDrawn.join_bubble hZ hE hE hE
    (Quot.sound (Relation.EqvGen.rel _ _ (by decide +kernel))) isDiagram_bubbleDiagram
  obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one _ h0
  rw [← hu] at e hE
  rw [show (u : Series K 2) = 1 from u.isUnit.mul_left_cancel (e.symm.trans (mul_one _).symm)] at hE
  exact hE

omit [CharZero K] in
/-- A series beside `1`. -/
theorem tensorSeries_one {p q : ℕ} (X : Series K p) :
    tensorSeries X (1 : Series K q) =
      placeSeries K (Fin.castAdd q) (Fin.castAdd_injective p q) X := by
  rw [tensorSeries, map_one, mul_one]

end SKTG

end WFoamB
