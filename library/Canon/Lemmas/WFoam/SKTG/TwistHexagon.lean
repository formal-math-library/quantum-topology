import Canon.Lemmas.WFoam.SKTG.TwistComposite

/-!
# The hexagon equation of the series on the twisted bubbles

The right associator, a twisted bubble and the right associator again, joined, are the same graph
as two twisted bubbles inserted in the right associator and unzipped, with two bubbles to match
the vertices. Drawn in frames the two sides give the two sides of the hexagon.

## Main results

* `WFoamB.SKTG.hexagon`.
-/

namespace WFoamB

open Diagram StrandDiagram
open IsFoamOf (toFoam)
open GradedCompletion (component)
open ArrowAlgebra (Series placeSeries cableSeries tensorSeries rewordSeries)

namespace SKTG

/-- An over passage of the crossing `c` if `b`, an under passage otherwise. -/
def overIf (b : Bool) (c : ℕ) : Mark :=
  if b then Mark.over c else Mark.under c

/-- The graph of both sides of the hexagon. -/
def hexagonDiagram (up : Bool) : Diagram Bool :=
  Diagram.mk 2 [false, false, true, true] 0
     [(End.leg 0 1, [overIf (!up) 0], End.leg 2 1), (End.leg 1 1, [overIf (!up) 1], End.leg 3 1),
      (End.leg 1 2, [overIf up 1, overIf up 0], End.leg 2 2), (End.leg 3 0, [], End.tangle 1),
      (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 2 0, [], End.leg 3 2)] [] [up, up]

theorem isChordFrame_of {F : Diagram Unit} {n : ℕ}
    (h : F.strandEnds.Perm F.skeletonEnds ∧ F.chords.length = n ∧
      (F.marks.filter fun x => x ≠ Mark.wen).Perm ((List.range n).map Mark.over) ∧
        F.caps = 0 ∧ Mark.wen ∉ F.marks ∧ (F.ends = 1 ∨ F.ends = 2)) :
    ChordSpace.IsChordFrame F n :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

/-- The side of the hexagon with two associators. -/
theorem exists_isDrawn_hexagonLeft (hZ : IsHomomorphicExpansionU K Z) {P : Series K 3}
    (hP : IsDrawn Z associatorDiagram wordFrame P) (up : Bool) {E : Series K 2}
    (hE : IsDrawn Z (twistDiagram up) (middleFrame 2 1) E) :
    ∃ F : Diagram Unit, ChordSpace.IsChordFrame F (3 + 3 + 3) ∧ (toFoam F).IsFrame (3 + 3 + 3) ∧
      Diagram.Same (toFoam F) (hexagonFrame.regroup
        (![[0, 3, 8], [1, 4, 6], [2, 5, 7]] : Fin 3 → List (Fin (3 + 3 + 3)))) ∧
      IsDrawn Z (hexagonDiagram up) F
        (tensorSeries (tensorSeries P (cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E)) P) := by
  have hA := isDiagram_associatorDiagram
  have hT := isDiagram_twistDiagram up
  have hFA := isChordFrame_wordFrame
  have hFT := ChordSpace.isChordFrame_middleFrame (x := 2) (y := 1) (Or.inr ⟨rfl, rfl⟩)
  have l₁ := hP.insert hZ hE (End.tangle 1)
    (c := Diagram.mk 2 [false, false, true, true, false, true] 0
         [(End.leg 5 0, [], End.tangle 1), (End.leg 3 0, [], End.leg 4 0),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [], End.leg 2 2), (End.leg 1 2, [], End.leg 3 1),
          (End.leg 1 1, [], End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
          (End.leg 4 1, [overIf (!up) 0], End.leg 5 1),
          (End.leg 4 2, [overIf up 0], End.leg 5 2)] [] [up])
    (F := Diagram.mk 2 [false, false, true, true, false, true] 0
         [(End.leg 5 0, [], End.tangle 1), (End.leg 3 0, [], End.leg 4 0),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [Mark.over 2], End.leg 2 2), (End.leg 1 2, [Mark.over 0], End.leg 3 1),
          (End.leg 1 1, [Mark.over 1], End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
          (End.leg 4 1, [Mark.over 4], End.leg 5 1),
          (End.leg 4 2, [Mark.over 3], End.leg 5 2)] [] (List.replicate 5 ()))
    hA hT
    (show (_ : Prop) ∧ _ from ⟨by cases up <;> decide +kernel, by cases up <;> decide +kernel⟩)
    (by cases up <;> decide +kernel) hFA hFT (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have l₂ := l₁.unzip hZ (v := 3) (v' := 4)
    (c := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 2 0, [overIf (!up) 0], End.leg 3 1),
          (End.leg 1 2, [overIf up 0], End.leg 3 2), (End.leg 3 0, [], End.tangle 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [], End.leg 2 2), (End.leg 1 1, [], End.leg 2 1)] [] [up])
    (G := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 2 0, [Mark.over 4], End.leg 3 1),
          (End.leg 1 2, [Mark.over 0, Mark.over 3], End.leg 3 2),
          (End.leg 3 0, [], End.tangle 1), (End.tangle 0, [], End.leg 0 0),
          (End.leg 0 2, [], End.leg 1 0), (End.leg 0 1, [Mark.over 2], End.leg 2 2),
          (End.leg 1 1, [Mark.over 1], End.leg 2 1)] [] (List.replicate 5 ()))
    (w := []) (f := fun i => i) (by cases up <;> decide +kernel)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (fun i => i) (fun i => i) (by simp [eq_comm]) (by simp) (fun _ _ => rfl)
    (by decide +kernel)
  rw [ArrowAlgebra.cableSeries_id] at l₂
  have l₃ := l₂.insert hZ hP (End.tangle 1)
    (c := Diagram.mk 2 [false, false, true, true, false, false, true, true] 0
         [(End.leg 7 0, [], End.tangle 1), (End.leg 3 0, [], End.leg 4 0),
          (End.leg 2 0, [overIf (!up) 0], End.leg 3 1),
          (End.leg 1 2, [overIf up 0], End.leg 3 2), (End.tangle 0, [], End.leg 0 0),
          (End.leg 0 2, [], End.leg 1 0), (End.leg 0 1, [], End.leg 2 2),
          (End.leg 1 1, [], End.leg 2 1), (End.leg 4 2, [], End.leg 5 0),
          (End.leg 4 1, [], End.leg 6 2), (End.leg 5 2, [], End.leg 7 1),
          (End.leg 5 1, [], End.leg 6 1), (End.leg 6 0, [], End.leg 7 2)] [] [up])
    (F := Diagram.mk 2 [false, false, true, true, false, false, true, true] 0
         [(End.leg 7 0, [], End.tangle 1), (End.leg 3 0, [], End.leg 4 0),
          (End.leg 2 0, [Mark.over 4], End.leg 3 1),
          (End.leg 1 2, [Mark.over 0, Mark.over 3], End.leg 3 2),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [Mark.over 2], End.leg 2 2), (End.leg 1 1, [Mark.over 1], End.leg 2 1),
          (End.leg 4 2, [], End.leg 5 0), (End.leg 4 1, [Mark.over 7], End.leg 6 2),
          (End.leg 5 2, [Mark.over 5], End.leg 7 1), (End.leg 5 1, [Mark.over 6], End.leg 6 1),
          (End.leg 6 0, [], End.leg 7 2)] [] (List.replicate 8 ()))
    (by cases up <;> decide +kernel) hA
    (show (_ : Prop) ∧ _ from ⟨by cases up <;> decide +kernel, by cases up <;> decide +kernel⟩)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) hFA
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have l₄ := l₃.unzip hZ (v := 3) (v' := 4)
    (c := Diagram.mk 2 [false, false, true, false, true, true] 0
         [(End.leg 1 2, [overIf up 0], End.leg 4 2),
          (End.leg 2 0, [overIf (!up) 0], End.leg 3 0), (End.leg 5 0, [], End.tangle 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [], End.leg 2 2), (End.leg 1 1, [], End.leg 2 1),
          (End.leg 3 2, [], End.leg 5 1), (End.leg 3 1, [], End.leg 4 1),
          (End.leg 4 0, [], End.leg 5 2)] [] [up])
    (G := Diagram.mk 2 [false, false, true, false, true, true] 0
         [(End.leg 1 2, [Mark.over 0, Mark.over 3, Mark.over 7], End.leg 4 2),
          (End.leg 2 0, [Mark.over 4], End.leg 3 0), (End.leg 5 0, [], End.tangle 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [Mark.over 2], End.leg 2 2), (End.leg 1 1, [Mark.over 1], End.leg 2 1),
          (End.leg 3 2, [Mark.over 5], End.leg 5 1), (End.leg 3 1, [Mark.over 6], End.leg 4 1),
          (End.leg 4 0, [], End.leg 5 2)] [] (List.replicate 8 ()))
    (w := []) (f := fun i => i) (by cases up <;> decide +kernel)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (fun i => i) (fun i => i) (by simp [eq_comm]) (by simp) (fun _ _ => rfl)
    (by decide +kernel)
  have l₅ := l₄.unzip hZ (v := 2) (v' := 3)
    (c := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 0 1, [overIf (!up) 0], End.leg 2 1),
          (End.leg 1 1, [overIf (!up) 1], End.leg 3 1),
          (End.leg 1 2, [overIf up 1, overIf up 0], End.leg 2 2),
          (End.leg 3 0, [], End.tangle 1), (End.tangle 0, [], End.leg 0 0),
          (End.leg 0 2, [], End.leg 1 0), (End.leg 2 0, [], End.leg 3 2)] [] [up, up])
    (G := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 0 1, [Mark.over 2, Mark.over 5, Mark.over 7], End.leg 2 1),
          (End.leg 1 1, [Mark.over 1, Mark.over 4, Mark.over 6], End.leg 3 1),
          (End.leg 1 2, [Mark.over 0, Mark.over 3, Mark.over 8], End.leg 2 2),
          (End.leg 3 0, [], End.tangle 1), (End.tangle 0, [], End.leg 0 0),
          (End.leg 0 2, [], End.leg 1 0), (End.leg 2 0, [], End.leg 3 2)] [] (List.replicate 9 ()))
    (w := [Mark.over 4])
    (f := Fin.addCases
      (fun i : Fin (3 + 3) => Fin.castAdd 3 (Fin.addCases (fun i : Fin 3 => Fin.castAdd 2 i)
        (fun i : Fin 3 => Fin.natAdd 3 ((![0, 1, 1] : Fin 3 → Fin 2) i)) i))
      (fun i : Fin 3 => Fin.natAdd (3 + 2) i))
    (by cases up <;> decide +kernel) (by cases up <;> decide +kernel)
    (isChordFrame_of (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (![0, 1, 2, 3, 4, 6, 7, 8] : Fin (3 + 2 + 3) → Fin (3 + 3 + 3))
    (![0, 1, 2, 3, 5, 6, 7, 8] : Fin (3 + 2 + 3) → Fin (3 + 3 + 3))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [ArrowAlgebra.cableSeries_id] at l₅
  rw [ArrowAlgebra.cableSeries_tensorSeries _ (fun i : Fin 3 => i),
    ArrowAlgebra.cableSeries_tensorSeries (fun i : Fin 3 => i) _,
    ArrowAlgebra.cableSeries_id] at l₅
  exact ⟨_, isChordFrame_of (by decide +kernel),
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, l₅.congr rfl⟩

/-- Two twisted bubbles inserted in the associator and unzipped. -/
theorem isDrawn_hexagonRight (hZ : IsHomomorphicExpansionU K Z) {P : Series K 3}
    (hP : IsDrawn Z associatorDiagram wordFrame P) (up : Bool) {E : Series K 2}
    (hE : IsDrawn Z (twistDiagram up) (middleFrame 2 1) E) :
    IsDrawn Z
      (Diagram.mk 2 [false, true, true, false] 0
         [(End.leg 3 2, [overIf up 1, overIf up 0], End.leg 2 2),
          (End.leg 3 1, [overIf (!up) 1], End.leg 1 1), (End.leg 0 2, [], End.leg 3 0),
          (End.leg 0 1, [overIf (!up) 0], End.leg 2 1), (End.leg 2 0, [], End.leg 1 2),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)] [] [up, up])
      (Diagram.mk 2 [false, true, true, false] 0
         [(End.leg 3 2, [Mark.over 5, Mark.over 1, Mark.over 3], End.leg 2 2),
          (End.leg 3 1, [Mark.over 6, Mark.over 0], End.leg 1 1),
          (End.leg 0 2, [], End.leg 3 0),
          (End.leg 0 1, [Mark.over 2, Mark.over 4], End.leg 2 1),
          (End.leg 2 0, [], End.leg 1 2), (End.tangle 0, [], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] (List.replicate 7 ()))
      (tensorSeries (tensorSeries P E) E) := by
  have hA := isDiagram_associatorDiagram
  have hT := isDiagram_twistDiagram up
  have hFA := isChordFrame_wordFrame
  have hFT := ChordSpace.isChordFrame_middleFrame (x := 2) (y := 1) (Or.inr ⟨rfl, rfl⟩)
  have r₁ := hP.insert hZ hE (End.leg 2 0)
    (c := Diagram.mk 2 [false, false, true, true, false, true] 0
         [(End.leg 5 0, [], End.leg 3 2), (End.leg 2 0, [], End.leg 4 0),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [], End.leg 2 2), (End.leg 1 2, [], End.leg 3 1),
          (End.leg 1 1, [], End.leg 2 1), (End.leg 3 0, [], End.tangle 1),
          (End.leg 4 1, [overIf (!up) 0], End.leg 5 1),
          (End.leg 4 2, [overIf up 0], End.leg 5 2)] [] [up])
    (F := Diagram.mk 2 [false, false, true, true, false, true] 0
         [(End.leg 5 0, [], End.leg 3 2), (End.leg 2 0, [], End.leg 4 0),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 0 1, [Mark.over 2], End.leg 2 2), (End.leg 1 2, [Mark.over 0], End.leg 3 1),
          (End.leg 1 1, [Mark.over 1], End.leg 2 1), (End.leg 3 0, [], End.tangle 1),
          (End.leg 4 1, [Mark.over 4], End.leg 5 1),
          (End.leg 4 2, [Mark.over 3], End.leg 5 2)] [] (List.replicate 5 ()))
    hA hT
    (show (_ : Prop) ∧ _ from ⟨by cases up <;> decide +kernel, by cases up <;> decide +kernel⟩)
    (by cases up <;> decide +kernel) hFA hFT (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have r₂ := r₁.unzip hZ (v := 2) (v' := 4)
    (c := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 0 1, [overIf (!up) 0], End.leg 3 1),
          (End.leg 1 1, [overIf up 0], End.leg 3 2), (End.leg 3 0, [], End.leg 2 2),
          (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
          (End.leg 1 2, [], End.leg 2 1), (End.leg 2 0, [], End.tangle 1)] [] [up])
    (G := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 0 1, [Mark.over 2, Mark.over 4], End.leg 3 1),
          (End.leg 1 1, [Mark.over 1, Mark.over 3], End.leg 3 2),
          (End.leg 3 0, [], End.leg 2 2), (End.tangle 0, [], End.leg 0 0),
          (End.leg 0 2, [], End.leg 1 0), (End.leg 1 2, [Mark.over 0], End.leg 2 1),
          (End.leg 2 0, [], End.tangle 1)] [] (List.replicate 5 ()))
    (w := []) (f := fun i => i) (by cases up <;> decide +kernel)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (fun i => i) (fun i => i) (by simp [eq_comm]) (by simp) (fun _ _ => rfl)
    (by decide +kernel)
  rw [ArrowAlgebra.cableSeries_id] at r₂
  have r₃ := r₂.insert hZ hE (End.leg 0 2)
    (c := Diagram.mk 2 [false, false, true, true, false, true] 0
         [(End.leg 5 0, [], End.leg 1 0), (End.leg 0 2, [], End.leg 4 0),
          (End.leg 0 1, [overIf (!up) 0], End.leg 3 1),
          (End.leg 1 1, [overIf up 0], End.leg 3 2), (End.leg 3 0, [], End.leg 2 2),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 2, [], End.leg 2 1),
          (End.leg 2 0, [], End.tangle 1), (End.leg 4 1, [overIf (!up) 1], End.leg 5 1),
          (End.leg 4 2, [overIf up 1], End.leg 5 2)] [] [up, up])
    (F := Diagram.mk 2 [false, false, true, true, false, true] 0
         [(End.leg 5 0, [], End.leg 1 0), (End.leg 0 2, [], End.leg 4 0),
          (End.leg 0 1, [Mark.over 2, Mark.over 4], End.leg 3 1),
          (End.leg 1 1, [Mark.over 1, Mark.over 3], End.leg 3 2),
          (End.leg 3 0, [], End.leg 2 2), (End.tangle 0, [], End.leg 0 0),
          (End.leg 1 2, [Mark.over 0], End.leg 2 1), (End.leg 2 0, [], End.tangle 1),
          (End.leg 4 1, [Mark.over 6], End.leg 5 1),
          (End.leg 4 2, [Mark.over 5], End.leg 5 2)] [] (List.replicate 7 ()))
    (by cases up <;> decide +kernel) hT
    (show (_ : Prop) ∧ _ from ⟨by cases up <;> decide +kernel, by cases up <;> decide +kernel⟩)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) hFT
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have r₄ := r₃.unzip hZ (v := 5) (v' := 1)
    (c := Diagram.mk 2 [false, true, true, false] 0
         [(End.leg 3 2, [overIf up 1, overIf up 0], End.leg 2 2),
          (End.leg 3 1, [overIf (!up) 1], End.leg 1 1), (End.leg 0 2, [], End.leg 3 0),
          (End.leg 0 1, [overIf (!up) 0], End.leg 2 1), (End.leg 2 0, [], End.leg 1 2),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)] [] [up, up])
    (G := Diagram.mk 2 [false, true, true, false] 0
         [(End.leg 3 2, [Mark.over 5, Mark.over 1, Mark.over 3], End.leg 2 2),
          (End.leg 3 1, [Mark.over 6, Mark.over 0], End.leg 1 1),
          (End.leg 0 2, [], End.leg 3 0),
          (End.leg 0 1, [Mark.over 2, Mark.over 4], End.leg 2 1),
          (End.leg 2 0, [], End.leg 1 2), (End.tangle 0, [], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] (List.replicate 7 ()))
    (w := []) (f := fun i => i) (by cases up <;> decide +kernel)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (fun i => i) (fun i => i) (by simp [eq_comm]) (by simp) (fun _ _ => rfl)
    (by decide +kernel)
  rw [ArrowAlgebra.cableSeries_id] at r₄
  exact r₄

/-- The side of the hexagon with two twisted bubbles. -/
theorem exists_isDrawn_hexagonRight (hZ : IsHomomorphicExpansionU K Z) {P : Series K 3}
    (hP : IsDrawn Z associatorDiagram wordFrame P) (up : Bool) {E : Series K 2}
    (hE : IsDrawn Z (twistDiagram up) (middleFrame 2 1) E) :
    ∃ F : Diagram Unit, ChordSpace.IsChordFrame F (3 + 2 + 2 + 2 + 2) ∧
      (toFoam F).IsFrame (3 + 2 + 2 + 2 + 2) ∧
      Diagram.Same ((toFoam F).regroup
          (collect fun i : Fin (3 + 2 + 2) => Fin.castAdd 2 (Fin.castAdd 2 i)))
        (hexagonFrame.regroup (![[5, 1, 3], [6, 0], [2, 4]] : Fin 3 → List (Fin (3 + 2 + 2)))) ∧
      IsDrawn Z (hexagonDiagram up) F
        (placeSeries K (fun i : Fin (3 + 2 + 2) => Fin.castAdd 2 (Fin.castAdd 2 i))
          (fun _ _ h => Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h))
          (tensorSeries (tensorSeries P E) E)) := by
  have hFA := isChordFrame_wordFrame
  have hFT := ChordSpace.isChordFrame_middleFrame (x := 2) (y := 1) (Or.inr ⟨rfl, rfl⟩)
  have hB := isDiagram_bubbleDiagram
  have hFB := ChordSpace.isChordFrame_middleFrame (x := 1) (y := 2) (Or.inl ⟨rfl, rfl⟩)
  have hB₁ := isDrawn_bubbleDiagram hZ
  have r₄ := isDrawn_hexagonRight hZ hP up hE
  have r₅ := r₄.insert hZ hB₁ (End.leg 2 0)
    (c := Diagram.mk 2 [false, true, true, false, false, true] 0
         [(End.leg 5 0, [], End.leg 1 2), (End.leg 2 0, [], End.leg 4 0),
          (End.leg 3 2, [overIf up 1, overIf up 0], End.leg 2 2),
          (End.leg 3 1, [overIf (!up) 1], End.leg 1 1), (End.leg 0 2, [], End.leg 3 0),
          (End.leg 0 1, [overIf (!up) 0], End.leg 2 1), (End.tangle 0, [], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1), (End.leg 4 2, [], End.leg 5 1),
          (End.leg 4 1, [], End.leg 5 2)] [] [up, up])
    (F := Diagram.mk 2 [false, true, true, false, false, true] 0
         [(End.leg 5 0, [], End.leg 1 2), (End.leg 2 0, [], End.leg 4 0),
          (End.leg 3 2, [Mark.over 5, Mark.over 1, Mark.over 3], End.leg 2 2),
          (End.leg 3 1, [Mark.over 6, Mark.over 0], End.leg 1 1),
          (End.leg 0 2, [], End.leg 3 0),
          (End.leg 0 1, [Mark.over 2, Mark.over 4], End.leg 2 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1),
          (End.leg 4 1, [Mark.over 8], End.leg 5 2),
          (End.leg 4 2, [Mark.over 7], End.leg 5 1)] [] (List.replicate 9 ()))
    (by cases up <;> decide +kernel) hB
    (show (_ : Prop) ∧ _ from ⟨by cases up <;> decide +kernel, by cases up <;> decide +kernel⟩)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) hFB
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have r₆ := r₅.unzip hZ (v := 2) (v' := 4)
    (c := Diagram.mk 2 [false, true, false, true] 0
         [(End.leg 2 2, [overIf up 1, overIf up 0], End.leg 3 2),
          (End.leg 0 1, [overIf (!up) 0], End.leg 3 1), (End.leg 3 0, [], End.leg 1 2),
          (End.leg 2 1, [overIf (!up) 1], End.leg 1 1), (End.leg 0 2, [], End.leg 2 0),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)] [] [up, up])
    (G := Diagram.mk 2 [false, true, false, true] 0
         [(End.leg 2 2, [Mark.over 5, Mark.over 1, Mark.over 3, Mark.over 8], End.leg 3 2),
          (End.leg 0 1, [Mark.over 2, Mark.over 4, Mark.over 7], End.leg 3 1),
          (End.leg 3 0, [], End.leg 1 2),
          (End.leg 2 1, [Mark.over 6, Mark.over 0], End.leg 1 1),
          (End.leg 0 2, [], End.leg 2 0), (End.tangle 0, [], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] (List.replicate 9 ()))
    (w := []) (f := fun i => i) (by cases up <;> decide +kernel)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (fun i => i) (fun i => i) (by simp [eq_comm]) (by simp) (fun _ _ => rfl)
    (by decide +kernel)
  have r₇ := r₆.insert hZ hB₁ (End.tangle 1)
    (c := Diagram.mk 2 [false, true, false, true, false, true] 0
         [(End.leg 5 0, [], End.tangle 1), (End.leg 1 0, [], End.leg 4 0),
          (End.leg 2 2, [overIf up 1, overIf up 0], End.leg 3 2),
          (End.leg 0 1, [overIf (!up) 0], End.leg 3 1), (End.leg 3 0, [], End.leg 1 2),
          (End.leg 2 1, [overIf (!up) 1], End.leg 1 1), (End.leg 0 2, [], End.leg 2 0),
          (End.tangle 0, [], End.leg 0 0), (End.leg 4 2, [], End.leg 5 1),
          (End.leg 4 1, [], End.leg 5 2)] [] [up, up])
    (F := Diagram.mk 2 [false, true, false, true, false, true] 0
         [(End.leg 5 0, [], End.tangle 1), (End.leg 1 0, [], End.leg 4 0),
          (End.leg 2 2, [Mark.over 5, Mark.over 1, Mark.over 3, Mark.over 8], End.leg 3 2),
          (End.leg 0 1, [Mark.over 2, Mark.over 4, Mark.over 7], End.leg 3 1),
          (End.leg 3 0, [], End.leg 1 2),
          (End.leg 2 1, [Mark.over 6, Mark.over 0], End.leg 1 1),
          (End.leg 0 2, [], End.leg 2 0), (End.tangle 0, [], End.leg 0 0),
          (End.leg 4 1, [Mark.over 10], End.leg 5 2),
          (End.leg 4 2, [Mark.over 9], End.leg 5 1)] [] (List.replicate 11 ()))
    (by cases up <;> decide +kernel) hB
    (show (_ : Prop) ∧ _ from ⟨by cases up <;> decide +kernel, by cases up <;> decide +kernel⟩)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) hFB
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have r₈ := r₇.unzip hZ (v := 1) (v' := 4)
    (c := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 2 0, [], End.leg 3 2), (End.leg 1 1, [overIf (!up) 1], End.leg 3 1),
          (End.leg 3 0, [], End.tangle 1),
          (End.leg 1 2, [overIf up 1, overIf up 0], End.leg 2 2),
          (End.leg 0 1, [overIf (!up) 0], End.leg 2 1), (End.leg 0 2, [], End.leg 1 0),
          (End.tangle 0, [], End.leg 0 0)] [] [up, up])
    (G := Diagram.mk 2 [false, false, true, true] 0
         [(End.leg 2 0, [Mark.over 10], End.leg 3 2),
          (End.leg 1 1, [Mark.over 6, Mark.over 0, Mark.over 9], End.leg 3 1),
          (End.leg 3 0, [], End.tangle 1),
          (End.leg 1 2, [Mark.over 5, Mark.over 1, Mark.over 3, Mark.over 8], End.leg 2 2),
          (End.leg 0 1, [Mark.over 2, Mark.over 4, Mark.over 7], End.leg 2 1),
          (End.leg 0 2, [], End.leg 1 0),
          (End.tangle 0, [], End.leg 0 0)] [] (List.replicate 11 ()))
    (w := []) (f := fun i => i) (by cases up <;> decide +kernel)
    (by cases up <;> decide +kernel) (isChordFrame_of (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (fun i => i) (fun i => i) (by simp [eq_comm]) (by simp) (fun _ _ => rfl)
    (by decide +kernel)
  simp only [ArrowAlgebra.cableSeries_id, tensorSeries_one,
    ArrowAlgebra.placeSeries_placeSeries] at r₈
  exact ⟨_, isChordFrame_of (by decide +kernel),
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, r₈.congr
      (Quot.sound (Relation.EqvGen.rel _ _ (by cases up <;> decide +kernel)))⟩

omit [CharZero K] in
/-- The side by side union of a series and twice one, in another order. -/
theorem tensorSeries_swap (P : Series K 3) (E : Series K 2) :
    tensorSeries (tensorSeries P E) E =
      placeSeries K (![5, 6, 0, 1, 2, 3, 4] : Fin (2 + 3 + 2) → Fin (3 + 2 + 2)) (by decide)
        (tensorSeries (tensorSeries E P) E) := by
  have h₁ : ∀ i : Fin 2, ∀ j : Fin 3, Fin.castAdd 2 (Fin.castAdd 2 j) ≠ Fin.natAdd (3 + 2) i := by
    decide
  have h₂ : ∀ i j : Fin 2, Fin.castAdd 2 (Fin.natAdd 3 j) ≠ Fin.natAdd (3 + 2) i := by decide
  simp only [tensorSeries, map_mul, ArrowAlgebra.placeSeries_placeSeries]
  rw [ArrowAlgebra.placeSeries_congr
      (f := (![5, 6, 0, 1, 2, 3, 4] : Fin (2 + 3 + 2) → Fin (3 + 2 + 2)) ∘
        Fin.castAdd 2 ∘ Fin.castAdd 3)
      (f' := fun i : Fin 2 => Fin.natAdd (3 + 2) i) _ (funext (by decide)) E,
    ArrowAlgebra.placeSeries_congr
      (f := (![5, 6, 0, 1, 2, 3, 4] : Fin (2 + 3 + 2) → Fin (3 + 2 + 2)) ∘
        Fin.castAdd 2 ∘ Fin.natAdd 2)
      (f' := fun i : Fin 3 => Fin.castAdd 2 (Fin.castAdd 2 i)) _ (funext (by decide)) P,
    ArrowAlgebra.placeSeries_congr
      (f := (![5, 6, 0, 1, 2, 3, 4] : Fin (2 + 3 + 2) → Fin (3 + 2 + 2)) ∘ Fin.natAdd (2 + 3))
      (f' := fun i : Fin 2 => Fin.castAdd 2 (Fin.natAdd 3 i)) _ (funext (by decide)) E]
  exact ((ArrowAlgebra.commute_placeSeries _ _ _ _ (fun i j => h₁ j i) _ _).mul_left
    (ArrowAlgebra.commute_placeSeries _ _ _ _ (fun i j => h₂ j i) _ _)).eq.trans
      (mul_assoc _ _ _).symm

/-- **The hexagon equation** of the series on a twisted bubble. -/
theorem hexagon (hZ : IsHomomorphicExpansionU K Z) {P : Series K 3}
    (hP : IsDrawn Z associatorDiagram wordFrame P) (up : Bool) {E : Series K 2}
    (hE : IsDrawn Z (twistDiagram up) (middleFrame 2 1) E) :
    P * cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E *
        placeSeries K (![1, 2, 0] : Fin 3 → Fin 3) (by decide) P =
      placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) E *
          placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P *
        placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) E := by
  obtain ⟨F, hF, hF', sF, dF⟩ := exists_isDrawn_hexagonLeft hZ hP up hE
  obtain ⟨G, hG, hG', sG, dG⟩ := exists_isDrawn_hexagonRight hZ hP up hE
  have e := dF.fillSeries_eq dG (by cases up <;> decide +kernel) hF hF' hG hG'
  have hj : IsRewiring (collect fun i : Fin (3 + 2 + 2) => Fin.castAdd 2 (Fin.castAdd 2 i) :
      Fin (3 + 2 + 2 + 2 + 2) → List (Fin (3 + 2 + 2))) :=
    isRewiring_collect _
  replace e := (e.trans (congrArg _ (ArrowAlgebra.placeSeries_eq_rewordSeries _ _ _))).trans
    (ArrowSpace.fillSeries_regroup K true hG' hj _).symm
  have hgL : IsRewiring (![[0, 3, 8], [1, 4, 6], [2, 5, 7]] : Fin 3 → List (Fin (3 + 3 + 3))) := by
    unfold IsRewiring; decide
  have hgR : IsRewiring (![[5, 1, 3], [6, 0], [2, 4]] : Fin 3 → List (Fin (3 + 2 + 2))) := by
    unfold IsRewiring; decide
  have hgR' : IsRewiring (![[0, 3, 5], [1, 2], [4, 6]] : Fin 3 → List (Fin (2 + 3 + 2))) := by
    unfold IsRewiring; decide
  have kL : rewordSeries K _ hgL
      (tensorSeries (tensorSeries P (cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E)) P) =
      placeSeries K (fun i : Fin 3 => i) (fun _ _ h => h) P *
          placeSeries K (fun i : Fin 3 => i) (fun _ _ h => h)
            (cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E) *
        placeSeries K (![1, 2, 0] : Fin 3 → Fin 3) (by decide) P := by
    rw [← ArrowAlgebra.rewordSeries_tensor_two (fun i : Fin 3 => i) (fun _ _ h => h)
        (fun i : Fin 3 => i) (fun _ _ h => h) (g := ![[0, 3], [1, 4], [2, 5]])
        (by unfold IsRewiring; decide) (by decide),
      ArrowAlgebra.placeSeries_eq_rewordSeries (![1, 2, 0] : Fin 3 → Fin 3),
      ArrowAlgebra.rewordSeries_mul_rewordSeries _ _ hgL (by decide)]
  have hg' : ∀ {g : Fin 3 → List (Fin (2 + 3 + 2))} (hg : IsRewiring g)
      (_ : g = ![[0, 3, 5], [1, 2], [4, 6]]) (X : Series K (2 + 3 + 2)),
      rewordSeries K g hg X = rewordSeries K _ hgR' X := by
    intro g hg h X
    subst h
    rfl
  have kR : rewordSeries K _ hgR (tensorSeries (tensorSeries P E) E) =
      placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) E *
          placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P *
        placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) E := by
    rw [tensorSeries_swap, ArrowAlgebra.placeSeries_eq_rewordSeries
        (![5, 6, 0, 1, 2, 3, 4] : Fin (2 + 3 + 2) → Fin (3 + 2 + 2)),
      ArrowAlgebra.rewordSeries_rewordSeries,
      hg' _ (funext (by decide)),
      ← ArrowAlgebra.rewordSeries_tensor_two (![0, 1] : Fin 2 → Fin 3) (by decide)
        (![1, 0, 2] : Fin 3 → Fin 3) (by decide) (g := ![[0, 3], [1, 2], [4]])
        (by unfold IsRewiring; decide) (by decide),
      ArrowAlgebra.placeSeries_eq_rewordSeries (![0, 2] : Fin 2 → Fin 3),
      ArrowAlgebra.rewordSeries_mul_rewordSeries _ _ hgR' (by decide)]
  rw [← ArrowAlgebra.placeSeries_id (fun _ _ h => h) (P * cableSeries K _ E), map_mul, ← kL, ← kR]
  refine GradedCompletion.ext fun d => ArrowSpace.fill_hexagonFrame_injective true ?_
  refine ((congrFun (ArrowSpace.fillSeries_regroup K true isFrame_hexagonFrame hgL _) d).symm.trans
    ?_).trans (congrFun (ArrowSpace.fillSeries_regroup K true isFrame_hexagonFrame hgR _) d)
  exact ((ArrowSpace.fill_eq_of_same K true hF' (isFrame_hexagonFrame.regroup hgL) sF
    _).symm.trans (congrFun e d)).trans (ArrowSpace.fill_eq_of_same K true
      (hG'.regroup hj) (isFrame_hexagonFrame.regroup hgR) sG _)

end SKTG

end WFoamB
