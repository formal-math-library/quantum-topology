import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Slides
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Triangle

/-!
# Step maps of third moves

A replacement made by a third move in either configuration carries a homotopy equivalence, as the
complexes of a triangle and of the slid triangle are isomorphic, and what it induces is a map of
the step. The same holds backwards.

## Main results

* `exists_isHomotopyEquivalence_three`, `exists_isHomotopyEquivalence_mirrorThree`: for every
  replacement made by the move;
* `exists_isStepMap_move_three`, `exists_isStepMap_move_mirrorThree`,
  `exists_isStepMap_unmove_three`, `exists_isStepMap_unmove_mirrorThree`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

variable {n : ℕ} {D D' : LinkDiagram}

/-- A replacement whose inside is a triangle and the slid triangle carries an equivalence. -/
theorem exists_isHomotopyEquivalence_of_innerTangle (hn : 0 < n) {L : DiagramMatching D D'}
    {p q w : Bool} {s t u : Fin 4} (hs : IsTriangleShape p q w s t u)
    (I : InnerTangle L (Marking.onInnerEdges (triangleAt p q w s t u hs))
      (Marking.onInnerEdges (slidTriangle p q w s t u hs))) :
    ∃ f, L.IsHomotopyEquivalence n 0 f := by
  have : IsEmpty (Marking.onInnerEdges (triangleAt p q w s t u hs)).MarklessCircle :=
    ⟨fun f => Fin.elim0 f.1⟩
  have : IsEmpty (Marking.onInnerEdges (slidTriangle p q w s t u hs)).MarklessCircle :=
    ⟨fun f => Fin.elim0 f.1⟩
  obtain ⟨hε', H⟩ := IsShiftedComplex.triangleAt_slidTriangle hn p q w s t u hs _ rfl
  obtain ⟨i⟩ := H (Marking.onInnerEdges _) (Marking.onInnerEdges _)
  obtain ⟨f, hf⟩ := I.exists_isHomotopyEquivalence_of_iso rfl hε' i
  exact ⟨f, (show ((3 : ℕ) : ZMod 2) + (3 : ℕ) = 0 by decide) ▸ hf⟩

/-- Every replacement made by a third move in the first configuration carries an equivalence. -/
theorem exists_isHomotopyEquivalence_three (hn : 0 < n) (M : ReidemeisterThreeData D D')
    (L : DiagramMatching D D') (hL : L.IsMove (.three M)) :
    ∃ f, L.IsHomotopyEquivalence n 0 f :=
  have ⟨_, _, _, _, _, _, hs, ⟨I⟩⟩ := exists_innerTangle_three M L hL
  exists_isHomotopyEquivalence_of_innerTangle hn hs I

/-- Every replacement made by a third move in the second configuration carries an equivalence. -/
theorem exists_isHomotopyEquivalence_mirrorThree (hn : 0 < n)
    (M : ReidemeisterThreeData D.mirror D'.mirror) (L : DiagramMatching D D')
    (hL : L.IsMove (.mirrorThree M)) : ∃ f, L.IsHomotopyEquivalence n 0 f :=
  have ⟨_, _, _, _, _, _, hs, ⟨I⟩⟩ := exists_innerTangle_mirrorThree M L hL
  exists_isHomotopyEquivalence_of_innerTangle hn hs I

/-- A third move in the first configuration has a step map. -/
theorem exists_isStepMap_move_three (hn : 0 < n) (M : ReidemeisterThreeData D D') :
    ∃ φ, IsStepMap n (.move (.three M)) φ :=
  have ⟨L, hL⟩ := exists_isMove_three M
  have ⟨_, hf⟩ := exists_isHomotopyEquivalence_three hn M L hL
  (exists_isStepMap_of_isHomotopyEquivalence hL
    (sub_eq_zero.2 (resolutionParity_three M)) hf).1

/-- A third move in the second configuration has a step map. -/
theorem exists_isStepMap_move_mirrorThree (hn : 0 < n)
    (M : ReidemeisterThreeData D.mirror D'.mirror) :
    ∃ φ, IsStepMap n (.move (.mirrorThree M)) φ :=
  have ⟨L, hL⟩ := exists_isMove_mirrorThree M
  have ⟨_, hf⟩ := exists_isHomotopyEquivalence_mirrorThree hn M L hL
  (exists_isStepMap_of_isHomotopyEquivalence hL
    (sub_eq_zero.2 (resolutionParity_mirrorThree M)) hf).1

/-- The inverse of a third move in the first configuration has a step map. -/
theorem exists_isStepMap_unmove_three (hn : 0 < n) (M : ReidemeisterThreeData D D') :
    ∃ φ, IsStepMap n (.unmove (.three M)) φ :=
  have ⟨L, hL⟩ := exists_isMove_three M
  have ⟨_, hf⟩ := exists_isHomotopyEquivalence_three hn M L hL
  (exists_isStepMap_of_isHomotopyEquivalence hL
    (sub_eq_zero.2 (resolutionParity_three M)) hf).2

/-- The inverse of a third move in the second configuration has a step map. -/
theorem exists_isStepMap_unmove_mirrorThree (hn : 0 < n)
    (M : ReidemeisterThreeData D.mirror D'.mirror) :
    ∃ φ, IsStepMap n (.unmove (.mirrorThree M)) φ :=
  have ⟨L, hL⟩ := exists_isMove_mirrorThree M
  have ⟨_, hf⟩ := exists_isHomotopyEquivalence_mirrorThree hn M L hL
  (exists_isStepMap_of_isHomotopyEquivalence hL
    (sub_eq_zero.2 (resolutionParity_mirrorThree M)) hf).2

end Canon.LinkHomology.KhovanovRozansky

end
