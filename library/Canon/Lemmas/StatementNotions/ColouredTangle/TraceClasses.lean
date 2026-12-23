/-
Partial traces of tangle complexes up to homotopy equivalence.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BandBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ClosureComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedClasses
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TraceComposition
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TraceKink

/-!
# Partial traces in the monoid of stacks

Adding straight strands on the right is a homomorphism between the monoids of tangle complexes up
to homotopy equivalence, and the partial trace over the added strands goes back.  A factor without
the added strands leaves the trace on either side, and the trace of the last crossing over the last
strand moves the quantum degree by `1` or `-1`.

## Main definitions

* `StatementNotions.ColouredTangle.pad`: straight strands added on the right.
* `StatementNotions.ColouredTangle.partialTrace`: the partial trace over the last strands.
* `StatementNotions.ColouredTangle.quantumClass`: straight strands moved in the quantum degree.

## Main results

* `StatementNotions.ColouredTangle.partialTrace_pad_mul`,
  `StatementNotions.ColouredTangle.partialTrace_mul_pad`: a factor leaves the trace.
* `StatementNotions.ColouredTangle.partialTrace_letter`: the trace of a crossing.
-/

open BarNatan CategoryTheory
open TemperleyLiebB (Diagram)

noncomputable section

namespace StatementNotions

namespace ColouredTangle

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {N : ℕ} (l : ℕ)

/-- Straight strands added on the right of a tangle. -/
def pad : StackClass R N →* StackClass R (N + l) where
  toFun := Quotient.map (BddTangleComplex.padRight l) fun _ _ => Nonempty.map
    (padRight R N N l).mapMat_.mapHomotopyEquiv
  map_one' := by
    obtain ⟨e⟩ := nonempty_padArcs_id (R := R) (finSumFinEquiv : Fin N ⊕ Fin l ≃ _)
      (isDrawable_padArcs_right N N l) 0
    exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso
      (((padRight R N N l).mapMat_.mapHomologicalComplex _).mapIso (diagramIsoOneSummand _) ≪≫
        mapOneSummandIso _ _ _ ≪≫ oneSummandMapIso 0 e ≪≫ (diagramIsoOneSummand _).symm)⟩
  map_mul' := by
    rintro ⟨X⟩ ⟨Y⟩
    obtain ⟨e⟩ := nonempty_stackComplex_padArcs (R := R) (isDrawable_padArcs_right N N l)
      (isDrawable_padArcs_right N N l) (isDrawable_padArcs_right N N l) (Or.inl rfl) X.2 Y.2
      (X.padRight l).2 (Y.padRight l).2
    exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e.symm⟩

/-- The class of a tangle with straight strands. -/
theorem pad_mk (X : BddTangleComplex R N) :
    pad l (StackClass.mk X) = StackClass.mk (X.padRight l) :=
  rfl

/-- The partial trace over the last `l` strands. -/
def partialTrace : StackClass R (N + l) → StackClass R N :=
  Quotient.map (fun X => ⟨traceComplex X.1, boundedAbove_traceComplex R X.2⟩) fun _ _ =>
    Nonempty.map (traceFunctor N N l R).mapMat_.mapHomotopyEquiv

/-- The trace of the class of a complex. -/
theorem partialTrace_mk (X : BddTangleComplex R (N + l)) : partialTrace l (StackClass.mk X) =
    StackClass.mk ⟨traceComplex X.1, boundedAbove_traceComplex R X.2⟩ :=
  rfl

/-- **A factor above leaves the trace.** -/
theorem partialTrace_pad_mul (x : StackClass R N) (y : StackClass R (N + l)) :
    partialTrace l (pad l x * y) = x * partialTrace l y := by
  obtain ⟨X⟩ := x
  obtain ⟨Y⟩ := y
  obtain ⟨e⟩ := nonempty_traceComplex_stack_top (a := N) (b := N) (c := N) (l := l) (Or.inl rfl)
    X.1 Y.1 (X.padRight l).2 Y.2 X.2 (boundedAbove_traceComplex R Y.2)
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩

/-- **A factor below leaves the trace.** -/
theorem partialTrace_mul_pad (y : StackClass R (N + l)) (x : StackClass R N) :
    partialTrace l (y * pad l x) = partialTrace l y * x := by
  obtain ⟨X⟩ := x
  obtain ⟨Y⟩ := y
  obtain ⟨e⟩ := nonempty_traceComplex_stack_bot (a := N) (b := N) (c := N) (l := l) (Or.inl rfl)
    Y.1 X.1 Y.2 (X.padRight l).2 (boundedAbove_traceComplex R Y.2) X.2
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩

/-- The trace over no strand. -/
theorem partialTrace_zero (x : StackClass R N) : partialTrace 0 x = x := by
  obtain ⟨X⟩ := x
  exact StackClass.mk_eq_mk.2
    ((nonempty_traceComplex_zero (a := N) (b := N) X.1).map HomotopyEquiv.ofIso)

/-- One more strand is traced before the others. -/
theorem partialTrace_succ (x : StackClass R (N + l + 1)) :
    partialTrace (N := N) (l + 1) x = partialTrace l (partialTrace 1 x) := by
  obtain ⟨X⟩ := x
  exact StackClass.mk_eq_mk.2
    ((nonempty_traceComplex_succ (a := N) (b := N) (l := l) X.1).map HomotopyEquiv.ofIso)

/-- No strand is added. -/
theorem pad_zero (x : StackClass R N) : pad 0 x = x := by
  have h := partialTrace_pad_mul 0 x 1
  rwa [mul_one, partialTrace_zero, partialTrace_zero, mul_one] at h

/-- A move in both degrees leaves the trace. -/
theorem partialTrace_shiftClass_mul (d : ℤ) (x : StackClass R (N + l)) :
    partialTrace l (shiftClass R (N + l) d * x) = shiftClass R N d * partialTrace l x := by
  obtain ⟨X⟩ := x
  refine (congrArg (partialTrace l) (mk_shift X d).symm).trans (Eq.trans ?_ (mk_shift _ d))
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (shiftedSquareIso
    (oneHoleShiftIso (traceArcs N N l) (isDrawable_traceArcs N N l) d) d (Or.inl rfl) X.1)⟩

/-- A crossing with straight strands on its right is the crossing of the same places. -/
theorem pad_letter {i : Fin (N - 1)} {j : Fin (N + l - 1)} (h : (i : ℕ) = j) (o : Bool) :
    pad l (StackClass.mk (signedLetter R (i, o))) = StackClass.mk (signedLetter R (j, o)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain rfl : i = j := h
  have key := fun o s {p q : ℤ} (hpq : (ComplexShape.up ℤ).Rel p q) =>
    nonempty_padArcs_signedCrossing (R := R) (finSumFinEquiv : Fin N ⊕ Fin l ≃ _)
      (isDrawable_padArcs_right N N l) (Or.inl rfl) (i := i) (i' := i) (h := by omega)
      (h' := by omega) rfl rfl o s hpq
  cases o
  · exact StackClass.mk_eq_mk.2 ((key false 0 (by simp)).map HomotopyEquiv.ofIso)
  · exact StackClass.mk_eq_mk.2 ((key true (-1) (by simp)).map HomotopyEquiv.ofIso)

section Quantum

variable (R N) in
/-- The class of straight strands moved by `d` in the quantum degree. -/
def quantumClass (d : ℤ) : StackClass R N :=
  StackClass.mk ⟨oneSummand _ 0 (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) d),
    boundedAbove_oneSummand 0 _⟩

/-- A complex moved by `d` in the quantum degree. -/
def quantumShift (X : BddTangleComplex R N) (d : ℤ) : BddTangleComplex R N :=
  ⟨((ShiftedDotted.shiftBy R (N + N) d).mapMat_.mapHomologicalComplex _).obj X.1,
    boundedAbove_mapMat _ X.2⟩

/-- The class of a complex moved in the quantum degree. -/
theorem mk_quantumShift (X : BddTangleComplex R N) (d : ℤ) :
    StackClass.mk (quantumShift X d) = quantumClass R N d * StackClass.mk X := by
  obtain ⟨e⟩ := nonempty_stackComplex_shiftedId_top (R := R) (Or.inl rfl) d X.2
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e.symm⟩

/-- **Straight strands moved in the quantum degree are central.** -/
theorem quantumClass_commute (d : ℤ) (x : StackClass R N) : Commute (quantumClass R N d) x := by
  obtain ⟨X⟩ := x
  have h : StackClass.mk (quantumShift BddTangleComplex.id d) = quantumClass R N d := by
    rw [mk_quantumShift, StackClass.mk_id, mul_one]
  obtain ⟨e⟩ := nonempty_stackComplex_shiftBy_bot (R := R) (Or.inl rfl) d X.2
    (BddTangleComplex.id (R := R) (N := N)).2 (quantumShift BddTangleComplex.id d).2
  obtain ⟨f⟩ := nonempty_stackComplex_id_right (Or.inl rfl) X.1 X.2 BddTangleComplex.id.2
  refine (mk_quantumShift X d).symm.trans (Eq.trans ?_ (congrArg (StackClass.mk X * ·) h))
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (e ≪≫
    ((ShiftedDotted.shiftBy R (N + N) d).mapMat_.mapHomologicalComplex _).mapIso f).symm⟩

/-- No move. -/
theorem quantumClass_zero : quantumClass R N 0 = 1 :=
  StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _).symm⟩

/-- **Moves in the quantum degree add up.** -/
theorem quantumClass_add (d e : ℤ) :
    quantumClass R N (d + e) = quantumClass R N d * quantumClass R N e :=
  Eq.trans (StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (eqToIso (by simp only [add_comm d e]) ≪≫
    (shiftByOneSummandIso 0 d e _).symm)⟩) (mk_quantumShift ⟨_, boundedAbove_oneSummand 0 _⟩ d)

/-- Moved straight strands with more of them are moved straight strands. -/
theorem pad_quantumClass (d : ℤ) : pad l (quantumClass R N d) = quantumClass R (N + l) d := by
  obtain ⟨e⟩ := nonempty_padArcs_id (R := R) (finSumFinEquiv : Fin N ⊕ Fin l ≃ _)
    (isDrawable_padArcs_right N N l) d
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (mapOneSummandIso _ _ _ ≪≫ oneSummandMapIso 0 e)⟩

/-- **The trace of the last crossing over the last strand** moves the quantum degree by `1` or
`-1`. -/
theorem partialTrace_letter {i : Fin (N + 1 - 1)} (h : (i : ℕ) + 1 = N) (o : Bool) :
    partialTrace 1 (StackClass.mk (signedLetter R (i, o))) =
      quantumClass R N (bif o then 1 else -1) := by
  have key := fun o s {p q : ℤ} (hpq : (ComplexShape.up ℤ).Rel p q) =>
    nonempty_homotopyEquiv_traceKink (R := R) (Or.inl rfl) o s hpq h
  cases o
  · exact StackClass.mk_eq_mk.2 (key false 0 (by simp))
  · exact StackClass.mk_eq_mk.2 (key true (-1) (by simp))

end Quantum

end ColouredTangle

end StatementNotions

end
