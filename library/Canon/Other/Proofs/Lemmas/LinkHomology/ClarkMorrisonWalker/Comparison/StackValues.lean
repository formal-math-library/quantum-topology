import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.JoinedColours

/-!
# Values of stacks spanned from below

Between ends without marks a stack of surfaces that are spanned from below has a value at one
colouring of its upper end at most over each of its lower end.

## Main results

* `ClarkMorrisonWalker.stateColour_eq_elim`;
* `ClarkMorrisonWalker.DisorientedSurface.seamedColour_stack_eq_zero_of_ne`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Sum DisorientedSurface

/-- Without marks the colours of the cells are those of the circles. -/
theorem stateColour_eq_elim {D : LinkDiagram} {B : Finset (Fin D.numCrossings)}
    [IsEmpty (StateMark D B)] (k : PointColouring D) :
    stateColour k B =
      Sum.elim (fun s => stateColour k B (inl s)) fun m => isEmptyElim m.1 := by
  funext a
  rcases a with a | a
  · rfl
  · exact isEmptyElim a.1

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing} [IsEmpty S.Mark] {f : DisorientedSurface S T}
  {g : DisorientedSurface T U} {cS : S.Circle ⊕ S.Mark × Bool → Bool}
  {cT : T.Circle ⊕ T.Mark × Bool → Bool} {cU : U.Circle ⊕ U.Mark × Bool → Bool}

/-- At other colours above the value is zero. -/
theorem seamedColour_stack_eq_zero_of_ne [IsEmpty U.Mark] (hf : f.IsColouredBy cS cT)
    (hg : g.IsColouredBy cT cU) (hfs : f.SpansFromBelow) (hgs : g.SpansFromBelow)
    {y : U.Circle → Bool} (hy : y ≠ fun u => cU (inl u)) :
    (f.stack g).seamedColour (fun s => cS (inl s)) y = 0 := by
  have hS : cS = Sum.elim (fun s => cS (inl s)) fun m => isEmptyElim m.1 := funext fun a => by
    rcases a with a | a
    · rfl
    · exact isEmptyElim a.1
  by_contra h
  obtain ⟨cM, hf', hg'⟩ := exists_isColouredBy_of_ne_zero h
  rw [← hS] at hf'
  obtain rfl := hfs.eq_upper hf hf'
  exact hy (funext fun u => congrFun (hgs.eq_upper hg hg') (inl u))

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
