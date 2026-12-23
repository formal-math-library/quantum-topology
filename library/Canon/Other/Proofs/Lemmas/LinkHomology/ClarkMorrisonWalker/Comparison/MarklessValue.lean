import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedColourRelations

/-!
# The value of surfaces between markless states

Between states without marks the surface of a state is seamless with regions of genus zero, so it
is worth one at the first colours, and does not vanish.

## Main results

* `Canon.ClarkMorrisonWalker.localColour_stateSurface`;
* `Canon.ClarkMorrisonWalker.stateHom_ne_zero`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology BarNatan Sum DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} [IsEmpty (disorientedSmoothing D B).Mark]
  [IsEmpty (disorientedSmoothing D' B').Mark]
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}

/-- Between markless ends the surface of a state with any joined points is worth one at the first
colours. -/
theorem localColour_stateSurface
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) :
    localColour (fun _ => false) (fun _ => false)
      (DisorientedLocalCob.ofSurface (stateSurface h join)) = 1 := by
  classical
  refine (localColour_ofSurface _ _ (stateSurface h join)).trans ?_
  unfold stateSurface ofLinks
  rw [seamedColour_ofPieces]
  have : IsEmpty (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) :=
    ⟨fun z => isEmptyElim z.1⟩
  refine (Fintype.sum_unique _).trans ?_
  rw [seamSign, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  refine Finset.prod_eq_one fun q hq => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
  rw [pieceColour, Fintype.sum_bool, if_neg, if_pos]
  · simp
  · rintro (s | s | z) -
    exacts [rfl, rfl, isEmptyElim z.1]
  · intro h'
    rcases a with s | s | z
    exacts [Bool.false_ne_true (h' (inl s) rfl), Bool.false_ne_true (h' (inr (inl s)) rfl),
      isEmptyElim z.1]

/-- Over the Gaussian integers the surface of a state between markless ends is not zero. -/
theorem stateHom_ne_zero
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) :
    stateHom GaussianInt gaussianUnitI h join ≠ 0 := fun e =>
  zero_ne_one (((localColour (fun _ => false) (fun _ => false)).map_zero).symm.trans
    ((congrArg (fun f => localColour (fun _ => false) (fun _ => false) f)
      (congrArg Subtype.val e).symm).trans (localColour_stateSurface h join)))

end Canon.ClarkMorrisonWalker

end
