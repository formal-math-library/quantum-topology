import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Published3.VirtualTangle.TurnOver

/-!
# Turning the code of a tangle diagram over

The code of a virtual tangle diagram with four ends is turned over by the rule that the slot `s` of
every crossing becomes the slot `1 - s`, and the official diagram by the rule that the dart `s`
becomes the dart `3 - s`. The two rules differ by a half turn of the numbering at every crossing, so
they give one diagram.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan.TangleDiagram VirtualTangleDiagram

/-- **Turning over.** The code of a diagram, turned over, is a code of the official diagram turned
over. -/
theorem isIso_ofCode_turnOver (T : Canon.UnorientedVirtualTangleDiagram 4) :
    (ofCode T.turnOver).IsIso (ofCode T).turnOver := by
  let ρ : Equiv.Perm ((Fin T.numCrossings × Fin 4) ⊕ Fin 4) :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm
  have h₁ : ∀ y, backwards (relabel (Equiv.refl _) (fun _ => 2) (slotEquiv _ _ y)) =
      slotEquiv _ _ (ρ y) := by
    have h : ∀ s : Fin 4, Fin.rev (s + 2) = 1 - s := by decide
    rintro (⟨c, s⟩ | i)
    · exact congrArg (fun t => Sum.inr (Sigma.mk (β := fun _ => Fin 4) c t)) (h s)
    · rfl
  have h₂ : ∀ y, backwards (slotEquiv _ _ (ρ y)) =
      relabel (Equiv.refl _) (fun _ => 2) (slotEquiv _ _ y) := fun y => by
    rw [← h₁, backwards_backwards]
  refine ⟨rfl, Equiv.refl _, fun _ => 2, fun x => ?_, fun c => rfl⟩
  obtain ⟨y, rfl⟩ := (slotEquiv _ _).surjective x
  refine (congrArg (fun z => backwards ((ofCode T).arcs.pair z)) (h₁ y)).trans ?_
  refine (congrArg backwards (pair_slotEquiv T (ρ y))).trans ?_
  refine (congrArg (fun z => backwards (slotEquiv _ _ z)) (ρ.apply_symm_apply _).symm).trans ?_
  exact (h₂ _).trans (congrArg (relabel _ _) (pair_slotEquiv T.turnOver y).symm)

end Published3.Links.VirtualTangleCode
