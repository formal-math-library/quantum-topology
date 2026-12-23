import Canon.Lemmas.Links3.Proofs.Diagram.AbstractDiagrams
import Canon.Lemmas.Links3.Proofs.Virtual.GaussMoves
import Canon.Published3.Virtual.DiagramOfGauss

/-!
# The virtual link diagram of a Gauss diagram

`LinkGaussDiagram` and `Canon.GaussDiagram` are two forms of a Gauss diagram. Both give the same
virtual link diagram: one crossing for each arrow, with its ends numbered from the one at which the
lower strand arrives, and an arc from each arrow end to the next one.

## Main results

* `Published3.Links.GaussDiagrams.ofOrientedCode_toLinkDiagram`
-/

open Function GaussDiagramB SharedLemmasB

namespace Published3.Links.GaussDiagrams

variable (A : LinkGaussDiagram)

/-- The end of an arc at which the strand of an arrow end leaves its crossing. -/
theorem outEnd_linkGaussEquiv (p : Fin A.m × Bool) :
    (linkGaussEquiv A).outEnd (endFlip A.m p) = GaussDiagram.exit A p := by
  obtain ⟨a, b⟩ := p
  refine Prod.ext rfl ?_
  show (if !b then (if decide (A.sign a = 1) then (1 : ZMod 4) else 3) else 2) =
    if b then 2 else ((A.sign a : ℤ) : ZMod 4)
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> cases b <;> rw [h] <;> rfl

/-- The end of an arc at which the strand of an arrow end arrives at its crossing. -/
theorem inEnd_linkGaussEquiv (p : Fin A.m × Bool) :
    (linkGaussEquiv A).inEnd (endFlip A.m p) = GaussDiagram.entry A p := by
  obtain ⟨a, b⟩ := p
  refine Prod.ext rfl ?_
  show (if !b then (if decide (A.sign a = 1) then (3 : ZMod 4) else 1) else 0) =
    (if b then 2 else ((A.sign a : ℤ) : ZMod 4)) + 2
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> cases b <;> rw [h] <;> rfl

/-- An arc leads from each arrow end to the next one. -/
theorem edge_toLinkDiagram (d : Fin A.m × ZMod 4) :
    (linkGaussEquiv A).edgeFun d = (GaussDiagram.toLinkDiagram A).edge d := by
  show (linkGaussEquiv A).edgeFun d = if d = GaussDiagram.exit A (GaussDiagram.strandOf d) then
    GaussDiagram.entry A (A.next (GaussDiagram.strandOf d))
      else GaussDiagram.exit A (A.next.symm (GaussDiagram.strandOf d))
  rcases GaussDiagram.eq_exit_or_eq_entry A d with h | h
  · rw [if_pos h]
    refine (congrArg _ (h.trans (outEnd_linkGaussEquiv A _).symm)).trans
      ((Canon.GaussDiagram.edgeFun_outEnd _ _).trans ?_)
    exact (congrArg _ (linkGaussEquiv_next A _)).trans (inEnd_linkGaussEquiv A _)
  · rw [if_neg fun h' => GaussDiagram.entry_ne_exit A _ _ (h.symm.trans h')]
    refine (congrArg _ (h.trans (inEnd_linkGaussEquiv A _).symm)).trans
      ((Canon.GaussDiagram.edgeFun_inEnd _ _).trans ?_)
    refine (congrArg _ ((Equiv.symm_apply_eq _).2 ?_)).trans (outEnd_linkGaussEquiv A _)
    exact ((linkGaussEquiv_next A _).trans (congrArg _ (A.next.apply_symm_apply _))).symm

/-- **The virtual link diagram of a Gauss diagram.**  A Gauss diagram gives the same diagram in both
forms, read as an abstract link diagram. -/
theorem ofOrientedCode_toLinkDiagram :
    AbstractDiagram.ofOrientedCode (linkGaussEquiv A).toLinkDiagram =
      GaussDiagram.toLinkDiagram A := by
  have key : ∀ {n k : ℕ} (e e' : Fin n × ZMod 4 → Fin n × ZMod 4)
      (o o' d d' : Fin n × ZMod 4 → Bool) h1 h2 h3 h4 h5 h1' h2' h3' h4' h5',
      e = e' → o = o' → d = d' →
        (⟨⟨n, e, h1, h2, o, h3, k⟩, d, h4, h5⟩ : OrientedAbstractLinkDiagram) =
          ⟨⟨n, e', h1', h2', o', h3', k⟩, d', h4', h5'⟩ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  refine key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (funext (edge_toLinkDiagram A)) (funext fun x => ?_)
    (funext fun x => ?_)
  · have h : ∀ i : ZMod 4, decide (i = 1 ∨ i = 3) = !decide (i = 0 ∨ i = 2) := by decide
    exact h x.2
  · obtain ⟨a, i⟩ := x
    have h : ∀ (u : ℤˣ) (i : ZMod 4),
        (![false, decide (u = 1), true, !decide (u = 1)] : Fin 4 → Bool) i =
          decide (i = if decide (i = 0 ∨ i = 2) then 2 else ((u : ℤ) : ZMod 4)) := by
      intro u i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;> rfl
    refine (h (A.sign a) i).trans (decide_eq_decide.2 ?_)
    exact ⟨fun h => Prod.ext rfl h, fun h => congrArg Prod.snd h⟩

end Published3.Links.GaussDiagrams
