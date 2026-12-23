import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister

/-!
# A circle beside a diagram

One more free circle is carried along by isomorphisms of codes, by smoothings and by the
Reidemeister moves. Several further circles are as many circles side by side with the diagram.
-/

namespace Canon

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- A circle beside a planar code leaves it planar. -/
theorem IsPlanar.addCircle (h : D.IsPlanar) : D.addCircle.IsPlanar := h

theorem IsIso.addCircle (h : D.IsIso D') : D.addCircle.IsIso D'.addCircle := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  exact ⟨congrArg (· + 1) hfree, e, r, hedge⟩

/-- Smoothing a crossing commutes with adding a circle. -/
theorem smooth_addCircle_isIso (D : UnorientedDiagram) (c : Fin D.numCrossings) (b : Bool) :
    (D.addCircle.smooth c b).IsIso (D.smooth c b).addCircle := by
  refine ⟨Nat.add_right_comm _ 1 _, Equiv.refl _, fun _ => false, fun x => ?_⟩
  simp only [Bool.false_eq_true, if_false, add_zero]
  rfl

theorem IsErasure.addCircle {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D' e) :
    D.addCircle.IsErasure S D'.addCircle e :=
  ⟨h.1, h.2.1, h.2.2.1, by
    have := h.numComponents_eq
    show numClassesUnder D'.edge D'.opposite + (D'.numFreeCircles + 1) =
      numClassesUnder D.edge D.opposite + (D.numFreeCircles + 1)
    simp only [numComponents] at this
    omega⟩

end UnorientedDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram}

/-- A diagram with `m` further free circles. -/
def addCircles (D : LinkDiagram) : ℕ → LinkDiagram
  | 0 => D
  | m + 1 => (D.addCircles m).addCircle

/-- A circle and then `m` more are `m + 1` circles. -/
theorem addCircle_addCircles (D : LinkDiagram) :
    ∀ m, D.addCircle.addCircles m = D.addCircles (m + 1)
  | 0 => rfl
  | m + 1 => congrArg LinkDiagram.addCircle (addCircle_addCircles D m)

theorem IsIso.addCircle (h : D.IsIso D') : D.addCircle.IsIso D'.addCircle := by
  obtain ⟨hfree, e, hsign, hedge⟩ := h
  exact ⟨congrArg (· + 1) hfree, e, hsign, hedge⟩

/-- Reidemeister equivalent diagrams stay so beside a circle. -/
theorem ReidemeisterEquiv.addCircle (h : D.ReidemeisterEquiv D') :
    D.addCircle.ReidemeisterEquiv D'.addCircle := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  | rel E E' r =>
    refine .rel _ _ ?_
    rcases r with r | ⟨E₁, E₂, h₁, h₂, p₁, p₂, r⟩
    · exact .inl r.addCircle
    have move : ∀ {A B : LinkDiagram}, A.IsReidemeisterOne B ∨ A.IsReidemeisterTwo B ∨
        A.IsReidemeisterThree B → A.addCircle.IsReidemeisterOne B.addCircle ∨
          A.addCircle.IsReidemeisterTwo B.addCircle ∨
          A.addCircle.IsReidemeisterThree B.addCircle := by
      rintro A B (⟨c, s, e, hk, he, hs⟩ | ⟨c, d, s, t, e, hb, he, hs⟩ |
        ⟨hfree, a, b, c, s, t, u, e, ht, hs, hedge⟩)
      · exact .inl ⟨c, s, e, hk, he.addCircle, hs⟩
      · exact .inr (.inl ⟨c, d, s, t, e, hb, he.addCircle, hs⟩)
      · exact .inr (.inr ⟨congrArg (· + 1) hfree, a, b, c, s, t, u, e, ht, hs, hedge⟩)
    exact .inr ⟨E₁.addCircle, E₂.addCircle, h₁.addCircle, h₂.addCircle, p₁.addCircle,
      p₂.addCircle, r.imp move move⟩

/-- Further circles are circles side by side with the diagram. -/
theorem disjointUnion_circles_isIso (D : LinkDiagram) :
    ∀ m, (D.disjointUnion (circles m)).IsIso (D.addCircles m)
  | 0 => by
    refine ⟨rfl, finCongr (Nat.add_zero _), fun c => ?_, fun x => ?_⟩
    · induction c using Fin.addCases with
      | left c => simp [disjointUnion, addCircles, circles]; rfl
      | right c => exact c.elim0
    · obtain ⟨y | y, rfl⟩ := (D.sumSlots (UnorientedDiagram.circles 0)).surjective x
      · exact congrArg (fun z => Prod.map (finCongr (Nat.add_zero _)) id
          (D.sumSlots (UnorientedDiagram.circles 0)
            (D.edge.sumCongr (UnorientedDiagram.circles 0).edge z)))
          ((D.sumSlots (UnorientedDiagram.circles 0)).symm_apply_apply (.inl y))
      · exact y.1.elim0
  | m + 1 => (disjointUnion_circles_isIso D m).addCircle

end LinkDiagram

end Canon
