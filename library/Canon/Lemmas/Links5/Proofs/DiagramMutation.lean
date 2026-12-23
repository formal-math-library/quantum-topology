/-
Conway mutation in two presentations.
-/
import Canon.Lemmas.Links5.Proofs.DiagramMutation.OfUnion
import Canon.Lemmas.Links5.Proofs.DiagramMutation.Relabel

/-!
# Conway mutation in two presentations

A Conway mutation of link diagrams turns over a disc with four ends.  It is given either by the
union of two tangle diagrams, one of which is turned (`Published5.IsMutation`), or by the darts of
the diagram inside and outside the disc (`Diagram.PD.DiscMutation`).  In the second presentation the
circle around the disc crosses four different arcs, and each of them leads to a crossing inside and
to one outside.

The two presentations agree for tangle diagrams whose four ends lead to crossings.  The first one
also allows tangle diagrams with an arc between two ends.

## Main results

* `Links5.nonempty_discMutation_iff`: the exact comparison.
* `Links5.exists_isMutation`: a mutation in a disc is a mutation about one of the three axes.
-/

namespace Links5

open Diagram DiagramMutation Published5

variable {D D' : PD}

/-- **Mutation in a disc** is mutation of a union of two tangle diagrams whose ends lead to
crossings. -/
theorem nonempty_discMutation_iff : Nonempty (D.DiscMutation D') ↔
    ∃ (a : Fin 3) (S T : TangleB.PD 2 2), (∀ p, ∃ x, S.edge (.inr p) = .inl x) ∧
      (∀ p, ∃ y, T.edge (.inr p) = .inl y) ∧ D.Iso (numerator (tangleSum S T)) ∧
        D'.Iso (numerator (tangleSum S (turnTangle a T))) := by
  refine ⟨fun ⟨M⟩ => exists_union M, ?_⟩
  rintro ⟨a, S, T, hS, hT, h, h'⟩
  choose x hx using hS
  choose y hy using hT
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 h
  obtain ⟨e', r', h'⟩ := (PD.iso_iff _ _).1 h'
  exact ⟨relabel (ofUnion a (fun p => hx (p.map Fin.rev Fin.rev)) hy) h h'⟩

/-- A mutation in a disc is a mutation about one of the three axes. -/
theorem exists_isMutation (M : D.DiscMutation D') : ∃ a, IsMutation a D D' := by
  obtain ⟨a, S, T, -, -, h, h'⟩ := exists_union M
  exact ⟨a, S, T, h, h'⟩

end Links5
