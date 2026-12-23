import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallCriticalColumns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RegularColumnMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.Morse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.MoveColumnStep

/-!
# Generators over all small elementary columns

Over an isotopy window the pieces over the disc are equivalent by moves and the first has a
generator to itself; a small column about a critical point has crossingless pieces with a
generator. So small enough elementary columns of a fine surface all have generators of their
degrees, whatever the cuts.

## Main results

* `LinkCobordism.IsFine.exists_small_generators`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {n : ℕ}

/-- The pieces over the discs of small enough elementary columns of a fine surface have generators
of the degrees of the columns. -/
theorem IsFine.exists_small_generators (hn : 0 < n) (hT : T.IsFine) :
    ∃ δ > 0, ∀ {R : ℝ} {x : ℝ × ℝ} {r s t : ℝ} {k : ℤ}, T.IsSmallColumn δ R x r s t →
      T.IsElementaryColumn x r s t k → ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link →
        T.IsSliceAt t Y.link → ∀ K : T.ColumnCut x r s t X.drawing Y.drawing,
          HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) k := by
  obtain ⟨δ, hδ, h⟩ := hT.exists_small_critical (Q := fun x r a b => ∀ {d : ℤ},
    T.IsElementaryColumn x r a b d → ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link → ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
        HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) d)
    fun p hnd hv halone => by
      obtain ⟨δ, hδ, h⟩ := exists_morseColumn_generator (n := n) hn hnd hv halone
      exact ⟨δ, hδ, fun {r a b} hr hab hpab {d} hel {X Y} hX hY K =>
        h hel hr hab hpab hX hY K⟩
  refine ⟨δ, hδ, fun {R x r s t k} hsmall hel {X Y} hX hY K => ?_⟩
  rcases hel.kind with ⟨rfl, hI⟩ | ⟨hM, -⟩
  · exact (K.hasGenerator_tangle_self hn hI hX).moveEquiv hn (.refl _)
      (K.moveEquiv_of_regular hT hel.toIsColumn hX hY fun p hp hpt hc =>
        hI.regular p (hel.toIsColumn.mem_columnPiece hc hpt) hc)
  · obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
    exact (h hsmall hel.toIsColumn).resolve_left (fun hreg => hreg p hp.1 hp.2.2 hnd.1) hel hX hY K

end Canon.LinkCobordism

end
