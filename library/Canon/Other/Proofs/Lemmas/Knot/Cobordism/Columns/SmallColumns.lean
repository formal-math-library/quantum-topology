import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseTangles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallCriticalColumns

/-!
# The tangles of small columns with critical points

Small enough columns of a fine surface during which a critical point takes place have the tangles
of a Morse event over their discs.

## Main definitions

* `LinkCobordism.HasMorseTangles`.

## Main results

* `LinkCobordism.IsFine.exists_small_morseTangles`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Over the disc of the column are the tangles of a Morse event: crossingless, with the same
directions, at an extremum without ends and with one circle in all, at a saddle without circle and
with four ends joined in two ways. -/
def HasMorseTangles (T : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a b : ℝ) (d : ℤ) : Prop :=
  ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
    ∀ K : T.ColumnCut c r a b X.drawing Y.drawing,
      IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
      IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
      (K.tangle K.discHole).isInward = (K.tangle' K.discHole).isInward ∧
      ((d = 1 ∧ IsEmpty (Fin (K.numEnds K.discHole)) ∧
          ((K.tangle K.discHole).numFreeCircles = 0 ∧
              (K.tangle' K.discHole).numFreeCircles = 1 ∨
            (K.tangle K.discHole).numFreeCircles = 1 ∧
              (K.tangle' K.discHole).numFreeCircles = 0)) ∨
        d = -1 ∧ (K.tangle K.discHole).numFreeCircles = 0 ∧
          (K.tangle' K.discHole).numFreeCircles = 0 ∧
          ∃ i, (K.tangle' K.discHole).stateOtherEnd ∅ i ≠
              (K.tangle K.discHole).stateOtherEnd ∅ i ∧
            ∀ x, x = i ∨ x = (K.tangle K.discHole).stateOtherEnd ∅ i ∨
              x = (K.tangle' K.discHole).stateOtherEnd ∅ i ∨
              x = (K.tangle K.discHole).stateOtherEnd ∅
                ((K.tangle' K.discHole).stateOtherEnd ∅ i))

/-- Small enough columns of a fine surface are without critical points or have the tangles of a
Morse event over their discs. -/
theorem IsFine.exists_small_morseTangles (hT : T.IsFine) :
    ∃ δ > 0, ∀ {R : ℝ} {c : ℝ × ℝ} {r s t : ℝ}, T.IsSmallColumn δ R c r s t →
      (∀ p ∈ T.carrier, p.2 ∈ Icc s t → ¬ T.IsCriticalPoint p) ∨
        ∀ {d : ℤ}, T.IsElementaryColumn c r s t d → T.HasMorseTangles c r s t d :=
  let ⟨δ, hδ, h⟩ := hT.exists_small_critical
    (Q := fun c r a b => ∀ {d : ℤ}, T.IsElementaryColumn c r a b d → T.HasMorseTangles c r a b d)
    fun _ hnd hv halone => (exists_morseColumn_tangles hnd hv halone).imp fun _ h =>
      ⟨h.1, fun {_ _ _} hr hab hp {_} hel {_ _} => h.2 hel hr hab hp⟩
  ⟨δ, hδ, fun {_ _ _ _ _} hsmall => or_iff_not_imp_left.2 fun hcrit {_} hel =>
    (h hsmall hel.toIsColumn).resolve_left hcrit hel⟩

end Canon.LinkCobordism

end
