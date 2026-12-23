import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallCriticalColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseEventGenerator

/-!
# Simple columns

A column is simple when no critical point takes place during it, or when over its disc both
pieces of every pair of cuts are crossingless and bound discs of its degree, as about a Morse
point with nothing else over it.

## Main definitions

* `LinkCobordism.IsSimpleColumn`.

## Main results

* `LinkCobordism.IsFine.exists_small_simple`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open BarNatan UnorientedVirtualTangleDiagram

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- No critical point during the column, or crossingless pieces over its disc that bound discs of
its degree. -/
def IsSimpleColumn (centre : ℝ × ℝ) (radius a b : ℝ) : Prop :=
  (∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p) ∨
    ∀ {d : ℤ}, T.IsElementaryColumn centre radius a b d → ∀ {X Y : DrawnDiagram},
      T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut centre radius a b X.drawing Y.drawing,
          IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
            IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
              ∃ F : Cobordism (stateSmoothing (K.isPlanar K.discHole) ∅)
                (stateSmoothing (K.isPlanar' K.discHole) ∅), F.IsDiscs ∧ F.degree = d

variable {T}

/-- Small enough columns of a fine surface are simple. -/
theorem IsFine.exists_small_simple (hT : T.IsFine) :
    ∃ δ > 0, ∀ {R : ℝ} {centre : ℝ × ℝ} {radius s t : ℝ},
      T.IsSmallColumn δ R centre radius s t → T.IsSimpleColumn centre radius s t := by
  obtain ⟨δ, hδ, h⟩ := hT.exists_small_critical (Q := fun x r a b => ∀ {d : ℤ},
    T.IsElementaryColumn x r a b d → ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link → ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
        IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
          IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
            ∃ F : Cobordism (stateSmoothing (K.isPlanar K.discHole) ∅)
              (stateSmoothing (K.isPlanar' K.discHole) ∅), F.IsDiscs ∧ F.degree = d)
    fun p hnd hv halone => by
      obtain ⟨δ, hδ, h⟩ := exists_morseColumn_discs hnd hv halone
      refine ⟨δ, hδ, fun {r a b} hr hab hpab {d} hel {X Y} hX hY K => ?_⟩
      obtain ⟨h₁, h₂, -, h₃⟩ := h hel hr hab hpab hX hY K
      exact ⟨h₁, h₂, h₃⟩
  exact ⟨δ, hδ, fun {_ _ _ _ _} hsmall => or_iff_not_imp_left.2 fun hcrit {_} hel =>
    (h hsmall hel.toIsColumn).resolve_left hcrit hel⟩

end Canon.LinkCobordism

end
