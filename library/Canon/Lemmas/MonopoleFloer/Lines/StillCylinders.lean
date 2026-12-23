/-
Cylinders over one datum of monopole Floer theory between different perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps

/-!
# Still cylinders

If the metric does not move, then all lines between data with other perturbations have the same
four-manifold, the cylinder over one datum.  Its ends may begin at any times.  An equation on it is
a path of perturbations of the slice.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.still P s`: the cylinder over the datum at the time `s`.
* `FurtherProofs.MonopoleKnot.DataPath.stillEnds X X' hT`: its ends, for the data `X` and `X'`.
* `FurtherProofs.MonopoleKnot.DataPath.HasTimes W r r'`: the times at which the ends `W` begin.
* `FurtherProofs.MonopoleKnot.DataPath.IsEquationOf F l p`: the equations for the path `p`.
-/

open Manifold MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function of the time that does not move. -/
def TimeLine.rest {T : ℝ} (hT : 1 ≤ T) : TimeLine (0 : ℝ) 0 where
  toFun _ := 0
  contDiff := contDiff_const
  bound := T
  one_le_bound := hT
  eq_left _ _ := rfl
  eq_right _ _ := rfl

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y) (s : ℝ)

/-- The path of data that rests at the time `s`. -/
def restPath : DataPath Y := P.exactPath s (l := fun _ _ _ => 0) contMDiff_const

/-- The cylinder over the datum at the time `s`. -/
abbrev still : SpincBundle ((P.restPath s).lineFrame (.rest le_rfl)) :=
  (P.restPath s).line (.rest le_rfl)

variable {P s} {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  (X X' : (P.datum s).LabelledDatum lab a)

/-- The ends of the cylinder for the data `X` and `X'`.  Their perturbations act from the time
`T + 20` on, in both directions. -/
abbrev stillEnds {T : ℝ} (hT : 1 ≤ T) : (P.still s).Continuation X.counted X'.counted :=
  (((P.restPath s).toLine (.rest hT)).change (P.onPath _ _ X.toChange)
    (P.onPath _ _ X'.toChange)).ends

variable {X X'}

/-- The ends `W` of the cylinder begin at the times `-r` and `r'`. -/
structure HasTimes (W : (P.still s).Continuation X.counted X'.counted) (r r' : ℝ) : Prop where
  map_inl {p : ℝ × Y} : p.1 < 0 → W.toEnds.map (.inl ()) p = (p.1 - r, p.2)
  map_inr {p : ℝ × Y} : 0 < p.1 → W.toEnds.map (.inr ()) p = (p.1 + r', p.2)

theorem hasTimes_stillEnds {T : ℝ} (hT : 1 ≤ T) :
    HasTimes (stillEnds X X' hT) (T + 20) (T + 20) where
  map_inl {p} _ := Prod.ext (show p.1 + -1 * 20 + -1 * T = p.1 - (T + 20) by ring) rfl
  map_inr {p} _ := Prod.ext (show p.1 + 1 * 20 + 1 * T = p.1 + (T + 20) by ring) rfl

/-- The equations of the family `F` for the parameter `l` are those for the perturbation `p t` of
the slice at each time `t`. -/
structure IsEquationOf {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (F : (P.still s).Family L) (l : L) (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) :
    Prop where
  metric_eq_one : F.metric l = 1
  term_eq (v : ℝ × Y → PairSpace) : F.term l v =
    (P.datum s).pathEquiv (0, fun t => p t (((P.datum s).pathEquiv.symm v).2 t))

end DataPath

end FurtherProofs.MonopoleKnot
