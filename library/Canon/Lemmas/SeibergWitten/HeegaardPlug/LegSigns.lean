/-
The signs over a disc of frames and the numbers of static ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialRatios
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix

/-!
# Signs over a disc in a plug

If two generators turn in a plug, then their data are connected over a disc of frames. Signs for
both copies together exist over the whole disc. At some of its points they are compared with the
signs of the two copies, and this gives the signs of pairs of static ends.

## Main definitions

* `SeibergWitten.HeegaardPlug.stopFrame`: the frames at the stops of a turn.
* `SeibergWitten.HeegaardPlug.AlignedField.AreDiscNumbers`: the signs of static ends at one point.
* `SeibergWitten.HeegaardPlug.AlignedField.AreDiscSigns`: **the signs of static ends, seen from
  signs over the disc.**
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation Metric FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- The frames of the stops of a turn: the stops `1` and `2` have the same frame, the stop `3` has
its own one, and the other ones have that of the start. -/
def stopFrame : Fin 8 → Fin 3 := ![0, 1, 1, 2, 0, 0, 0, 0]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) (s : FineScale w d)
  (m : Y → Fin 3 → ℝ) (r : ℝ) (O : OfficialLines) (Z : StripSize (E.genus + 1 - 1))

section Point

variable (υ : Option (N.StripLabel Ω s n₀ m) → Option (N.StripLabel Ω s n₀ m) → BorderFunction
    (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β))
    (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)))
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}

/-- **The signs `S` of static ends** over the data `Q.datum v` and `Q'.datum v`, seen from the
references `t` and `t'`. The signs `f` of both copies together are `e` times those of the pairs. -/
def AlignedField.AreDiscNumbers (t : (Q.datum v).Limit) (t' : (Q'.datum v).Limit) (e : ℤ)
    (J K : DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v)
    (f : (unitInterval →
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v) → BorderFunction
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v))
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v)))
    (S : StopEnd E × ℤ → StopEnd E → ℤˣ) : Prop :=
  ∃ (τ₀ : _) (τ₀' : _) (τ : _) (E' : _),
    (Q.datum v).AreEndSigns t.term (O.line _) Z.green (StripLabel.term Z)
      (N.stripSigns Ω s n₀ m Z) τ₀ ∧
    (Q'.datum v).AreEndSigns t'.term (O.line _) Z.green (StripLabel.term Z)
      (N.stripSigns Ω s n₀ m Z) τ₀' ∧
    FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ)) ((Q.datum v).besideStrip Z t.term)
      ((Q'.datum v).besideStrip Z t'.term) J K
      ((Q.datum v).besideLimit Z t.term (StripLabel.term Z))
      ((Q'.datum v).besideLimit Z t'.term (StripLabel.term Z)) τ₀ τ₀' τ E' ∧
    SliceDatum.AreOfficialRatios O Z.green (StripLabel.term Z) υ t t' e J K f E' ∧
    ∀ b : StripBounds, N.AreEndNumbers Ω n₀ s m r { Z with toStripBounds := b } Q Q' v t.term
      t'.term J K E' S

end Point

/-- **The signs `S k` of static ends at the points `p k` of a disc**, seen from signs over the whole
disc for the data `Q` and `Q'`. The copies are exchanged, and the cores `j 0` and `j 1` are
swapped. -/
def AlignedField.AreDiscSigns (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Q Q' : DataPath Y ℂ) (p : Fin 3 → closedBall (0 : ℂ) 1)
    (S : Fin 3 → StopEnd E × ℤ → StopEnd E → ℤˣ) : Prop :=
  ∃ (t : _) (t' : _) (u : _) (u' : _) (J : _) (K : _) (f : _)
    (υ : Option (N.StripLabel Ω s n₀ m) → Option (N.StripLabel Ω s n₀ m) → _),
    DataPath.AreSignsOver Q Q' (closedBall 0 1) Z.green t t' u u' J K f ∧
    IsGreenLine (one_mul (1 : ℝ)) Z.green (fun l : Option _ => l.elim 0 (StripLabel.term Z)) υ ∧
    (∀ l l', υ (some l) (some l') = N.stripSigns Ω s n₀ m Z l l') ∧
    (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
      (Q.frame z = fun k y => -G.frame k y) ∧ (Q'.frame z = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (K z)) ∧
    ∀ k, N.AreDiscNumbers Ω n₀ s m r O Z υ (t (p k)) (t' (p k))
      (u (p k) (O.line _) * O.path _ (.const (t (p k))) *
        (u' (p k) (O.line _) * O.path _ (.const (t' (p k))))) (J (p k)) (K (p k)) (f (p k)) (S k)

end SeibergWitten.HeegaardPlug
