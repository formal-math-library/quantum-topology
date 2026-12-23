/-
The signs of pairs of static ends in a plug.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.MonopoleFloer.Signs.MassTerm
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BaseFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

/-!
# Common signs of ends

The linearised monopole equations along a line in a plug are coupled with an operator on a wide
strip. They become complex linear if a static line in a second copy of the plug stands beside them.
So each pair of static ends has a sign, which is the same for all lines with these ends.

These signs depend on signs for the strip, on official signs, and on the static curves at the ends.
All of these are chosen once.

## Main definitions

* `SeibergWitten.HeegaardPlug.EndCurve.IsPath`: the path from an official limit to a limit in two
  copies.
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel`: the labels of the limits on the strip.
* `SeibergWitten.HeegaardPlug.AlignedField.stripSigns`: the signs for the strip.
* `SeibergWitten.HeegaardPlug.AlignedField.endSigns`: the official signs beside them.
* `SeibergWitten.HeegaardPlug.AlignedField.AreStopSigns`: **the signs of all pairs of static ends.**
* `SeibergWitten.HeegaardPlug.AlignedField.ArePairSigns`: those of lifts of generators.
* `SeibergWitten.HeegaardPlug.AlignedField.IsCommonSign`: **common signs**, beside one end.
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface SymmetricProductSpace UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Nonempty (BorderFunction E F) := ⟨⟨fun _ => 0⟩⟩

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {g : ℕ} (Z : StripSize g) (β : D.ZeroTerm)

/-- The inverse operators on the strip `Z` beside the official ones, read backwards. -/
abbrev besideStrip : PathOperator
    (WithLp 2 (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))) :=
  greenSum Z.green (adjoint (oppositeOperator (D.green β)))

/-- The limits of such operators. -/
abbrev besideLimit {𝓛 : Type*}
    (b : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β) (l : 𝓛 × D.Limit) :
    WithLp 2 (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs)) →L[ℝ]
      WithLp 2 (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs)) :=
  termSum (b l.1) (adjoint (β - l.2.term))

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.HeegaardPlug

/-- **The path of the limits of the end `X`** at the scale `r`, in the frames `l` of the strip. It
begins at the official limit `t`, read backwards. The direction `v` of the one-form turns to `w`,
and then the coupling with the strip `Z` is switched on. -/
structure EndCurve.IsPath {D : SliceDatum} {g : ℕ}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : D.Slice) → TangentSpace (𝓡 3) y) (v w : D.Slice → Fin 3 → ℝ) (Z : StripSize g) (r : ℝ)
    (β : D.ZeroTerm) (X : EndCurve D.Slice g) (l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (t : D.Limit)
    (s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))) : Prop where
  isLimitAt : D.IsLimitAt (r • X.form) (reverseField (fun _ => X.monopole r) 0) t
  start_eq : s.start = β - t.term
  isPairOperator (θ : unitInterval) :
    IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w θ V))
      (oppositeOperator (D.green β)) (.const ℝ (s.terms θ)) (fun _ y => imQ ((X.monopole r).1 y))
      fun _ => (X.monopole r).2
  isStaticEnd : (X.curve.turned l).IsStaticEnd he u Z vortexProfile Z.cutoff √r
    (fun y => imQ ((X.monopole r).1 y)) (X.monopole r).2
    (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β))
    s.toCoupledEnd

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}

/-- **Whole turns** in the middle of a disc, on the wide strip. -/
def AlignedField.wholeTurn (_ : AlignedField F A H P ν ε δ μ B) (k : ℤ) (s : ℝ) :
    (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ) :=
  middleTurn k (discPlace ε μ s).re

section Strip

variable (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀) (s : FineScale w d)
  (n₀ : ℕ) (m : Y → Fin 3 → ℝ)

/-- **The labels of the limits on the strip**: static ends with a number of turns. -/
def AlignedField.StripLabel : Type _ :=
  {l : StopEnd E × ℤ // |l.2| ≤ n₀ ∧ N.HasEndCurve Ω s m l.1}

namespace AlignedField.StripLabel

variable {N Ω s n₀ m}

/-- The generator of the label `l`, with the number of turns. -/
def turns (l : N.StripLabel Ω s n₀ m) : E.Generator × ℤ := (l.1.1.2.1, l.1.2)

/-- The reference curve of the label `l`, without turns. -/
def curve (l : N.StripLabel Ω s n₀ m) : EndCurve Y (E.genus + 1 - 1) := N.endCurve Ω s m l.1.1

/-- The limit on the strip with the label `l`. -/
def term (Z : StripSize (E.genus + 1 - 1)) (l : N.StripLabel Ω s n₀ m) :
    IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] IntervalFunctions (E.genus + 1 - 1) Z.α Z.β :=
  (l.curve.curve.turned (N.wholeTurn l.1.2)).stripTerm Z 0

/-- **The path of the limits of the label `l`** over the datum `Q.datum v`, whose frame is opposite
to that of the end. -/
def IsPath (l : N.StripLabel Ω s n₀ m) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : DataPath Y V) (v : V) (Z : StripSize (E.genus + 1 - 1)) (r : ℝ) (β : (Q.datum v).ZeroTerm)
    (t : (Q.datum v).Limit) (a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))) : Prop :=
  (Q.frame v = fun k y => -l.1.1.1.frame k y) ∧
    l.curve.IsPath (D := Q.datum v) l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y)
      (N.exchangeUnit l.curve.form) (N.exchangeUnit (N.inFrame l.1.1.1).field) Z r β
        (N.wholeTurn l.1.2) t a

end AlignedField.StripLabel

/-- The signs `σ` on the wide strip `Z` are coherent, and they are those of `Ω`. -/
abbrev AlignedField.AreStripSigns (Z : StripSize (E.genus + 1 - 1))
    (σ : N.StripLabel Ω s n₀ m → N.StripLabel Ω s n₀ m → BorderFunction
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β))
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β))) : Prop :=
  Ω.AreWideSigns (ε * δ) n₀ Z.r Z.c_pos StripLabel.turns (StripLabel.term Z) σ

/-- **The signs on the wide strip `Z`.** -/
def AlignedField.stripSigns (Z : StripSize (E.genus + 1 - 1)) :
    N.StripLabel Ω s n₀ m → N.StripLabel Ω s n₀ m → BorderFunction
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β))
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)) :=
  Classical.epsilon (N.AreStripSigns Ω s n₀ m Z)

/-- **The official signs beside the wide strip `Z`**, if `ρ` are the official signs of the datum
`D`. -/
def AlignedField.endSigns (Z : StripSize (E.genus + 1 - 1)) (D : SliceDatum)
    (ρ : D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)) :
    N.StripLabel Ω s n₀ m × D.Limit → N.StripLabel Ω s n₀ m × D.Limit → BorderFunction
      (SquarePaths (WithLp 2 (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β ×
        Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β ×
        Completion (SmoothSection D.pairs)))) :=
  Classical.epsilon (D.AreEndSigns D.massTerm ρ Z.green (StripLabel.term Z)
    (N.stripSigns Ω s n₀ m Z))

end Strip

variable (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ)
  (s : FineScale w d)

/-- The numbers `E'` of pairs of paths, for copies which are exchanged by `J`, are the signs `S` of
pairs of static ends over `Q.datum v` and `Q'.datum v`. The first end has a number of turns. With
the degree `i` of the second end the signs do not depend on the gauges. -/
def AlignedField.AreEndNumbers (m : Y → Fin 3 → ℝ) (r : ℝ) (Z : StripSize (E.genus + 1 - 1))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q Q' : DataPath Y V) (v : V)
    (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm)
    (J K : Copies (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v).pairs)) (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q'.datum v).pairs)) →L[ℝ]
      Copies (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v).pairs)) (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q'.datum v).pairs)))
    (E' : LimitPath ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ m => l.term Z) →
      LimitPath ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ m => l.term Z) → ℤ)
    (S : StopEnd E × ℤ → StopEnd E → ℤˣ) : Prop :=
  ∀ (l l' : N.StripLabel Ω s n₀ m) (t : (Q.datum v).Limit) (t' : (Q'.datum v).Limit)
    (a a' : MovedEnd _ _) p p' (i : ℤ), l'.1.2 = 0 →
    (Q'.datum v).HasDegree (reverseField (fun _ => l'.curve.monopole r) 0) i →
    l.IsPath Q v Z r β t a → l'.IsPath Q' v Z r β' t' a' →
    p.1 = ((l, t), ⇑(a.path (Z.M / Z.r))) → p'.1 = ((l', t'), ⇑(a'.path (Z.M / Z.r))) →
    ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J K p.1.2 p'.1.2 →
      E' p p' = ((i / 2).negOnePow * S l.1 l'.1.1 : ℤˣ)

/-- **The signs `S` of all pairs of static ends** of the data `Q.datum v` and `Q'.datum v`, for the
official signs `ρ` and `ρ'`. Both copies of the plug are exchanged. Here the matrix `C` mixes the
cores of the handles, and `G` and `G'` are the field `N` in the frames of the data. -/
def AlignedField.AreStopSigns (r : ℝ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q Q' : DataPath Y V) (v : V)
    (ρ : (Q.datum v).Limit → (Q.datum v).Limit → BorderFunction (Q.datum v).spinc.pairs.jets
      (Lp PairSpace 2 (Q.datum v).metric.cylinder.volume))
    (ρ' : (Q'.datum v).Limit → (Q'.datum v).Limit → BorderFunction (Q'.datum v).spinc.pairs.jets
      (Lp PairSpace 2 (Q'.datum v).metric.cylinder.volume))
    (C : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ) (S : StopEnd E × ℤ → StopEnd E → ℤˣ) :
    Prop :=
  let D := Q.datum v
  let D' := Q'.datum v
  let m := Q.direction
  ∀ Z, N.IsStripSize s Z →
    let b : N.StripLabel Ω s n₀ m → _ := StripLabel.term Z
    let τ₀ := N.endSigns Ω s n₀ m Z D ρ
    let τ₀' := N.endSigns Ω s n₀ m Z D' ρ'
    N.AreStripSigns Ω s n₀ m Z (N.stripSigns Ω s n₀ m Z) ∧
    D.AreEndSigns D.massTerm ρ Z.green b (N.stripSigns Ω s n₀ m Z) τ₀ ∧
    D'.AreEndSigns D'.massTerm ρ' Z.green b (N.stripSigns Ω s n₀ m Z) τ₀' ∧
    ∀ G G' : ExactField (-o), G.form = N.form → G'.form = N.form →
      (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v = fun k y => -G'.frame k y) →
    ∀ J K, N.IsExchange s Z G G' C D.massTerm D'.massTerm J K → ∃ (τ : _) (E' : _),
      FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ)) (D.besideStrip Z D.massTerm)
        (D'.besideStrip Z D'.massTerm) J K (D.besideLimit Z D.massTerm b)
          (D'.besideLimit Z D'.massTerm b) τ₀ τ₀' τ E' ∧
      N.AreEndNumbers Ω n₀ s m r Z Q Q' v D.massTerm D'.massTerm J K E' S

variable (η : ℝ) (Q : DataPath Y) (r : ℝ)
  (ρ : (Q.opposite.datum r).Limit → (Q.opposite.datum r).Limit →
    BorderFunction (Q.opposite.datum r).spinc.pairs.jets
      (Lp PairSpace 2 (Q.opposite.datum r).metric.cylinder.volume)) (σ₀ : ℤˣ)

/-- **The signs `e` of pairs of labels** for the official signs `ρ`: they are those of the static
ends, and turns change them by the signs of `Ω`. -/
def AlignedField.ArePairSigns (e : EndLabel (E.genus + 1 - 1) → EndLabel (E.genus + 1 - 1) → ℤˣ) :
    Prop :=
  ∃ S, N.AreStopSigns Ω n₀ s r Q.opposite Q.opposite r ρ ρ 1 S ∧ ∀ x u y v k,
    IsEndLabel P n₀ x u → IsEndLabel P n₀ y v →
      S (N.liftEnd η x u, k) (N.liftEnd η y v) = Ω.endSign σ₀ (x, k) * e u v

/-- **Common signs** of ends: their signs beside one of the ends. -/
def AlignedField.IsCommonSign (e : EndLabel (E.genus + 1 - 1) → ℤˣ) : Prop :=
  ∃ e' y v, IsEndLabel P n₀ y v ∧ (v.2 : ℝ) < T ∧ (∃ s', y ∈ E.spinGenerators s' ∧
      (Q.opposite.datum 0).IsOver o s' (.refl (𝓡 3) Y ∞)) ∧
    N.HasEndCurve Ω s Q.direction (N.liftEnd η y v) ∧ N.ArePairSigns Ω n₀ s η Q r ρ σ₀ e' ∧
      ∀ u, e u = e' u v

end SeibergWitten.HeegaardPlug
