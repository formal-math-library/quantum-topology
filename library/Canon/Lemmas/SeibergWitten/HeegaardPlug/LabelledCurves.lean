/-
Curves near exact solutions in a plug, and the static ends between which they lead.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SameEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.StripClocks

/-!
# Curves between static ends

Near a disc in a plug there are exact solutions of the monopole equations, and a holomorphic curve
with a wide strip. At both ends the curve comes to rest, and the solutions tend to the monopoles of
a static end. The solutions can be exchanged with those of each static end. We collect what the
signs of the solutions read of the curve.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsOver`: the strip has room for a static end.
* `SeibergWitten.HeegaardPlug.AlignedField.HasEnds`: the strip has room for the ends of all lifts.
* `SeibergWitten.HeegaardPlug.AlignedField.IsLabelledCurve`: **a curve between two static ends.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsEndPartner`: a static end in the exchange.
* `SeibergWitten.HeegaardPlug.AlignedField.IsLineCurve`: the curve of a line with one clock.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ}

/-- The wide strip `Z` has room for the reference curve of the label `l`. -/
def AlignedField.StripLabel.IsOver (Z : StripSize (E.genus + 1 - 1)) (l : N.StripLabel Ω s n₀ m) :
    Prop :=
  ∃ k, Z.toStripBounds.IsAtLeast k ∧ N.IsEndCurve Ω s k m l.1.1 l.curve

variable (N Ω s)

/-- **The wide strip `Z` has room for the reference curves** of all lifts with the bound `n₀`, over
the generators in the class of the data `Q`. Their frame is that of `N`. -/
def AlignedField.HasEnds (η : ℝ) (n₀ : ℕ) (Q : DataPath Y) (Z : StripSize (E.genus + 1 - 1)) :
    Prop :=
  ∀ (t : Manifold.VectorFieldClass (𝓡 3) Y) (x : E.Generator) (u : EndLabel (E.genus + 1 - 1)),
    x ∈ E.spinGenerators t → (Q.opposite.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) →
    IsEndLabel P n₀ x u → u.2 < T → (N.liftEnd η x u).1.frame = N.frame ∧
      ∃ k, Z.toStripBounds.IsAtLeast k ∧ N.IsEndCurve Ω s k Q.direction (N.liftEnd η x u)
        (N.endCurve Ω s Q.direction (N.liftEnd η x u))

/-- **The curve `X` near the solutions `z` leads from the static end `l` to the static end `l'`**,
over the wide strip `Z`. It comes to rest at the static curves `X₀` and `X₁`. The one-form moves in
the direction `v`. (`G`: columns, `W`: clocks.) -/
structure AlignedField.IsLabelledCurve (Z : StripSize (E.genus + 1 - 1))
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) {i k : ℕ} (θ : ℝ → Y → ℝ)
    (G : Fin i → ℝ → ℝ → Y → SpinorPair) (W : Fin k → ℝ → Y → SpinorPair)
    (A' φ : ℝ → ℝ → Y → ℍ[ℝ]) (z : ℝ → ℝ → MonopoleFloer.Field Y) (l l' : N.StripLabel Ω s n₀ m)
    (X₀ X₁ X : WideCurve Y (E.genus + 1 - 1)) : Prop where
  frame_eq : l.1.1.1.frame = e ∧ l'.1.1.1.frame = e
  isOver : l.IsOver Z ∧ l'.IsOver Z
  exists_line : ∃ Λ : N.PlugLine s Z vortexProfile he u,
    Λ.curve = X ∧ Λ.start.A = A' ∧ Λ.start.φ = φ
  hasLine : X.HasLine he u Z vortexProfile θ G (fun _ => W) A' φ fun ρ => z (ρ ^ 2)
  isEnd_start : X.IsEnd he u Z (-1) X₀
  isEnd_end : X.IsEnd he u Z 1 X₁
  hasSameEnd_start : X₀.HasSameEnd he u Z (l.curve.curve.turned (N.wholeTurn l.1.2))
  hasSameEnd_end : X₁.HasSameEnd he u Z (l'.curve.curve.turned (N.wholeTurn l'.1.2))
  tendsto_direction (y : Y) : Tendsto (v · y) atBot (𝓝 (N.exchangeUnit l.curve.form y)) ∧
    Tendsto (v · y) atTop (𝓝 (N.exchangeUnit l'.curve.form y))
  tendsToField : ∀ᶠ r in atTop, ∃ γ ∈ gaugeGroup Y, ∃ γ' ∈ gaugeGroup Y,
    TendsToField e atBot (z r) (gaugeField he u γ (l.curve.monopole r)) ∧
      TendsToField e atTop (z r) (gaugeField he u γ' (l'.curve.monopole r))

/-- **The partner `Q` is the static end `l₀`**, in the exchange with the matrix `C₀`, over the wide
strip `Z`. The first copy has the pairs `A'`, `φ`. The fields at rest of both copies are `K` and
`K'`. -/
structure AlignedField.IsEndPartner (Z : StripSize (E.genus + 1 - 1))
    (C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ) (K K' : ExactField (-o))
    (A' φ : ℝ → ℝ → Y → ℍ[ℝ]) (l₀ : N.StripLabel Ω s n₀ m) (Q : Partner Y (E.genus + 1 - 1)) :
    Prop where
  turns_eq : l₀.1.2 = 0
  isExchangeScale : N.IsExchangeScale s Z
  isOver : l₀.IsOver Z
  frame_eq : Q.frame = l₀.1.1.1.frame
  field_eq (y : Y) : Q.field y = l₀.1.1.1.vector (m y) y
  curve_eq : Q.curve = l₀.curve.curve
  turn_eq (t : ℝ) : Q.turn t = N.exchangeUnit l₀.curve.form
  monopole_eq (ρ : ℝ) : Q.monopole ρ = l₀.curve.monopole (ρ ^ 2)
  isNearExplicit : IsNearExplicit Q.isFrame Q.field l₀.curve.form (Q.form · 0) (Q.spinor · 0)
    Q.monopole
  exists_line : ∃ Λ : N.PlugLine s Z vortexProfile Q.isFrame Q.field, Λ.IsStill ∧
    Λ.curve = Q.curve ∧ Λ.start.A = Q.form ∧ Λ.start.φ = Q.spinor ∧ Λ.turn = Q.turn
  first_eq : Q.first = N.exchangeSide s C₀ (-1) K Q.form Q.spinor
  second_eq : Q.toExchangeSide = N.exchangeSide s C₀ᵀ 1 K' A' φ

/-- **The curve `X` of a line with one clock** `w' η'`. The equation on the strip with the clock has
the sign `ς`. The clock lives over the places `T'`. The line can be exchanged with all static ends
over the strip in the frame of `N`. -/
structure AlignedField.IsLineCurve (Z : StripSize (E.genus + 1 - 1))
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w' : ℝ → ℝ) (η' : Y → Fin 3 → ℝ) (T' : Set ℂ)
    (θ : ℝ → Y → ℝ) (A' φ : ℝ → ℝ → Y → ℍ[ℝ]) (z : ℝ → ℝ → MonopoleFloer.Field Y)
    (l l' : N.StripLabel Ω s n₀ m) (ς : ℤ) (X : WideCurve Y (E.genus + 1 - 1)) : Prop where
  exists_isLabelledCurve : ∃ v X₀ X₁, N.IsLabelledCurve Ω s Z N.isFrame u v (i := 0) (k := 1) θ
      nofun (fun _ => clockField N.isFrame w' η') A' φ z l l' X₀ X₁ X ∧
    ∀ l₀ : N.StripLabel Ω s n₀ m, l₀.1.2 = 0 → l₀.IsOver Z → l₀.1.1.1.frame = N.frame →
      ∃ Q, N.IsEndPartner Ω s Z 1 N.toExactField N.toExactField A' φ l₀ Q ∧
        X.HasPartner N.isFrame u v Z vortexProfile θ (m := 0) nofun A' φ Q
  exists_isClock : ∃ θ', X.IsClock N.isFrame u Z.A w' η' T' θ' ∧
    ∀ σ₁, N.AreStripSigns Ω s n₀ m Z σ₁ →
      let S := clockOperator Z.green (X.stripTerm Z) (Z.clock θ')
      S.IsInvertible ∧ σ₁ l l' (S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) = ς

/-- The places `Z₁` are inside the strip `Z`, and they are not in the closure of `T'`. -/
def _root_.SeibergWitten.VortexSurface.StripSize.ArePlaces {g : ℕ} (Z : StripSize g)
    (Z₁ T' : Set ℂ) : Prop :=
  Z₁.Finite ∧ (∀ z ∈ Z₁, z.re ∈ Ioo Z.ℓ (1 - Z.ℓ)) ∧ ∃ r > 0, Disjoint T' (Metric.thickening r Z₁)

end SeibergWitten.HeegaardPlug
