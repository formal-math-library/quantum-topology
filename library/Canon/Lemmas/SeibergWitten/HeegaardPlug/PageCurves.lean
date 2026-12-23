/-
The curves of pages in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledCurves
import Canon.Lemmas.SeibergWitten.VortexEnd.ClockModes

/-!
# The curves of pages

Near a generator and a page of the plug there are exact solutions with two clocks. Their holomorphic
curve is at rest over the wide strip. We collect what the signs of the solutions read of it.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCurve`: the curve of a line with two clocks.
-/

open HeegaardFloer Manifold MonopoleFloer SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀) (s : FineScale w d)
  {n₀ : ℕ} {m : Y → Fin 3 → ℝ}

/-- **The curve `X` of a line with two clocks** over the generator of the static end `l`. The clocks
`w' i` and `η' i` have modes in their place. The line can be exchanged with all static ends over the
strip in the frame of `N`. -/
structure AlignedField.IsPageCurve (Z : StripSize (E.genus + 1 - 1))
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w' : Fin 2 → ℝ → ℝ) (η' : Fin 2 → Y → Fin 3 → ℝ)
    (θ : ℝ → Y → ℝ) (A' φ : ℝ → ℝ → Y → ℍ[ℝ]) (z : ℝ → ℝ → MonopoleFloer.Field Y)
    (l l' : N.StripLabel Ω s n₀ m) (X : WideCurve Y (E.genus + 1 - 1)) : Prop where
  eq_empty : X.Z = ∅
  potential_eq (q : ℝ × ℝ) (hq : q ∈ HeegaardFloer.strip) :
    X.S q = Ω.restPotential (ε * δ) ε μ l.1.1.2.1 q.1
  disjoint_tsupport (i : Fin 2) : Disjoint (tsupport (η' i)) A
  exists_isLabelledCurve : ∃ G v X₀ X₁, AreClockModes N.isFrame u v w' η' A' φ G ∧
    N.IsLabelledCurve Ω s Z N.isFrame u v θ G (fun i => clockField N.isFrame (w' i) (η' i)) A' φ z l
      l' X₀ X₁ X ∧
    ∀ l₀ : N.StripLabel Ω s n₀ m, l₀.1.2 = 0 → l₀.IsOver Z → l₀.1.1.1.frame = N.frame →
      ∃ Q, N.IsEndPartner Ω s Z 1 N.toExactField N.toExactField A' φ l₀ Q ∧
        X.HasPartner N.isFrame u v Z vortexProfile θ G A' φ Q

end SeibergWitten.HeegaardPlug
