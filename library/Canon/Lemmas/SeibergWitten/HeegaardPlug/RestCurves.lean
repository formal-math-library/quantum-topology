/-
The curves of lines without clocks beside a static end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledCurves

/-!
# Curves of lines without clocks

Solutions of the monopole equations that move slowly from one static end to another one have no
clocks and no further columns. We collect what their sign reads of their curve, if they are
exchanged with a static end of a second copy of the plug.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsRestCurve`: **the curve of such a line.**
-/

open HeegaardFloer Manifold FurtherProofs.InstantonKnot SeibergWitten.VortexSurface Set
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

/-- **The curve `X` of the solutions `z` leads from the static end `l` to the static end `l'`**
without columns and clocks. It can be exchanged with the static end `l₀` by the matrix `C₀`, and its
equation on the strip `Z` has the sign one. -/
structure AlignedField.IsRestCurve (N : AlignedField F A H P ν ε δ μ B)
    (Ω : StripSigns E or P ν δ₀) (s : FineScale w d) {n₀ : ℕ} {m : Y → Fin 3 → ℝ}
    (Z : StripSize (E.genus + 1 - 1)) {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y)
    (C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ)
    (z : ℝ → ℝ → MonopoleFloer.Field Y) (l l' l₀ : N.StripLabel Ω s n₀ m)
    (X : WideCurve Y (E.genus + 1 - 1)) : Prop where
  eq_empty : X.Z = ∅
  exists_partner : ∃ (v : ℝ → Y → Fin 3 → ℝ) (θ : ℝ → Y → ℝ) (A' φ : ℝ → ℝ → Y → ℍ[ℝ])
    (X₀ X₁ : WideCurve Y _) (Q : Partner Y _),
      N.IsLabelledCurve Ω s Z he u v (i := 0) (k := 0) θ nofun nofun A' φ z l l' X₀ X₁ X ∧
      N.IsEndPartner Ω s Z C₀ (N.inFrame l.1.1.1) (N.inFrame l₀.1.1.1) A' φ l₀ Q ∧
      X.HasPartner he u v Z vortexProfile θ (m := 0) nofun A' φ Q
  strip_sign {σ₁} (h : N.AreStripSigns Ω s n₀ m Z σ₁) :
    let S := greenOperator Z.green (X.stripTerm Z)
    S.IsInvertible ∧ σ₁ l l' (withoutBorder S) = 1

end SeibergWitten.HeegaardPlug
