/-
Legs of exact fields that rest near a static end of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearPaths

/-!
# Resting legs

In a turn about a handle the exact field moves, and the monopoles near a generator move with it. On
some legs of this way nothing moves near the lines of the generator. We collect what the signs of
the monopoles need on such a leg.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsLine`: the line of a static end.
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsRestingLeg`: **a resting leg** which begins
  at a static end.
-/

open HeegaardFloer Manifold MonopoleFloer SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ}

/-- **The line of the static end** with the label `l`: nothing moves along it, its curve is the
reference curve, and the monopoles are near its explicit pairs. -/
structure AlignedField.StripLabel.IsLine (l : N.StripLabel Ω s n₀ m)
    {Z : StripSize (E.genus + 1 - 1)}
    (Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y) : Prop where
  isStill : Λ.IsStill
  field_eq : (Λ.surface.field 0).field = l.1.1.1.field
  curve_eq : Λ.curve = l.curve.curve
  monopole_eq (r t : ℝ) : Λ.monopole r t = l.curve.monopole r
  isNearExplicit : IsNearExplicit l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) l.curve.form
    (Λ.start.A · 0) (Λ.start.φ · 0) fun ρ => l.curve.monopole (ρ ^ 2)

/-- **A resting leg** `K` of fields in the time `[0, 1]`, which begins at the static end with the
label `l`. Over `B` nothing moves. The compact set `B₀` contains the curve of the end over the wide
strip, and the places where two copies of the plug are exchanged. The monopoles near the end move
with the leg. -/
structure AlignedField.StripLabel.IsRestingLeg (l : N.StripLabel Ω s n₀ m) (ε₁ : ℝ)
    (K : ℝ → ExactField (-o)) (B₀ B : Set Y) : Prop where
  turns_eq : l.1.2 = 0
  frame_eq : l.1.1.1.frame = (K 0).frame
  field_eq : l.1.1.1.field = (K 0).field
  isCompact : IsCompact B
  isCompact₀ : IsCompact B₀
  subset_interior : B₀ ⊆ interior B
  eventually_eq : ∀ᶠ y in 𝓝ˢ B, ∀ t ∈ Icc (0 : ℝ) 1,
    (∀ i, (K t).frame i y = (K 0).frame i y) ∧ (K t).field y = (K 0).field y
  contMDiff_field :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => (K p.1).field p.2
  eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : Y} (hy : (K t).field y = 0) : N.field y = 0
  closure_zeros_subset {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z) :
    closure {y | l.curve.curve.σ 0 y = 0 ∧ l.curve.curve.IsOverStrip Z (0, y)} ⊆ interior B₀
  closure_exchangeRoom_subset : closure (N.exchangeRoom s) ⊆ interior B₀
  hasNearPaths : F.HasNearPaths m ε₁ l.1.1.2.1.1 l.1.1.2.2 K B₀ B
  exists_le : ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
    c ≤ 1 + N.exchangeUnit (N.inFrame (K t)).field y ⬝ᵥ N.exchangeUnit (K t).field y

end SeibergWitten.HeegaardPlug
