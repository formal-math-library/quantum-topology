/-
The explicit pairs near a surface are approximate solutions for its wide curve.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# The class of the explicit pairs of a line

Estimates on a wide strip hold for a class of approximate solutions near its curve. For a line near
a surface we take all explicit pairs which are as near the surface as those of the line. So the
estimates hold for both ends of a segment of explicit pairs, too.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.LineStart.IsStart`: the class.
* `SeibergWitten.VortexEnd.StillSet.LineStart.HasClass`: the estimates hold for it.
-/

open Filter FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n g l : ℕ} {N : StillSet he u J} {f : ℂ → ℝ}
  {ε : ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
  {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
  {z : ℝ → ℝ → MonopoleFloer.Field Y}

variable (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z)

/-- The pair `(A, φ)` is as near the surface as those of the line `s`, up to the distance `δ` at the
scale `ρ`. -/
def StillSet.LineStart.IsStart (ε₁ δ ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ s.S s.l s.r δ ε ε₁ s.K f s.σ s.P s.B a a' A φ

/-- **The explicit pairs near the surface of the line `s` are approximate solutions for the curve
`X`** with the numbers `Z` and the further columns `G`, up to the ends of its strip. Where `θ` is
not zero, the curve is far from the places which are left out. -/
def StillSet.LineStart.HasClass (Z : StripSize g) (θ : Y → ℝ) (G : Fin l → ℝ → ℝ → Y → SpinorPair)
    (X : WideCurve Y g) : Prop :=
  ∃ (ε₁ : ℝ) (Z₀ : Set (ℝ × Y)) (c : ℝ → Y → ℝ),
    X.IsStartClass he u (1 / 2) f Z.K₁ Z.r Z.q Z.q' Z₀ G (s.IsStart ε₁) ∧
    X.HasEndBound he u (1 / 2) f Z.ends Z.r Z.p₁ Z.q' c G (s.IsStart ε₁) ∧
    (∀ t y, X.σ t y = 0 → θ y ≠ 0 → (t, y) ∈ Z₀) ∧
    ∀ᶠ ρ in atTop, s.IsStart ε₁ (s.C / ρ) ρ (s.A ρ) (s.φ ρ)

end SeibergWitten.VortexEnd
