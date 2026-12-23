/-
Wide strips over which curves at rest have bounds.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingBounds

/-!
# Bounds over a wide strip

Over a wide strip, one number bounds the operators of two curves at rest, if these curves can be
exchanged.

## Main definition

* `SeibergWitten.VortexSurface.StripSize.HasRestingBounds`: this property of a strip.

## Main result

* `SeibergWitten.VortexSurface.exists_hasRestingBounds`: **all wide strips have it.**
-/

open Filter Manifold FurtherProofs.InstantonKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- **Bounds over the strip `Z`**, whose edges are cut off by `η`: one number bounds the operators
of two curves at rest at all large scales, if both curves can be exchanged. -/
def StripSize.HasRestingBounds (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
    {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
    {Q : Partner Y g}, X.Z = ∅ →
    X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z →
    X.HasPartner he u w Z f θ (m := 0) nofun A φ Q →
    (Q.firstCopy he u w θ A φ X).HasMildChange → Q.toCurveCopy.HasMildChange →
    (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible →
    (greenOperator Z.green (.const ℝ (Q.curve.stripTerm Z 0))).IsInvertible →
    (∀ ρ t, A ρ t = A ρ 0 ∧ φ ρ t = φ ρ 0) →
      ∃ K₀, ∀ K ≥ K₀, ∀ᶠ ρ in atTop, X.HasBoundedEnds he u Z f η w (A ρ 0) (φ ρ 0) Q K ρ

/-- **All wide strips have bounds** for curves at rest. -/
theorem exists_hasRestingBounds (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η _ _ => Z.HasRestingBounds f η :=
  exists_hasBoundedEnds.{0} B hf

end SeibergWitten.VortexSurface
