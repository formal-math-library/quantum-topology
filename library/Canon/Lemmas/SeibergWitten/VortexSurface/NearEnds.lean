/-
Static limits of coupled operators near those of an explicit pair and its curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies

/-!
# Static ends near explicit ones

A static pair with narrow vortices is given explicitly, up to a small variation. The functions on
the wide strip of its curve are coupled to fields by their modes, up to small errors. So the static
limits of the coupled operator are near those of the explicit pair.

## Main definitions

* `SeibergWitten.VortexSurface.IsNearbyPair`: static pairs near an explicit one.
* `SeibergWitten.VortexSurface.IsNearStaticEnd`: static limits near explicit ones.
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The static pair `x` is near the explicit pair `(A, φ)`, whose vortices have the width `ρ⁻¹`. -/
def IsNearbyPair (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : Y → Fin 3 → ℝ) (τ ρ : ℝ) (A φ : Y → ℍ[ℝ])
    (x : MonopoleFloer.Field Y) : Prop :=
  ∃ U : Y → SpinorPair, IsNearbyEnd e τ ρ A φ U x ∧
    IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) fun _ => U

/-- The static limits `s` of a coupled operator are near those of the explicit pair `(A, φ)` and its
curve `X`: they belong to a nearby pair, and the couplings are the modes of `X` up to `ε`. -/
structure IsNearStaticEnd (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ)
    (v m : Y → Fin 3 → ℝ) (τ ε ρ : ℝ) (A φ : Y → ℍ[ℝ]) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (R : PathOperator H) (s : CoupledEnd (IntervalFunctions g Z.α Z.β) H) (X : WideCurve Y g) :
    Prop where
  stripTerm_eq (t : ℝ) : X.stripTerm Z t = s.β₁
  exists_isPairOperator : ∃ x, IsNearbyPair he u v m τ ρ A φ x ∧
    IsPairOperator he u ι R (.const ℝ s.β₂) (fun _ y => imQ (x.1 y)) fun _ => x.2
  isNearCoupling : X.IsNearCoupling he u Z f η 1 ε ρ (fun _ => A) (fun _ => φ) ι
    (s.n.compLpL 2 volume) (s.n'.compLpL 2 volume)

end SeibergWitten.VortexSurface
