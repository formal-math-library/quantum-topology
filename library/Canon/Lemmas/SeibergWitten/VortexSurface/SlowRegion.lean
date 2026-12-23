/-
Regions where a field changes slowly along a family of planes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Regions with slow directions

We collect what is known about a field on a region where it changes slowly along planes: the spinor
is large where a weight is, and slow test fields satisfy two estimates along the planes. If a field
is such a field on each set of a finite cover, up to bounded terms and changes of gauge, then there
are uniform estimates for solutions of the Seiberg-Witten equations in its neighbourhood.

## Main definitions

* `SeibergWitten.VortexSurface.planeDeriv`: derivatives along planes.
* `SeibergWitten.VortexSurface.IsSlowRegion`: the regions.
* `SeibergWitten.VortexSurface.HasSlowCover`: the covers.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivative of `f` along the component of `unit k` in the planes `m`. -/
def planeDeriv (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → Y → W) (k : Fin 4) (t : ℝ) (y : Y) : W :=
  pathDeriv e f t y (betaPart (v t y) (m t y) (unit k))

variable [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y)) (K ρ : ℝ)
  (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ)

/-- On `Ω` the field changes slowly along the planes `m`, the spinor is large where the weight `w`
is, and the linearised equations without the field control the derivatives of slow variations along
the planes, and their norm with exponent four. -/
structure IsSlowRegion : Prop where
  contMDiff_plane : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  contMDiff_weight : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w p.1 p.2
  isSlowAlong : IsSlowAlong he u v m Ω K ρ A φ
  hasMass : HasMass Ω K ρ φ e
  isMassiveWeight : IsMassiveWeight he u Ω K ρ A φ w
  pathMean_planeDeriv_le (V : ℝ → Y → SpinorPair) (k : Fin 4) (hV : IsTestField Ω V)
    (hs : ∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) :
    pathMean e (planeDeriv e v m V k) ≤
      K * (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
        (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) + pathMean e V)
  pathFour_sq_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Ω V)
    (hs : ∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) :
    pathFour e V ^ 2 ≤
      K * (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
        (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) + pathMean e V) *
          (pathMeanOne e V + ρ * pathMean e V)

/-- At most `K` regions with slow directions cover the product. On each of them the field differs by
at most `K` from a field that changes slowly along planes, up to a change of gauge. -/
def HasSlowCover : Prop :=
  ∃ (n : ℕ) (χ θ w : Fin n → ℝ → Y → ℝ) (Ω : Fin n → Set (ℝ × Y)) (m : Fin n → ℝ → Y → Fin 3 → ℝ)
    (A' φ' : Fin n → ℝ → Y → ℍ[ℝ]), n ≤ K ∧ (∀ t y, ∑ i, χ i t y ^ 2 = 1) ∧ ∀ i,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ i p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ i p.1 p.2) ∧
      tsupport (fun p : ℝ × Y => χ i p.1 p.2) ⊆ Ω i ∧
      (∀ t y j, |pathDeriv e (χ i) t y (unit j)| ≤ K) ∧
      IsSlowRegion he u v (m i) (Ω i) K ρ (A' i) (φ' i) (w i) ∧
      ∀ t y, (t, y) ∈ Ω i → ‖A t y - 2 * pathGradient e (θ i) t y - A' i t y‖ ≤ K ∧
        ‖spinorSMul (direction he u y) (Complex.exp (θ i t y * Complex.I)) (φ t y) - φ' i t y‖ ≤ K

end SeibergWitten.VortexSurface
