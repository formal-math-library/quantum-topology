/-
Surfaces that are rigid up to finitely many clocks.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CubicChart
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatTube
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube

/-!
# Rigid surfaces

Solutions of the Seiberg-Witten equations near a surface are determined by finitely many clocks if
the surface does not move for given values of the clocks, and if the same is true for its ends. We
collect what is needed of the surface for this.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface`: these surfaces.
-/

open Complex Filter Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.MovingPath
open SeibergWitten.VortexLine SeibergWitten.VortexPosition Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*}

/-- Along the surface `Z` of the zeros of `σ` the linearised equation can be solved up to the clocks
with the weights `b i` and the one-forms `η i`, and at both ends without clocks. Each clock lies in
coordinates along the surface. Near its zeros the length of the field is of third order. Each point
of the surface is joined to one of its lines, or to the only sheet at an end of a tube that has no
sheet at the other end. The sheets in the tubes are stable. -/
structure StillSet.IsRigidSurface (N : StillSet he u J) (χ : J → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
    (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ) (V : Set Y) (Z : Set (ℝ × Y))
    (σ : ℝ → Y → ℍ[ℝ]) {n : ℕ} (b : Fin n → ℝ → ℝ) (η : Fin n → Y → Fin 3 → ℝ) : Prop where
  isInvertible : N.IsInvertible χ v T k m m' σ b η
  exists_end (ς : ℤˣ) : ∃ (v' : Y → Fin 3 → ℝ) (μ' : Y → ℝ) (σ' : Y → ℍ[ℝ]) (k' : ι → ℕ)
      (L : Set Y), (∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)) ∧
      Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) ∧ (∀ y ∈ L, ∀ i t, T i (t, 0) ≠ y) ∧
    N.HasSurface (fun _ => v') (fun _ => μ') T k' k' k' ν V (univ ×ˢ L) (fun _ _ _ => 0)
      (fun _ _ _ => 0) (fun _ => σ') ∧
    N.IsInvertible χ (fun _ => v') T k' k' k' (fun _ => σ') ![] ![]
  exists_isAxisChart (i : Fin n) : ∃ K Ψ J A, MovingPath.IsAxisChart he (N.unitField v) K
    (N.surface V Z) Ψ J ∧ IsCompact A ∧ A ⊆ N.offZeros T ∧ MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧
      (∀ p ∈ ball 0 2, ∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) ∧
        tsupport (b i) ×ˢ tsupport (η i) ⊆ Ψ '' ball 0 1 ∧ Disjoint (tsupport (η i)) N.domain
  exists_length_eq (j : J) : (N.chart j).IsCubic
  exists_isPreconnected (ε : ℝ) (hε : 0 < ε) : ∃ S : ℝ, ∀ (s : ℝ) (x : J → ℝ), S ≤ s →
    (∀ j, ∀ t ∈ Ioc 0 1, (t * x j, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length (t * x j)) →
    ∀ A, IsCompact A → A ⊆ N.offZeros T → ∃ A' ⊆ N.offZeros T, IsCompact A' ∧
      ∀ p ∈ N.surface V Z, p.2 ∈ A → ∃ C ⊆ N.surface V Z ∩ univ ×ˢ A', IsPreconnected C ∧ p ∈ C ∧
        ((∃ j t, (t, (N.chart j).toFun (x j, 0)) ∈ C) ∨ ∃ (i : ι) (ς : ℤˣ),
          (if ς = 1 then (m i, m' i) else (m' i, m i)) = (k i, k i + 1) ∧
            ∃ y ∈ (T i).image ε, ((ς : ℤ) * s, y) ∈ C)
  ne_core (p : ℝ × Y) (hp : p ∈ Z) (i : ι) (t : ℝ) : T i (t, 0) ≠ p.2
  exists_isStableTube (i : ι) : ∃ (S R : ℝ) (q q' : ℕ) (a : Fin q → ℂ → ℂ) (a' : Fin q' → ℂ → ℂ),
    (m i = k i + q' ∧ m' i = k i + q) ∧ (∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) ∧
    IsStableTube (T i).period (ν i * (T i).period) S (k i) a a' ∧ R ∈ Ioo 0 (T i).radius ∧
    (∀ c : ℂ, S < c.re → (∀ j, ‖a j c‖ ≤ R / 4) ∧ ∀ j, ‖a' j c‖ ≤ R / 4) ∧
    ∀ c x : ℂ, S < c.re → ‖x‖ < R → ((T i).flatBox (ν i) (c, x) ∈ Z ↔ ∃ j, x = a j c) ∧
      ((T i).flatBox (ν i) (-c, x) ∈ Z ↔ ∃ j, x = a' j c)

end SeibergWitten.VortexEnd
