/-
Solutions of the Seiberg-Witten equations near holomorphic surfaces, for fields that move.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetChart

/-!
# Surfaces that come to rest and solutions near them

The zeros of solutions of the Seiberg-Witten equations with a large perturbation tend to a surface
that is holomorphic for the direction of the perturbation. We describe surfaces that come to rest at
both ends, and the displacement of the zeros from them.

## Main definitions

* `SeibergWitten.MovingPath.IsSteadySurface`: holomorphic surfaces that come to rest.
* `SeibergWitten.MovingPath.HasDisplacement`: sets that are nearly a moved surface.
* `SeibergWitten.MovingPath.IsNormalSolutionOver`, `SeibergWitten.MovingPath.IsTangentOver`: vector
  fields along a surface.
* `SeibergWitten.MovingPath.CountsOneOver`: solutions with simple zeros along a surface.
* `SeibergWitten.MovingPath.HaveBoundsOver`: solutions of the expected size.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The length of the field `W`, as a multiple of `r`. -/
def fieldLength (r : ℝ) (W : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : ℝ := √(W t y ⬝ᵥ W t y) / r

/-- The direction of the field `W`. -/
def fieldDirection (W : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : Fin 3 → ℝ :=
  (√(W t y ⬝ᵥ W t y))⁻¹ • W t y

/-- The zeros of the part of the path `z` along the vacuum of the perturbation `W`. -/
def zeroSet (W : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) : Set (ℝ × Y) :=
  {p | alphaField he u (fieldDirection W) z p.1 p.2 = 0}

/-- Over `A` the points of `Z` are within `H` of `S`. Distances are measured by the map `κ`. -/
def IsNearOver {N : ℕ} (κ : Y → EuclideanSpace ℝ (Fin N)) (A : Set Y) (H : ℝ) (Z S : Set (ℝ × Y)) :
    Prop :=
  ∀ p ∈ Z, p.2 ∈ A → ∃ q ∈ S, dist (p.1, κ p.2) (q.1, κ q.2) ≤ H

/-- Over `O` the surface `S` is holomorphic for the direction `d` of a field. At the ends both come
to rest: they tend to `d' ς` and to the product of the line with the curve `L ς`. -/
structure IsSteadySurface (d : ℝ → Y → Fin 3 → ℝ) (S : Set (ℝ × Y)) (O : Set Y)
    (d' : ℤˣ → Y → Fin 3 → ℝ) (L : ℤˣ → Set Y) : Prop where
  isOpen : IsOpen O
  continuousAt (p : ℝ × Y) (hp : p.2 ∈ O) : ContinuousAt (fun p : ℝ × Y => d p.1 p.2) p
  tendsto (ς : ℤˣ) (y : Y) (hy : y ∈ O) :
    Tendsto (fun p : ℝ × Y => d ((ς : ℤ) * p.1) p.2) (atTop ×ˢ 𝓝 y) (𝓝 (d' ς y))
  mem_of_mem_closure (p : ℝ × Y) (hp : p ∈ closure S) (hO : p.2 ∈ O) : p ∈ S
  eventually_notMem (ς : ℤˣ) (y : Y) (hO : y ∈ O) (hy : y ∉ L ς) :
    ∀ᶠ p in atTop ×ˢ 𝓝 y, (((ς : ℤ) * p.1, p.2) : ℝ × Y) ∉ S
  exists_isAxisChart (A : Set Y) (hA : IsCompact A) (hO : A ⊆ O) : ∃ (K : ℝ) (A' : Set Y),
    IsCompact A' ∧ A' ⊆ O ∧ ∀ p ∈ S, p.2 ∈ A → ∃ Ψ J, Ψ 0 = p ∧ IsAxisChart he d K S Ψ J ∧
      MapsTo Ψ (ball 0 2) (univ ×ˢ A')
  exists_tendstoAxisChart (ς : ℤˣ) (y : Y) (hO : y ∈ O) (hy : y ∈ L ς) (a : ℕ → ℝ)
    (ha : Tendsto (fun n => (ς : ℤ) * a n) atTop atTop) : ∃ Ψ Ψ', Ψ' 0 = (0, y) ∧
      TendstoAxisChart he (fun n t => d (t + a n)) (fun _ => d' ς) (fun n => raise (a n) ⁻¹' S)
        (univ ×ˢ L ς) Ψ Ψ'

/-- Over `O` the vector field `V` along the surface `Z` solves the linearised equation of
holomorphic curves for the direction `v` of a field. -/
def IsNormalSolutionOver (v : ℝ → Y → Fin 3 → ℝ) (Z : Set (ℝ × Y)) (O : Set Y)
    (V : ℝ × Y → ℍ[ℝ]) : Prop :=
  ∀ p ∈ Z, p.2 ∈ O → ∃ K Ψ J g, Ψ 0 = p ∧ IsAxisChart he v K Z Ψ J ∧ IsNormalFunction he Ψ J V g

/-- Over `O` the vector field `V` is tangent to the surface `Z`. -/
def IsTangentOver (v : ℝ → Y → Fin 3 → ℝ) (Z : Set (ℝ × Y)) (O : Set Y) (V : ℝ × Y → ℍ[ℝ]) : Prop :=
  ∀ p ∈ Z, p.2 ∈ O → ∃ K Ψ J a, Ψ 0 = p ∧ IsAxisChart he v K Z Ψ J ∧
    boxQuaternion he Ψ 0 (a, 0) = V p

/-- Over `O` the sets `S n` are the surfaces `Z n`, moved by nearly `δ n • V`. Here `V` is a vector
field along the limit `Z'` of these surfaces. -/
def HasDisplacement (v : ℕ → ℝ → Y → Fin 3 → ℝ) (v' : ℝ → Y → Fin 3 → ℝ) (Z S : ℕ → Set (ℝ × Y))
    (Z' : Set (ℝ × Y)) (O : Set Y) (δ : ℕ → ℝ) (V : ℝ × Y → ℍ[ℝ]) : Prop :=
  ∀ p ∈ Z', p.2 ∈ O → ∃ K Ψ J Ψ' J' g, Ψ' 0 = p ∧ IsNormalFunction he Ψ' J' V g ∧
    IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g

/-- In the coordinates `Ψ` the function `q` is a unit section of the line bundle of the vacuum of
the perturbation `W`. -/
def IsUnitSection (W : ℝ → Y → Fin 3 → ℝ) (Ψ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]) : Prop :=
  ContDiffOn ℝ ∞ q (ball 0 2) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
    imQ (fieldDirection W (Ψ p).1 (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)

/-- The number of zeros of the solution `z` on the disc `{0} × ℂ` in the coordinates `Ψ`. -/
def discCount (r : ℝ) (W : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (Ψ : ℂ × ℂ → ℝ × Y)
    (q : ℂ × ℂ → ℍ[ℝ]) : ℝ :=
  ∫ x in ball 0 1, windingForm
    (fieldCoordinate he u (fieldLength r W) (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Ψ q)
      (lineConnection he u (fun t => (z t).1) Ψ q) (0, x) ![(0, 1), (0, I)]

/-- On discs across the surface `S` over compact subsets of `O` the zeros of the solutions `z n`
for the perturbations `W n` count one. -/
def CountsOneOver (r : ℕ → ℝ) (W : ℕ → ℝ → Y → Fin 3 → ℝ) (d : ℝ → Y → Fin 3 → ℝ) (S : Set (ℝ × Y))
    (O : Set Y) (z : ℕ → ℝ → MonopoleFloer.Field Y) : Prop :=
  ∀ (A : Set Y) (K : ℝ), IsCompact A → A ⊆ O → ∀ᶠ n in atTop, ∀ Ψ J q, IsAxisChart he d K S Ψ J →
    MapsTo Ψ (ball 0 2) (univ ×ˢ A) → IsUnitSection he u (W n) Ψ q →
      discCount he u (r n) (W n) (z n) Ψ q = 1

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Over compact subsets of `O` the solutions `z j n` for the perturbations `W n` have the expected
size, and the mass of their zeros is bounded. There the direction of `W n` is near `d`. -/
def HaveBoundsOver (r : ℕ → ℝ) (W : ℕ → ℝ → Y → Fin 3 → ℝ) (d : ℝ → Y → Fin 3 → ℝ) (O : Set Y)
    {ι : Type*} (z : ι → ℕ → ℝ → MonopoleFloer.Field Y) : Prop :=
  ∀ A, IsCompact A → A ⊆ O → ∃ κ : ℝ, ∀ᶠ n in atTop, ∃ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ),
    (∀ t, ∀ y ∈ A, W n t y = (r n * l t y) • v t y ∧ IsFieldAt e κ l v t y ∧
      r n * ‖v t y - d t y‖ ≤ κ) ∧
    ∀ j, let z' (t : ℝ) : MonopoleFloer.Field Y := ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
      (∀ t, ∀ y ∈ A, IsBoundedAt he u l v κ (r n) z' t y) ∧
      ∀ s, ∫ p in Icc s (s + 1) ×ˢ A, r n * |defect l z' p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ κ

end SeibergWitten.MovingPath
