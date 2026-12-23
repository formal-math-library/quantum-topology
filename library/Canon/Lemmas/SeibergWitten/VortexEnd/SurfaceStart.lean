/-
Approximate solutions of the Seiberg-Witten equations along surfaces, for fields with zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm
import Canon.Lemmas.SeibergWitten.ZeroLine.FlatLine
import Canon.Lemmas.SeibergWitten.ZeroLine.Region

/-!
# Approximate solutions along surfaces

The perturbation of the Seiberg-Witten equations is a large multiple of a field that moves in time
and has zeros. In a closed set that contains the zeros nothing moves. Off this set the field is a
positive multiple of a unit field, and an approximate solution has vortices along the zeros of a
section. In the set it is the vacuum of the field, or near the solutions on the planes across a
line.

## Main definitions

* `SeibergWitten.VortexEnd.FlatChart`: coordinates near a zero of a field.
* `SeibergWitten.VortexEnd.StillSet`: sets where nothing moves.
* `SeibergWitten.VortexEnd.StillSet.IsSlow`: fields that change slowly along the lines.
* `SeibergWitten.VortexEnd.StillSet.IsContinued`, `SeibergWitten.VortexEnd.StillSet.IsJoined`:
  sections that continue the vacuum of such a set.
* `SeibergWitten.VortexEnd.StillSet.IsPerturbation`: the perturbations of the equations.
* `SeibergWitten.VortexEnd.StillSet.HasSurface`: surfaces that end in such a set.
* `SeibergWitten.VortexEnd.StillSet.IsZeroField`: static solutions near a zero.
* `SeibergWitten.VortexEnd.IsSurfaceStart`: the approximate solutions.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Chart

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- Flat coordinates near a line on which the component of the field `F` across the line vanishes,
with a region that is well inside their domain. -/
structure FlatChart (F : Y → Fin 3 → ℝ) where
  /-- The direction of the line. -/
  line : Fin 3 → ℝ
  /-- A direction across the line. -/
  side : Fin 3 → ℝ
  /-- The direction of the spinors. -/
  spin : Fin 3 → ℝ
  /-- A unit quaternion that turns the direction of the spinors to the line. -/
  turn : ℍ[ℝ]
  /-- The domain of the coordinates. -/
  source : Set (ℝ × ℂ)
  /-- The coordinates. -/
  toFun : ℝ × ℂ → Y
  /-- The rate at which the field grows across the line. -/
  rate : ℂ
  /-- The component of the field along the line. -/
  length : ℝ → ℝ
  /-- A smaller region. -/
  region : Set (ℝ × ℂ)
  isFlatLine : IsFlatLine he u line side spin turn source toFun rate length F
  isOpen_region : IsOpen region
  isCompact_closure : IsCompact (closure region)
  closure_subset : closure region ⊆ source
  neg_mem (t : ℝ) (z : ℂ) (h : (t, z) ∈ region) : (t, -z) ∈ region

variable {he u} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- The unit spinor whose parts are the normal section of the line. -/
def FlatChart.spinor : ℍ[ℝ] := -(imQ Z.side * Z.turn * lineValue Z.spin (Z.rate / ‖Z.rate‖))

variable (he u)

/-- A closed set where a field `field` does not move. Near the zeros of the field there are flat
coordinates. The set `core` covers the rest, and on it the field has the vacuum `vacuum`. -/
structure StillSet (J : Type*) where
  /-- The closed set. -/
  carrier : Set Y
  /-- The field. -/
  field : Y → Fin 3 → ℝ
  /-- The coordinates near the zeros. -/
  chart : J → FlatChart he u field
  /-- A set on which the field has no zeros. -/
  core : Set Y
  /-- The vacuum. -/
  vacuum : Y → ℍ[ℝ]
  isClosed_carrier : IsClosed carrier
  isCompact_core : IsCompact core
  carrier_subset : carrier ⊆ interior core ∪ ⋃ j, (chart j).toFun '' (chart j).region
  disjoint : Pairwise fun i j =>
    Disjoint ((chart i).toFun '' (chart i).source) ((chart j).toFun '' (chart j).source)
  exists_pow_le (j : J) : ∃ (n : ℕ) (C : ℝ), ∀ p ∈ closure (chart j).region,
    |p.1| ^ n ≤ C * |(chart j).length p.1|
  eventually_vacuum : ∀ᶠ y in 𝓝ˢ core, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ field y ∧
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ vacuum y ∧ vacuum y ≠ 0 ∧
      vacuum y * imQ (direction he u y) * star (vacuum y) = imQ (field y)
  eventually_eq_smul (j : J) : ∀ᶠ y in 𝓝ˢ core, y ∈ (chart j).toFun '' (chart j).source →
    ∃ (v : Fin 3 → ℝ) (l r : ℝ), 0 < l ∧ 0 < r ∧ v ⬝ᵥ v = 1 ∧ field y = l • v ∧
      vacuum y = r • alphaPart v (direction he u y) (chart j).spinor

end Chart

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} (N : StillSet he u J)

/-- The points of the flat coordinates and of the core. -/
def StillSet.domain : Set Y := N.core ∪ ⋃ j, (N.chart j).toFun '' closure (N.chart j).region

/-- Along the lines the field changes slowly, compared with its growth across them. -/
def StillSet.IsSlow (δ : ℝ) : Prop :=
  ∀ j, (∀ t, |deriv (N.chart j).length t| ≤ δ * ‖(N.chart j).rate‖) ∧
    ∀ p ∈ closure (N.chart j).region, (N.chart j).toFun p ∉ interior N.carrier \ N.core →
      (N.chart j).length p.1 * |deriv (N.chart j).length p.1| ≤
        δ * (‖(N.chart j).rate‖ ^ 2 * ‖p.2‖)

/-- Off the set `V` the section `σ` of the line bundle `v σ = σ n` continues the vacuum of `N`. In
the flat coordinates the field is `μ v` there, and `σ` is the normal section of the line. -/
structure StillSet.IsContinued (V : Set Y) (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) : Prop where
  exists_vacuum_eq : ∃ c > 0, ∀ᶠ y in 𝓝ˢ (N.core \ V), ∀ t, c ≤ ‖σ t y‖ ∧
    N.vacuum y = (√(μ t y) / ‖σ t y‖) • σ t y
  eventually_eq (j : J) (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region)
    (hV : (N.chart j).toFun p ∉ V) : ∀ᶠ y in 𝓝 ((N.chart j).toFun p), ∀ t,
      N.field y = μ t y • v t y ∧
      σ t y = ‖(N.chart j).rate‖⁻¹ • alphaPart (v t y) (direction he u y) (N.chart j).spinor

/-- The normal section `σ` with the one-form `P` and the spinor `B` continues the vacuum of `N` off
the set `V`. -/
structure StillSet.IsJoined (V : Set Y) (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ)
    (σ P B : ℝ → Y → ℍ[ℝ]) : Prop extends N.IsContinued V v μ σ where
  eventually_spinor_eq (j : J) (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region)
    (hV : (N.chart j).toFun p ∉ V) : ∀ᶠ y in 𝓝 ((N.chart j).toFun p), ∀ t, P t y = 0 ∧
      B t y = (2 * ‖(N.chart j).rate‖) • betaPart (v t y) (direction he u y) (N.chart j).spinor

/-- The perturbation `w` is that of the field `μ v` and of the field of `N`, up to `δ`. -/
structure StillSet.IsPerturbation (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ) (κ ρ δ : ℝ)
    (b : Y → Fin 3 → ℝ) (w : ℝ → Y → Fin 3 → ℝ) : Prop where
  continuous : Continuous fun p : ℝ × Y => w p.1 p.2
  norm_sub_le (t : ℝ) (y : Y) (hy : y ∉ interior N.carrier) :
    ‖w t y - ((2 * κ * ρ ^ 2 * μ t y) • v t y - b y)‖ ≤ δ
  norm_sub_field_le (t : ℝ) (y : Y) (hy : y ∈ N.domain) :
    ‖w t y - (2 * κ * ρ ^ 2) • N.field y‖ ≤ δ

/-- Off the closed set `V`, which is inside of the set of `N`, the section `σ` has zeros along a
surface. There the field is `μ v`, and at the zeros it has the length one. Near the lines of the
coordinates `v` is their direction. -/
structure StillSet.HasSurface {ι : Type*} (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ)
    (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ) (V : Set Y) (Z : Set (ℝ × Y))
    (a : (i : ι) → Fin (m i) → ℂ → ℂ) (a' : (i : ι) → Fin (m' i) → ℂ → ℂ)
    (σ : ℝ → Y → ℍ[ℝ]) : Prop
    extends IsSurfaceSection he u v T k m m' ν V Z a a' σ, N.IsContinued V v μ σ where
  isClosed : IsClosed V
  subset_interior : V ⊆ interior N.carrier
  isSteady_length : IsSteady e μ
  exists_pos : ∃ c > 0, ∀ t y, c ≤ μ t y
  exists_abs_sub_le : ∃ M, ∀ t, ∀ y ∉ V, |μ t y - 1| ≤ M * ‖σ t y‖ ^ 2
  isAdapted (i : ι) (t : ℝ) : (T i).IsAdapted he u (v t) 0
  length_eq_one (i : ι) (t : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : μ t (T i p) = 1
  disjoint_tube : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)
  disjoint_domain (i : ι) : Disjoint (V ∪ N.domain) ((T i).image (T i).radius)
  exists_norm_sub_line_le : ∃ M, ∀ j, ∀ p ∈ closure (N.chart j).region,
    (N.chart j).toFun p ∉ interior N.core → ∀ᶠ q in 𝓝 p, ∀ t,
      ‖v t ((N.chart j).toFun q) - (N.chart j).line‖ ≤ M * ‖q.2‖

/-- In the flat coordinates number `j` the static pair `(A, φ)` solves the equations. It is near the
solutions on the planes, the vacuum and the explicit field along the zeros of `σ`. -/
structure StillSet.IsZeroField (j : J) (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ) (κ ρ ε C : ℝ)
    (f : ℂ → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (A φ : Y → ℍ[ℝ]) : Prop where
  exists_isNearSlices : ∃ g, IsNearSlices he u (N.chart j).line (N.chart j).side
    (N.chart j).spin (N.chart j).turn (N.chart j).region (N.chart j).toFun κ ε
    (ρ ^ 2 * (N.chart j).rate) (fun t => ρ ^ 2 * (N.chart j).length t) g (fun _ => A) fun _ => φ
  contMDiffAt (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A ((N.chart j).toFun p) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ((N.chart j).toFun p)
  norm_le (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region) :
    ‖A ((N.chart j).toFun p)‖ ≤ C * ρ ∧ ‖φ ((N.chart j).toFun p)‖ ≤ C * ρ
  pathError_eq_zero (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region) :
    pathError he u (fun _ y => (2 * κ * ρ ^ 2) • N.field y) (fun _ => A) (fun _ => φ) 0
      ((N.chart j).toFun p) = 0
  norm_sub_vacuum_le (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region)
    (hy : (N.chart j).toFun p ∈ N.core) : let y := (N.chart j).toFun p
    ‖A y - harmonicForm he u (fun _ => N.vacuum) 0 y‖ ≤ C / ρ ∧
      ‖φ y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ C / ρ
  norm_sub_le (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region)
    (hV : (N.chart j).toFun p ∉ interior N.carrier) (t : ℝ) : let y := (N.chart j).toFun p
    ‖A y - (vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)‖ ≤ C / ρ ∧
      ‖φ y - √(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ C / ρ

/-- Approximate solutions for a perturbation along the field `μ v`, and along the field of the set
`N` where this does not move. They have vortices along the zeros of the normal section `σ`, the
multiplicities `k` along the cores of the tubes `T`, and the sheets `a`, `a'` at the ends. -/
structure IsSurfaceStart {ι : Type*} (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ)
    (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ) (κ ρ S l r δ ε ε' K : ℝ) (f : ℂ → ℝ)
    (σ P B : ℝ → Y → ℍ[ℝ]) (a : (i : ι) → Fin (m i) → ℂ → ℂ)
    (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop
    extends IsTubeStart he u T k m m' ν κ ρ S l r δ ε' K a a' A φ where
  norm_sub_le (p : ℝ × Y) (hp : p ∈ simpleRegion T k m m' (S + l) r (1 / 2))
    (hV : p.2 ∉ interior N.carrier) :
    ‖A p.1 p.2 - (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ δ ∧
      ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ δ
  norm_sub_vacuum_le (t : ℝ) (y : Y) (hy : y ∈ N.core) :
    ‖A t y - harmonicForm he u (fun _ => N.vacuum) t y‖ ≤ δ ∧
      ‖φ t y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ δ
  exists_isNearSlices (j : J) : ∃ g, IsNearSlices he u (N.chart j).line (N.chart j).side
    (N.chart j).spin (N.chart j).turn (N.chart j).region (N.chart j).toFun κ ε
    (ρ ^ 2 * (N.chart j).rate) (fun t => ρ ^ 2 * (N.chart j).length t) g A φ

end SeibergWitten.VortexEnd
