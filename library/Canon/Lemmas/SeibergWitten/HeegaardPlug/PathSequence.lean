/-
Sequences of solutions for fields that become steady near some points.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Zeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.LargeField.PathOn
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift

/-!
# Sequences of solutions

For larger and larger numbers `r` we look at paths of pairs on a three-manifold that solve the
equations for the perturbations `r v`. The exact fields `v` and their frames may change along the
sequence. Near some points they become steady and the paths are solutions for all times. There the
zeros of the spinors tend to holomorphic curves.

## Main definitions

* `SeibergWitten.HeegaardPlug.PathSequence`: sequences of paths.
* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt`: steady fields, and solutions.
* `SeibergWitten.HeegaardPlug.PathSequence.IsBoundedAt`: bounded mass.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt`: convergence of the zeros to a curve.
-/

open Complex EmbeddedContact Filter Manifold Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A sequence of exact fields and of numbers that tend to infinity, and of paths of pairs, with the
closed two-forms that describe the zeros of their spinors. The spinors belong to the unit field with
the components `direction`. -/
structure PathSequence (o : Manifold.Orientation (𝓡 3) M) where
  /-- The fields. -/
  field : ℕ → ExactField o
  /-- The components of the unit field to which the spinors belong. -/
  direction : M → Fin 3 → ℝ
  /-- The strengths of the perturbations. -/
  strength : ℕ → ℝ
  /-- The paths. -/
  path : ℕ → ℝ → MonopoleFloer.Field M
  /-- The two-forms of the zeros. -/
  form : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ
  contMDiff_direction : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ direction
  direction_self (x : M) : direction x ⬝ᵥ direction x = 1
  tendsto_strength : Tendsto strength atTop atTop
  isWindingForm (n : ℕ) : LargeField.IsWindingForm (field n).isFrame
    (fun x => (field n).vector (direction x) x) (field n).field (path n) (form n)

namespace PathSequence

variable {o : Manifold.Orientation (𝓡 3) M} (P : PathSequence o)

/-- A subsequence. -/
def comp {φ : ℕ → ℕ} (hφ : StrictMono φ) : PathSequence o where
  field := P.field ∘ φ
  direction := P.direction
  strength := P.strength ∘ φ
  path := P.path ∘ φ
  form := P.form ∘ φ
  contMDiff_direction := P.contMDiff_direction
  direction_self := P.direction_self
  tendsto_strength := P.tendsto_strength.comp hφ.tendsto_atTop
  isWindingForm n := P.isWindingForm (φ n)

/-- The paths with the times moved by `a n`. -/
def shift (a : ℕ → ℝ) : PathSequence o where
  field := P.field
  direction := P.direction
  strength := P.strength
  path n t := P.path n (t + a n)
  form n p := P.form n (raise (a n) p)
  contMDiff_direction := P.contMDiff_direction
  direction_self := P.direction_self
  tendsto_strength := P.tendsto_strength
  isWindingForm n := (P.isWindingForm n).comp_raise (a n)

/-- The points where the spinor of the path `n` is small. -/
def smallSet (n : ℕ) : Set (ℝ × M) := LargeField.smallSet (P.field n).isFrame
  (fun x => (P.field n).vector (P.direction x) x) (P.field n).field (P.path n)

variable [MeasurableSpace M] [BorelSpace M]

/-- The mass of the path `n` over `K` between the times `-S` and `S`. -/
def mass (n : ℕ) (S : ℝ) (K : Set M) : ℝ := LargeField.mass (P.field n).isFrame
  (fun x => (P.field n).vector (P.direction x) x) (P.field n).field (P.strength n) (P.path n) S K

/-- The energy of the path `n` over `U` between the times `s` and `t`, divided by the strength. -/
def energy (n : ℕ) (s t : ℝ) (U : Set M) : ℝ :=
  (∫ t in s..t, ∫ y in U, (‖SeibergWitten.imQ fun k =>
    deriv (fun s => (P.path n s).1 y k) t‖ ^ 2 +
      P.strength n * ‖deriv (fun s => (P.path n s).2 y) t‖ ^ 2) ∂frameVolume (P.field n).frame) /
        P.strength n

/-- Near the point `x` the fields are unit fields and do not depend on `n` for large `n`, with their
frames. There the paths solve the equations on longer and longer intervals, with an energy of at
most `D` times the strength. -/
structure IsSteadyAt (D : ℝ) (x : M) : Prop where
  exists_eq : ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, (∀ k, (P.field n).frame k y = (P.field N).frame k y) ∧
    (P.field n).field y = (P.field N).field y ∧ (P.field n).field y ⬝ᵥ (P.field n).field y = 1
  exists_isPathOn : ∃ U ∈ 𝓝 x, ∀ S, ∀ᶠ n in atTop, LargeField.IsPathOn (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
    (P.path n)

/-- The masses near the point `x` are bounded on each bounded interval. -/
def IsBoundedAt (x : M) : Prop := ∀ S, ∃ U ∈ 𝓝 x, ∃ C, ∀ᶠ n in atTop, P.mass n S U ≤ C

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Near the point `q` the map `Φ` of the product of the plane and the surface `S` gives coordinates
in which the almost complex structure is multiplication by `i`, for large `n`. -/
def IsBoxAt (Φ : ℂ × S → ℝ × M) (q : ℂ × S) : Prop :=
  ∃ κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, q.2 ∈ κ.source ∧ ∃ V, IsOpen V ∧ (q.1, κ q.2) ∈ V ∧
    ∀ᶠ n in atTop, IsBox (leftMul (P.field n).isFrame (P.field n).field) V
      (fun x => Φ (x.1, κ.symm x.2)) fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)

/-- Near the point `q` the zeros of the spinors tend, in the coordinates `Φ`, to a holomorphic curve.
The numbers `N ζ p` are its orders along the surface `S`. -/
def TendstoAt (Φ : ℂ × S → ℝ × M) (N : ℂ → S → ℕ∞) (q : ℂ × S) : Prop :=
  ∃ κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, q.2 ∈ κ.source ∧ ∃ W f, IsOpen W ∧ (q.1, κ q.2) ∈ W ∧
    W ⊆ univ ×ˢ κ.target ∧
    TendstoZeros W (fun n => (fun x => Φ (x.1, κ.symm x.2)) ⁻¹' P.smallSet n)
      (fun n => boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n)) f ∧
    ∀ x ∈ W, N x.1 (κ.symm x.2) = analyticOrderAt (fun w => f (x.1, w)) x.2

end PathSequence

end SeibergWitten.HeegaardPlug
