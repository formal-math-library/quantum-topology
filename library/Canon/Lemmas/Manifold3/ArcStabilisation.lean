/-
Stabilisation of Heegaard splittings along an unknotted arc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Stabilisation along an unknotted arc

A Heegaard splitting `(H₁, H₂)` is stabilised with an arc of `H₂` that an embedded disc cuts off: a
closed tubular neighbourhood of the arc is added to `H₁`, and the corners along two circles are
smoothed.  Here the arc, the disc, the neighbourhood and the smoothing are all arbitrary.  The
notion `Manifold3.IsStabilisation` takes a round tube in a chart that is adapted to the disc.

## Main definitions

* `Manifold3.IsUnknottedArc H₁ H₂ A`: the set `A` is an unknotted arc of `H₂`.
* `Manifold3.IsArcTube H₁ A O n`: the map `n` is a tubular neighbourhood of the arc `A`.
* `Manifold3.IsSmoothedSum H₁ O n K`: the set `K` is `H₁` with the tube added and the corners
  smoothed.
* `Manifold3.IsArcStabilisation H₁ H₂ K₁ K₂`: the pair `(K₁, K₂)` is a stabilisation of `(H₁, H₂)`
  along an unknotted arc.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The closed upper half of the unit disc of the complex plane. -/
def halfDisc : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- The set `A` is an unknotted arc of `H₂`: a smooth embedding `d` of the half disc into `H₂`,
which extends to an open neighbourhood `V` of it in the plane, sends the points of the diameter, and
no others, to `H₁`, and carries the half circle onto `A`. -/
def IsUnknottedArc (H₁ H₂ A : Set M) : Prop :=
  ∃ (V : Set ℂ) (d : ℂ → M), IsOpen V ∧ halfDisc ⊆ V ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ d V ∧
    InjOn d halfDisc ∧ (∀ z ∈ halfDisc, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) ∧
    MapsTo d halfDisc H₂ ∧ (∀ z ∈ halfDisc, d z ∈ H₁ ↔ z.im = 0) ∧
    d '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = A

/-- The closed cylinder of length and radius one, with the segment from `0` to `1` as its axis. -/
def tubeCylinder : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall 0 1

/-- The map `n` is a tubular neighbourhood of the arc `A` which the surface of `H₁` bounds: it is a
diffeomorphism of an open neighbourhood `O` of the closed cylinder onto an open set, reads `H₁` as
the part outside the length of the cylinder, and carries the axis onto `A`. The image of the closed
cylinder is a closed tubular neighbourhood which meets the surface in two discs. -/
structure IsArcTube (H₁ A : Set M) (O : Set (ℝ × ℂ)) (n : ℝ × ℂ → M) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen O
  /-- The domain contains the closed cylinder. -/
  subset : tubeCylinder ⊆ O
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ n p
  /-- The map is injective. -/
  injOn : InjOn n O
  /-- The first piece lies beyond the two ends of the cylinder. -/
  mem_iff : ∀ p ∈ O, n p ∈ H₁ ↔ p.1 ≤ 0 ∨ 1 ≤ p.1
  /-- The axis is carried onto the arc. -/
  image_axis : n '' (Icc 0 1 ×ˢ {0}) = A

/-- The set `K` is the union of `H₁` and the closed tube with the corners along the two circles
smoothed: it is a domain `f ≤ 0` with smooth boundary, agrees with the union off the image of a
compact neighbourhood `C` of the two circles, and at each point of `C` there is a direction which
leaves `H₁`, the tube and `K` at once. -/
def IsSmoothedSum (H₁ : Set M) (O : Set (ℝ × ℂ)) (n : ℝ × ℂ → M) (K : Set M) : Prop :=
  ∃ (f : M → ℝ) (C : Set (ℝ × ℂ)), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) ∧ K = {x | f x ≤ 0} ∧
    IsCompact C ∧ C ⊆ O ∧ {0, 1} ×ˢ sphere 0 1 ⊆ C ∧
    (∀ x ∉ n '' C, x ∈ K ↔ x ∈ H₁ ∪ n '' tubeCylinder) ∧
    ∀ p ∈ C, ∃ e : ℝ × ℂ, 0 < (1 - 2 * p.1) * e.1 ∧ 0 < inner ℝ p.2 e.2 ∧
      0 < fderiv ℝ (f ∘ n) p e

/-- The pair `(K₁, K₂)` is a stabilisation of `(H₁, H₂)` along an unknotted arc of `H₂`: the first
piece is `H₁` with a closed tubular neighbourhood of the arc added and the corners smoothed, and the
second is the closure of the rest. -/
def IsArcStabilisation (H₁ H₂ K₁ K₂ : Set M) : Prop :=
  ∃ (A : Set M) (O : Set (ℝ × ℂ)) (n : ℝ × ℂ → M), IsUnknottedArc H₁ H₂ A ∧ IsArcTube H₁ A O n ∧
    IsSmoothedSum H₁ O n K₁ ∧ K₂ = closure K₁ᶜ

end Manifold3
